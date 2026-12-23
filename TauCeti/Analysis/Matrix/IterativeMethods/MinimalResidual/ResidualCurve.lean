/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.MinimalResidual
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion

/-!
# Any nonincreasing residual curve is possible for GMRES

The residual norms of the minimal residual (GMRES) iterates `Matrix.IsGMRESIterate` do not increase
with the index. Greenbaum, Pták and Strakoš proved that nothing more can be said, even when the
eigenvalues of the matrix are known: for all numbers `f₀ ≥ f₁ ≥ ⋯ ≥ f_(n-1) > 0` and all nonzero
`λ₀, …, λ_(n-1)` there are a matrix `A` of order `n` with the eigenvalues `λ_j`, counted with
multiplicity, and a right-hand side `b` such that the `k`-th residual of GMRES for `A x = b` from
`x₀ = 0` has Euclidean norm `f_k` for every `k < n`. In particular, the nonzero eigenvalues of a
matrix alone give no better bound for the residuals before the `n`-th step than the initial
residual, while for normal matrices they do
(`Matrix.IsGMRESIterate.norm_sub_mulVec_le_mul_norm_sub_mulVec`).

The matrix is found as follows. Let `e_j` be the standard basis and let `b` have the coordinates
`√(f_j² - f_(j+1)²)`, with `f_n = 0`. The last one is not zero, so `b, e₀, …, e_(n-2)` is a basis,
and there is a matrix `A` with the prescribed characteristic polynomial which sends each vector of
this basis to the next one. For `k < n` it maps the Krylov space `K_k(A, b)` onto the span of
`e₀, …, e_(k-1)`, so the `k`-th residual is `b` with its first `k` coordinates replaced by zero,
and the squares of the other coordinates add up to `f_k²`.

The Euclidean norm of a vector `v` is written `Matrix.energyNorm 1 v`. The scalars are `ℝ` or `ℂ`;
over `ℝ` the prescribed eigenvalues are real.

## Main results

* `Matrix.exists_isGMRESIterate_residual_eq`: the theorem of Greenbaum, Pták and Strakoš.

## References

* A. Greenbaum, V. Pták, Z. Strakoš, *Any nonincreasing convergence curve is possible for GMRES*,
  SIAM J. Matrix Anal. Appl. 17 (1996), 465–469.
* J. Liesen, Z. Strakoš, *Krylov Subspace Methods: Principles and Analysis*, Oxford University
  Press, 2013, §5.7, Theorem 5.7.7.
* A. Greenbaum, *Iterative Methods for Solving Linear Systems*, SIAM, 1997, §3.2.
-/

public section

open Module Polynomial

namespace Matrix

section Field

variable {K : Type*} [Field K] {m : ℕ}

/-- If the last coordinate of `b` is not zero, then `b, e₀, …, e_(m-1)` are linearly independent
in `K ^ (m + 1)`. -/
private theorem linearIndependent_cons_single {b : Fin (m + 1) → K} (hb : b (Fin.last m) ≠ 0) :
    LinearIndependent K (Fin.cons b fun j : Fin m ↦ Pi.single j.castSucc 1 :
      Fin (m + 1) → Fin (m + 1) → K) := by
  refine linearIndependent_finCons.2 ⟨?_, fun hmem ↦ hb ?_⟩
  · exact (Pi.linearIndependent_single_one (Fin (m + 1)) K).comp _ (Fin.castSucc_injective m)
  · -- All vectors in the span of `e₀, …, e_(m-1)` have last coordinate `0`.
    have hle : Submodule.span K (Set.range fun j : Fin m ↦
        (Pi.single j.castSucc 1 : Fin (m + 1) → K)) ≤
          LinearMap.ker (LinearMap.proj (Fin.last m)) := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro j
      simp [(Fin.castSucc_lt_last j).ne']
    simpa using hle hmem

/-- If the last coordinate of `b` is not zero, there is a matrix with prescribed eigenvalues whose
powers map `b` to `e₀, …, e_(m-1)` in turn. -/
private theorem exists_isEigenvalueEnumeration_and_pow_succ_mulVec_eq {b : Fin (m + 1) → K}
    (hb : b (Fin.last m) ≠ 0) (eigs : Fin (m + 1) → K) :
    ∃ A : Matrix (Fin (m + 1)) (Fin (m + 1)) K, A.IsEigenvalueEnumeration eigs ∧
      ∀ j : Fin m, A ^ ((j : ℕ) + 1) *ᵥ b = Pi.single j.castSucc 1 := by
  let v := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_cons_single hb) (by simp)
  have hv0 : v 0 = b := by simp [v]
  have hv (j : Fin m) : v j.succ = Pi.single j.castSucc 1 := by simp [v]
  obtain ⟨T, hT, hshift⟩ := LinearMap.exists_charpoly_eq_and_apply_basis_eq v
    (monic_prod_X_sub_C eigs Finset.univ) (by simp)
  have hmul (w : Fin (m + 1) → K) : LinearMap.toMatrix' T *ᵥ w = T w :=
    LinearMap.toMatrix'_mulVec T w
  have hpow (i : ℕ) (hi : i < m + 1) : LinearMap.toMatrix' T ^ i *ᵥ b = v ⟨i, hi⟩ := by
    induction i with
    | zero => simpa using hv0.symm
    | succ i ih => rw [pow_succ', ← mulVec_mulVec, ih (by omega), hmul, hshift ⟨i, _⟩ hi]
  refine ⟨LinearMap.toMatrix' T, ?_, fun j ↦ ?_⟩
  · rw [isEigenvalueEnumeration_iff_charpoly_eq_prod, ← hT, ← charpoly_mulVecLin]
    exact congrArg _ (LinearMap.ext hmul)
  · rw [← Fin.val_succ, hpow _ j.succ.isLt, Fin.eta, hv]

end Field

/-- A positive nonincreasing sequence `f₀ ≥ ⋯ ≥ f_m > 0` consists of the Euclidean norms of the
tails `(g_k, …, g_m)` of a vector `g` whose last coordinate is not zero. -/
private theorem exists_sum_ite_sq_eq_sq {m : ℕ} {f : Fin (m + 1) → ℝ} (hf : Antitone f)
    (hpos : ∀ k, 0 < f k) :
    ∃ g : Fin (m + 1) → ℝ, g (Fin.last m) ≠ 0 ∧
      ∀ k : Fin (m + 1), (∑ j : Fin (m + 1), if (k : ℕ) ≤ j then g j ^ 2 else 0) = f k ^ 2 := by
  -- `F` extends `f` by zero.
  let F (i : ℕ) : ℝ := if h : i < m + 1 then f ⟨i, h⟩ else 0
  have hF (i : Fin (m + 1)) : F i = f i := dite_eq_left i.isLt
  have hFlast : F (m + 1) = 0 := by simp [F]
  have hF0 (i : ℕ) : 0 ≤ F i := by
    dsimp only [F]
    split_ifs
    exacts [(hpos _).le, le_rfl]
  have hFle (i : ℕ) : F (i + 1) ≤ F i := by
    by_cases h : i + 1 < m + 1
    · simpa only [← hF] using hf (Fin.mk_le_mk.2 i.le_succ : ⟨i, by omega⟩ ≤ (⟨i + 1, h⟩ : Fin _))
    · have h0 : F (i + 1) = 0 := dite_eq_right h
      exact h0 ▸ hF0 i
  have hsq (i : ℕ) : 0 ≤ F i ^ 2 - F (i + 1) ^ 2 :=
    sub_nonneg.2 (pow_le_pow_left₀ (hF0 _) (hFle i) 2)
  refine ⟨fun i ↦ √(F i ^ 2 - F (i + 1) ^ 2), ?_, fun k ↦ ?_⟩
  · have hlast : F m = f (Fin.last m) := hF (Fin.last m)
    have hsqrt : √(F m ^ 2) = f (Fin.last m) := by rw [Real.sqrt_sq (hF0 m), hlast]
    simpa only [Fin.val_last, hFlast, zero_pow two_ne_zero, sub_zero, hsqrt] using
      (hpos (Fin.last m)).ne'
  · simp only [Real.sq_sqrt (hsq _)]
    calc (∑ j : Fin (m + 1), if (k : ℕ) ≤ j then F j ^ 2 - F (j + 1) ^ 2 else 0)
        = ∑ j ∈ Finset.Ico (k : ℕ) (m + 1), -(F (j + 1) ^ 2 - F j ^ 2) := by
          rw [Fin.sum_univ_eq_sum_range fun j ↦ if (k : ℕ) ≤ j then F j ^ 2 - F (j + 1) ^ 2 else 0,
            ← Finset.sum_filter]
          exact Finset.sum_congr (by ext; simp [and_comm]) fun j _ ↦ (neg_sub _ _).symm
      _ = f k ^ 2 := by
          rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub (fun j ↦ F j ^ 2) k.isLt.le, hFlast, hF]
          ring

variable {𝕜 : Type*} [RCLike 𝕜]

/-- If the powers of `A` map `b` to `e₀, …, e_(m-1)` in turn, the residual of a `k`-th minimal
residual iterate from `0`, `k ≤ m`, is `b` with its first `k` coordinates replaced by zero. -/
private theorem IsGMRESIterate.sub_mulVec_apply_of_pow_succ_mulVec_eq {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {b x : Fin (m + 1) → 𝕜}
    (hA : ∀ j : Fin m, A ^ ((j : ℕ) + 1) *ᵥ b = Pi.single j.castSucc 1) {k : Fin (m + 1)}
    (hx : IsGMRESIterate A b 0 k x) (j : Fin (m + 1)) :
    (b - A *ᵥ x) j = if (k : ℕ) ≤ j then b j else 0 := by
  have hA' (i : ℕ) (hi : i < m) : A *ᵥ (A ^ i *ᵥ b) = Pi.single ⟨i, by omega⟩ 1 := by
    rw [mulVec_mulVec, ← pow_succ']
    exact hA ⟨i, hi⟩
  have hxk : x - 0 ∈ krylov A (b - A *ᵥ 0) k := (isGMRESIterate_def.1 hx).1
  split_ifs with hkj
  · -- `A` maps the Krylov space into the span of `e₀, …, e_(k-1)`.
    have hle : krylov A b k ≤ LinearMap.ker (LinearMap.proj j ∘ₗ A.mulVecLin) :=
      krylov_le_iff.2 fun i hi ↦ by
        have hij : j ≠ ⟨i, by omega⟩ := by
          have := Fin.val_ne_iff (a := j) (b := ⟨i, by omega⟩)
          exact this.1 (by simpa using (hi.trans_le hkj).ne')
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, mulVecLin_apply, LinearMap.proj_apply]
        rw [hA' i (by omega), Pi.single_eq_of_ne hij]
    have hAx : (A *ᵥ x) j = 0 := by simpa using hle (by simpa using hxk)
    rw [Pi.sub_apply, hAx, sub_zero]
  · -- The residual is orthogonal to `e_j = A (A ^ j b)`.
    have hjk : (j : ℕ) < k := not_le.1 hkj
    have h := (isGMRESIterate_iff hxk).1 hx (A ^ (j : ℕ) *ᵥ b)
      (by simpa using pow_mulVec_mem_krylov (A := A) (r := b) hjk)
    rw [hA' j (by omega)] at h
    simpa using h

/-- **Any nonincreasing residual curve is possible for GMRES** (Greenbaum, Pták and Strakoš). For
`f₀ ≥ ⋯ ≥ f_(n-1) > 0` and nonzero scalars `λ₀, …, λ_(n-1)` there are a matrix `A` with these
eigenvalues, counted with multiplicity, and a vector `b` such that every `k`-th minimal residual
iterate for `A x = b` from `0` has a residual of Euclidean norm `f_k`, for `k < n`, and every
`n`-th iterate solves `A x = b`. -/
theorem exists_isGMRESIterate_residual_eq {n : ℕ} (f : Fin n → ℝ) (hf : Antitone f)
    (hpos : ∀ k, 0 < f k) (eigs : Fin n → 𝕜) (he : ∀ j, eigs j ≠ 0) :
    ∃ (A : Matrix (Fin n) (Fin n) 𝕜) (b : Fin n → 𝕜), A.IsEigenvalueEnumeration eigs ∧
      (∀ (k : Fin n) (x : Fin n → 𝕜), IsGMRESIterate A b 0 k x →
        energyNorm 1 (b - A *ᵥ x) = f k) ∧
      ∀ x : Fin n → 𝕜, IsGMRESIterate A b 0 n x → A *ᵥ x = b := by
  cases n with
  | zero => exact ⟨0, 0, by simp, fun k ↦ k.elim0, fun _ _ ↦ Subsingleton.elim _ _⟩
  | succ m =>
  obtain ⟨g, hg, hsum⟩ := exists_sum_ite_sq_eq_sq hf hpos
  obtain ⟨A, hAe, hA⟩ := exists_isEigenvalueEnumeration_and_pow_succ_mulVec_eq
    (b := fun i ↦ (g i : 𝕜)) (by simpa using hg) eigs
  refine ⟨A, fun i ↦ (g i : 𝕜), hAe, fun k x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [energyNorm_one, ← sq_eq_sq₀ (norm_nonneg _) (hpos k).le, EuclideanSpace.norm_sq_eq,
      ← hsum k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.toLp_apply, hx.sub_mulVec_apply_of_pow_succ_mulVec_eq hA]
    split_ifs <;> simp
  · have hunit : IsUnit A := (isUnit_iff_isUnit_det A).2 <| by
      rw [← hAe.prod_eq_det]
      exact (Finset.prod_ne_zero_iff.2 fun j _ ↦ he j).isUnit
    exact hx.mulVec_eq_of_finrank_le hunit ((finrank_krylov_le _ _ _).trans (by simp))

end Matrix
