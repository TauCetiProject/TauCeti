/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Finiteness.Cofinite
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Exponential.Kolmogorov
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Linear differential equations for functionals that vanish on a subspace of finite codimension

Let `u` be an endomorphism of a vector space `M`, and let `φ s`, for `s ≥ 0`, be linear functionals
on `M` with `φ' = φ ∘ u`, where the derivative is taken at each vector of `M`. If all `φ s` vanish
on one subspace `N` of finite codimension, then their values at representatives of a basis of
`M ⧸ N` solve a linear system with constant coefficients. The system depends on `u` and `N`, but
not on `φ`. So `φ t m` is the value of `φ 0` at a vector that depends on `t` and `m`, but not
on `φ`. No topology on `M` is needed.

## Main statements

* `Submodule.CoFG.exists_forall_apply_eq_sum_of_hasDerivWithinAt`: linear functionals `φ s` with
  `φ' = φ ∘ u` that vanish on a subspace of finite codimension satisfy
  `φ t m = ∑ k, a t k * φ 0 (c k)`, with finitely many vectors `c k` and coefficients `a t k` of
  exponential growth that do not depend on `φ`.
* `Submodule.CoFG.exists_forall_apply_eq_of_hasDerivWithinAt`: linear functionals `φ s` with
  `φ' = φ ∘ u` that vanish on a subspace of finite codimension satisfy `φ t m = φ 0 z`, for a vector
  `z` that does not depend on `φ`.
* `Submodule.CoFG.exists_forall_norm_apply_le_of_hasDerivWithinAt`: such functionals grow at most
  exponentially in `t`, with constants that do not depend on `φ`.
-/

public section

open NormedSpace Set

section MatrixNorm

open scoped Matrix.Norms.Operator

/-- Linear functionals `φ s` with `φ' = φ ∘ u` that vanish on `N` satisfy
`φ t m = ∑ k, a t k * φ 0 (c k)` for finitely many vectors `c k`, with coefficients `a t k` of at
most exponential growth in `t`. The vectors and the coefficients do not depend on `φ`. -/
theorem Submodule.CoFG.exists_forall_apply_eq_sum_of_hasDerivWithinAt {𝕜 M : Type*}
    [RCLike 𝕜] [AddCommGroup M] [Module 𝕜 M] {N : Submodule 𝕜 M} (hN : N.CoFG)
    (u : Module.End 𝕜 M) (m : M) :
    ∃ (n : ℕ) (c : Fin n → M) (a : ℝ → Fin n → 𝕜) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧
      (∀ t, 0 ≤ t → ∀ k, ‖a t k‖ ≤ A * Real.exp (B * t)) ∧
        ∀ φ : ℝ → M →ₗ[𝕜] 𝕜, (∀ s, 0 ≤ s → ∀ a ∈ N, φ s a = 0) →
          (∀ s, 0 ≤ s → ∀ a, HasDerivWithinAt (fun s ↦ φ s a) (φ s (u a)) (Ici 0) s) →
            ∀ t, 0 ≤ t → φ t m = ∑ k, a t k * φ 0 (c k) := by
  -- The vectors `c i` represent a basis of `M ⧸ N`.
  let b := Module.finBasis 𝕜 (M ⧸ N)
  choose c hc using fun i ↦ N.mkQ_surjective (b i)
  let Q : Matrix _ _ 𝕜 := .of fun i ↦ b.repr (N.mkQ (u (c i)))
  refine ⟨_, c, fun t k ↦ ∑ i, b.repr (N.mkQ m) i * exp (t • Q) i k,
    ∑ i, ‖b.repr (N.mkQ m) i‖, ‖Q‖, by positivity, by positivity, fun t ht k ↦ ?_,
      fun φ hφ h t ht ↦ ?_⟩
  · have h1 : ‖(1 : Matrix (Fin (Module.finrank 𝕜 (M ⧸ N)))
        (Fin (Module.finrank 𝕜 (M ⧸ N))) 𝕜)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.linfty_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp
    have hexp i : ‖exp (t • Q) i k‖ ≤ Real.exp (‖Q‖ * t) :=
      (Matrix.norm_apply_le_linfty_opNorm _ i k).trans <|
        (TauCeti.norm_exp_le_exp_norm h1 (t • Q)).trans_eq <| by
          rw [norm_smul, Real.norm_of_nonneg ht, mul_comm]
    rw [Finset.sum_mul]
    exact norm_sum_le_of_le _ fun i _ ↦ (norm_mul _ _).trans_le <| by gcongr; exact hexp i
  have hφc {s : ℝ} (hs : 0 ≤ s) (a : M) : φ s a = ∑ i, b.repr (N.mkQ a) i * φ s (c i) := by
    have ha : a - ∑ i, b.repr (N.mkQ a) i • c i ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← N.mkQ_apply]
      simp only [map_sub, map_sum, map_smul, hc, b.sum_repr, sub_self]
    simpa [sub_eq_zero] using hφ s hs _ ha
  -- The values at the vectors `c i` solve the linear system with matrix `Q`.
  have hexp := Matrix.eq_exp_smul_mulVec_of_hasDerivWithinAt (Q := Q) (v := fun s i ↦ φ s (c i))
    (fun s hs i ↦ (h s hs (c i)).congr_deriv (hφc hs _)) ht
  rw [hφc ht]
  simp only [fun i ↦ congrFun hexp i, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

end MatrixNorm

/-- **Linear functionals that solve a linear differential equation.** Let `N` be a subspace of
finite codimension in `M` and `u` an endomorphism of `M`. For `t ≥ 0` and `m : M` there is a vector
`z` such that `φ t m = φ 0 z` for all families of linear functionals `φ s` on `M` that vanish on `N`
and have derivative `φ s ∘ u` within `[0, ∞)`, at every time `s ≥ 0`. The same `z` serves for all
`φ`; it plays the role of `exp (t u) m`. The subspace `N` need not be stable under `u`. -/
theorem Submodule.CoFG.exists_forall_apply_eq_of_hasDerivWithinAt {𝕜 M : Type*} [RCLike 𝕜]
    [AddCommGroup M] [Module 𝕜 M] {N : Submodule 𝕜 M} (hN : N.CoFG) (u : Module.End 𝕜 M) {t : ℝ}
    (ht : 0 ≤ t) (m : M) :
    ∃ z : M, ∀ φ : ℝ → M →ₗ[𝕜] 𝕜, (∀ s, 0 ≤ s → ∀ a ∈ N, φ s a = 0) →
      (∀ s, 0 ≤ s → ∀ a, HasDerivWithinAt (fun s ↦ φ s a) (φ s (u a)) (Ici 0) s) →
        φ t m = φ 0 z := by
  obtain ⟨n, c, a, -, -, -, -, -, h⟩ := hN.exists_forall_apply_eq_sum_of_hasDerivWithinAt u m
  exact ⟨∑ k, a t k • c k, fun φ hφ hφ' ↦ by simp [h φ hφ hφ' t ht]⟩

/-- **Exponential growth of linear functionals that solve a linear differential equation.** Let `N`
be a subspace of finite codimension in `M` and `u` an endomorphism of `M`. For `m : M` there are a
finite set of vectors `c` and constants `A` and `B` such that `‖φ t m‖ ≤ A exp(B t) ∑ ‖φ 0 c‖` for
all `t ≥ 0` and all families of linear functionals `φ s` on `M` that vanish on `N` and have
derivative `φ s ∘ u` within `[0, ∞)`. The set and the constants do not depend on `φ`. -/
theorem Submodule.CoFG.exists_forall_norm_apply_le_of_hasDerivWithinAt {𝕜 M : Type*} [RCLike 𝕜]
    [AddCommGroup M] [Module 𝕜 M] {N : Submodule 𝕜 M} (hN : N.CoFG) (u : Module.End 𝕜 M) (m : M) :
    ∃ (s : Finset M) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧ ∀ φ : ℝ → M →ₗ[𝕜] 𝕜,
      (∀ s, 0 ≤ s → ∀ a ∈ N, φ s a = 0) →
        (∀ s, 0 ≤ s → ∀ a, HasDerivWithinAt (fun s ↦ φ s a) (φ s (u a)) (Ici 0) s) →
          ∀ t, 0 ≤ t → ‖φ t m‖ ≤ A * Real.exp (B * t) * ∑ c ∈ s, ‖φ 0 c‖ := by
  classical
  obtain ⟨n, c, a, A, B, hA, hB, ha, h⟩ := hN.exists_forall_apply_eq_sum_of_hasDerivWithinAt u m
  refine ⟨Finset.univ.image c, n * A, B, by positivity, hB, fun φ hφ hφ' t ht ↦ ?_⟩
  rw [h φ hφ hφ' t ht]
  calc ‖∑ k, a t k * φ 0 (c k)‖
      ≤ ∑ _k : Fin n, A * Real.exp (B * t) * ∑ c ∈ Finset.univ.image c, ‖φ 0 c‖ := by
        refine norm_sum_le_of_le _ fun k _ ↦ (norm_mul _ _).trans_le ?_
        gcongr
        · exact ha t ht k
        · exact Finset.single_le_sum (f := fun c ↦ ‖φ 0 c‖) (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_image_of_mem c (Finset.mem_univ k))
    _ = _ := by simp [mul_assoc]
