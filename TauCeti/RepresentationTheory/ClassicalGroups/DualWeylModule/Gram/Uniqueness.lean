/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Contravariance, highest-weight normalization, and uniqueness of the Weyl Gram form

Over a commutative star ring `R`, the Weyl Gram matrix `gramMatrix R N μ` (and its multi-place
Kronecker product `Matrix.kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ))` over a finite family of
places `Φ`) defines a Hermitian contravariant form `⟨ξ, η⟩_G = star ξ ⬝ᵥ (G *ᵥ η)` on the
standard coordinate space `(∀ τ, BoundedSSYT (N τ) (μ τ)) → R`:

* **Contravariance** (`star_dotProduct_gramMatrix_mulVec_contravariant`,
  `star_dotProduct_kroneckerPi_gramMatrix_mulVec_contravariant`): for any family of square matrices
  `g`, `⟨S(g) *ᵥ ξ, η⟩_G = ⟨ξ, S(gᴴ) *ᵥ η⟩_G`.
* **Highest-weight normalization** (`gramMatrix_highestWeight_self`,
  `star_dotProduct_gramMatrix_mulVec_evalVector_one`,
  `star_dotProduct_kroneckerPi_gramMatrix_mulVec_evalVector_one`,
  `kroneckerPi_schurMatrix_diagonal_mulVec_evalVector_one`): at the identity frame `1`, the
  evaluation vector `v = evalVector μ hμ 1` (and its multi-place tensor product) is a highest
  weight vector of weight `μ.rowLen` with `⟨v, v⟩_G = 1`.
* **Uniqueness** (`exists_eq_real_smul_kroneckerPi_gramMatrix_of_isHermitian`,
  `exists_eq_real_smul_kroneckerPi_gramMatrix_of_star_dotProduct_mulVec`,
  `exists_eq_real_smul_gramMatrix_of_isHermitian`): over `ℂ`, every Hermitian matrix (equivalently,
  every Hermitian sesquilinear form) invariant under `∏_τ U(N_τ)` acting by `schurMatrix` is a
  real scalar multiple of the Weyl Gram matrix. This combines positive definiteness of the Gram
  matrix with multi-place Schur's lemma
  (`TauCeti.DualWeylModule.exists_eq_smul_one_of_commute_kroneckerPi_schurMatrix`).

## Main results

* `TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_contravariant`: single-place
  contravariance `⟨S(g)ξ, η⟩_G = ⟨ξ, S(gᴴ)η⟩_G`.
* `TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_contravariant`:
  multi-place contravariance via `Matrix.kroneckerPi`.
* `TauCeti.DualWeylModule.evalVector_one_apply`: at the identity matrix `1`, `evalVector μ hμ 1`
  is `1` at `BoundedSSYT.highestWeight μ hμ` and `0` elsewhere.
* `TauCeti.DualWeylModule.gramMatrix_highestWeight_self`: the highest-weight diagonal entry of
  `gramMatrix R N μ` is `1`.
* `TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_evalVector_one` and
  `TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_evalVector_one`:
  `⟨ev₁, ev₁⟩_G = 1` in one and several places.
* `TauCeti.DualWeylModule.kroneckerPi_schurMatrix_diagonal_mulVec_evalVector_one`: diagonal
  matrices act on the multi-place identity evaluation vector by the highest weight.
* `TauCeti.DualWeylModule.posDef_kroneckerPi_gramMatrix`: multi-place positive definiteness of
  `kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ))`.
* `TauCeti.DualWeylModule.exists_eq_real_smul_of_eq_smul_of_isHermitian`: if `A = c • G` with
  both `A` and `G` Hermitian over `ℂ`, then `A = (r : ℂ) • G` for some `r : ℝ`.
* `TauCeti.DualWeylModule.exists_eq_real_smul_kroneckerPi_gramMatrix_of_isHermitian`:
  every `∏_τ U(N_τ)`-invariant Hermitian matrix is a real multiple of the multi-place Gram matrix.
* `TauCeti.DualWeylModule.exists_eq_real_smul_kroneckerPi_gramMatrix_of_star_dotProduct_mulVec`:
  the same uniqueness stated in sesquilinear-form terms.
* `TauCeti.DualWeylModule.exists_eq_real_smul_gramMatrix_of_isHermitian`: single-place uniqueness
  of a `U(N)`-invariant Hermitian matrix.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.
* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003), II.8.17.

## Provenance

Original formalization built on `TauCeti.DualWeylModule.Gram.Basic`,
`TauCeti.DualWeylModule.Gram.Adjoint`, `TauCeti.DualWeylModule.Evaluation`, and
`TauCeti.DualWeylModule.UnitaryIrreducible`.
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace TauCeti.DualWeylModule

section ContravarianceAndHighestWeight

variable {R : Type*} [CommRing R] {N : ℕ} {μ : YoungDiagram}

/-- **Single-place contravariance of the Hermitian Weyl Gram form:** for every square matrix `g`
over a commutative star ring `R`, `⟨S_μ(g) ξ, η⟩_G = ⟨ξ, S_μ(gᴴ) η⟩_G`. -/
theorem star_dotProduct_gramMatrix_mulVec_contravariant [StarRing R]
    (g : Matrix (Fin N) (Fin N) R) (ξ η : BoundedSSYT N μ → R) :
    star (schurMatrix μ g *ᵥ ξ) ⬝ᵥ (gramMatrix R N μ *ᵥ η) =
      star ξ ⬝ᵥ (gramMatrix R N μ *ᵥ (schurMatrix μ gᴴ *ᵥ η)) := by
  classical
  have h := conjTranspose_schurMatrix_mul_gramMatrix_mul (R := R) (μ := μ) g
    (1 : Matrix (Fin N) (Fin N) R)
  rw [schurMatrix_one, Matrix.mul_one, Matrix.mul_one] at h
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, Matrix.mulVec_mulVec, dotProduct_mulVec]

/-- **Multi-place contravariance of the Hermitian Weyl Gram form:** for any finite family of square
matrices `g` over a commutative star ring `R`, `⟨S(g) ξ, η⟩_G = ⟨ξ, S(gᴴ) η⟩_G`. -/
theorem star_dotProduct_kroneckerPi_gramMatrix_mulVec_contravariant [StarRing R]
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    (g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R)
    (ξ η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    star (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)) *ᵥ ξ) ⬝ᵥ
        (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ η) =
      star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ
        (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)ᴴ) *ᵥ η)) := by
  classical
  have h : (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)))ᴴ *
      kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) =
      kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *
        kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)ᴴ) := by
    rw [conjTranspose_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul]
    congr 1
    funext τ
    have hτ := conjTranspose_schurMatrix_mul_gramMatrix_mul (R := R) (μ := μ τ) (g τ)
      (1 : Matrix (Fin (N τ)) (Fin (N τ)) R)
    simpa only [schurMatrix_one, Matrix.mul_one] using hτ
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, Matrix.mulVec_mulVec, dotProduct_mulVec]

/-- At the identity matrix `1`, `evalVector μ hμ 1` is `1` at the highest-weight tableau and `0`
elsewhere. -/
theorem evalVector_one_apply [DecidableEq (BoundedSSYT N μ)] (hμ : μ.colLen 0 ≤ N)
    (T : BoundedSSYT N μ) :
    evalVector μ hμ (1 : Matrix (Fin N) (Fin N) R) T =
      if T = BoundedSSYT.highestWeight μ hμ then 1 else 0 := by
  by_cases hT : T = BoundedSSYT.highestWeight μ hμ
  · subst hT
    simp only [↓reduceIte]
    rw [evalVector_apply_highestWeight_of_blockTriangular hμ Matrix.blockTriangular_one]
    simp
  · simp only [hT, ↓reduceIte]
    exact evalVector_apply_eq_zero_of_blockTriangular hμ Matrix.blockTriangular_one hT

/-- The highest-weight diagonal entry of `gramMatrix R N μ` is `1`. -/
theorem gramMatrix_highestWeight_self (hμ : μ.colLen 0 ≤ N) :
    gramMatrix R N μ (BoundedSSYT.highestWeight μ hμ) (BoundedSSYT.highestWeight μ hμ) = 1 := by
  classical
  have hk := weylKernel_eq_dotProduct_gramMatrix_mulVec (R := R) (N := N) (μ := μ) hμ 1 1
  have h1 : weylKernel μ hμ (1 : Matrix (Fin N) (Fin N) R) 1 = 1 := by
    rw [weylKernel_def]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hsub : ((1 : Matrix (Fin N) (Fin N) R)ᵀ * 1).submatrix
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ))
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ)) = 1 := by
      ext a b
      simp [Matrix.one_apply, Fin.ext_iff]
    rw [hsub, Matrix.det_one]
  rw [h1] at hk
  simp only [dotProduct, mulVec, evalVector_one_apply hμ] at hk
  simpa using hk.symm

/-- **Highest-weight normalization in one place:** the identity evaluation vector
`v = evalVector μ hμ 1` satisfies `⟨v, v⟩_G = 1`. -/
theorem star_dotProduct_gramMatrix_mulVec_evalVector_one [StarRing R] (hμ : μ.colLen 0 ≤ N) :
    star (evalVector μ hμ (1 : Matrix (Fin N) (Fin N) R)) ⬝ᵥ
      (gramMatrix R N μ *ᵥ evalVector μ hμ (1 : Matrix (Fin N) (Fin N) R)) = 1 := by
  classical
  simp only [dotProduct, Pi.star_apply, mulVec, evalVector_one_apply hμ, apply_ite star,
    star_one, star_zero]
  simpa using gramMatrix_highestWeight_self (R := R) hμ

/-- **Highest-weight normalization in several places:** the multi-place identity evaluation vector
`v_Φ(T) = ∏ τ, evalVector (μ τ) (hμ τ) 1 (T τ)` satisfies `⟨v_Φ, v_Φ⟩_G = 1`. -/
theorem star_dotProduct_kroneckerPi_gramMatrix_mulVec_evalVector_one [StarRing R]
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) :
    star (fun T : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
        ∏ τ, evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) (T τ)) ⬝ᵥ
      (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ
        fun T : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ, evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) (T τ)) = 1 := by
  classical
  have hstar : star (fun T : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
      ∏ τ, evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) (T τ)) =
      fun T ↦ ∏ τ, star (evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R)) (T τ) := by
    ext T
    simp [Pi.star_apply, star_prod]
  rw [hstar, prod_dotProduct_kroneckerPi_mulVec_prod]
  exact Finset.prod_eq_one fun τ _ ↦ star_dotProduct_gramMatrix_mulVec_evalVector_one (hμ τ)

/-- Diagonal matrices act on the multi-place identity evaluation vector by the highest weight
`∏ τ, ∏ a, x τ a ^ (μ τ).rowLen a`. -/
theorem kroneckerPi_schurMatrix_diagonal_mulVec_evalVector_one
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (x : ∀ τ, Fin (N τ) → R) :
    kroneckerPi (fun τ ↦ schurMatrix (μ τ) (Matrix.diagonal (x τ))) *ᵥ
        (fun T : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ, evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) (T τ)) =
      (∏ τ, ∏ a : Fin (N τ), x τ a ^ (μ τ).rowLen a) •
        fun T : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ, evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) (T τ) := by
  classical
  rw [kroneckerPi_mulVec_prod]
  ext T
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  have hdiag : schurMatrix (μ τ) (Matrix.diagonal (x τ)) *ᵥ
      evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) =
      (∏ a : Fin (N τ), x τ a ^ (μ τ).rowLen a) •
        evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) := by
    rw [schurMatrix_mulVec_evalVector, Matrix.mul_one]
    simpa [Matrix.diagonal_apply_eq] using
      evalVector_of_blockTriangular (hμ τ) (Matrix.blockTriangular_diagonal (x τ))
  simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hdiag (T τ)

end ContravarianceAndHighestWeight

section PosDefMulti

variable {Φ : Type*} [Fintype Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}

/-- **Multi-place positive definiteness of the Weyl Gram matrix:** over any commutative star ring
with a translation-invariant partial order in which `0 < star x * x` for every `x ≠ 0` (such as
`ℤ`, `ℚ`, `ℝ`, or `ℂ`), `kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ))` is positive definite. -/
theorem posDef_kroneckerPi_gramMatrix {R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] (h : ∀ x : R, x ≠ 0 → 0 < star x * x) :
    (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ))).PosDef := by
  classical
  let emb : (∀ τ, BoundedSSYT (N τ) (μ τ)) → (∀ τ, ColumnStrictFilling (N τ) (μ τ)) :=
    fun T τ ↦ ColumnStrictFilling.ofBoundedSSYT (T τ)
  have hι_inj : Function.Injective
      (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ))).mulVec := by
    intro v₁ v₂ hv
    have hsub₁ := submatrix_mulVec_equiv (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ)))
      v₁ emb (Equiv.refl _)
    have hsub₂ := submatrix_mulVec_equiv (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ)))
      v₂ emb (Equiv.refl _)
    have h1 : (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ))).submatrix emb id = 1 := by
      ext T₁ T₂
      simp only [submatrix_apply, id_eq, kroneckerPi_apply, Matrix.one_apply, emb]
      have hτ : ∀ τ, tensorEmbedding R (N τ) (μ τ)
          (ColumnStrictFilling.ofBoundedSSYT (T₁ τ)) (T₂ τ) = if T₁ τ = T₂ τ then 1 else 0 := by
        intro τ
        have hsub := congrFun (congrFun
          (submatrix_tensorEmbedding_ofBoundedSSYT (R := R) (N := N τ) (μ := μ τ)) (T₁ τ)) (T₂ τ)
        simpa [submatrix_apply, Matrix.one_apply] using hsub
      simp only [hτ]
      by_cases hT : T₁ = T₂
      · subst hT; simp
      · simp only [hT, ↓reduceIte]
        obtain ⟨τ, hτne⟩ : ∃ τ, T₁ τ ≠ T₂ τ := Function.ne_iff.mp hT
        exact Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [hτne])
    rw [Equiv.coe_refl, h1, one_mulVec] at hsub₁ hsub₂
    rw [hsub₁, hsub₂]
    simpa using congrArg (· ∘ emb) hv
  have hG_eq : kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) =
      (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ)))ᴴ *
        kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ)) := by
    rw [conjTranspose_kroneckerPi, ← kroneckerPi_mul]
    refine congrArg kroneckerPi (funext fun τ ↦ ?_)
    rw [gramMatrix_def, ← conjTranspose_tensorEmbedding]
  rw [hG_eq]
  exact PosDef.conjTranspose_mul_self_of_star_mul_self_pos h _ hι_inj

end PosDefMulti

section Uniqueness

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}

/-- If a Hermitian complex matrix `A` is a complex scalar multiple of a Hermitian matrix `G`, then
`A` is a real scalar multiple of `G`. -/
theorem exists_eq_real_smul_of_eq_smul_of_isHermitian {ι : Type*}
    {A G : Matrix ι ι ℂ} {c : ℂ} (hA : A.IsHermitian) (hG : G.IsHermitian) (hc : A = c • G) :
    ∃ r : ℝ, A = (r : ℂ) • G := by
  by_cases hG0 : G = 0
  · exact ⟨0, by simp [hc, hG0]⟩
  · have hstar : star c • G = c • G := by
      calc star c • G = (c • G)ᴴ := by rw [Matrix.conjTranspose_smul, hG.eq]
        _ = Aᴴ := by rw [← hc]
        _ = A := hA.eq
        _ = c • G := hc
    obtain ⟨i, j, hij⟩ : ∃ i j, G i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hG0 (Matrix.ext h)
    have hc_conj : star c = c :=
      mul_right_cancel₀ hij (by simpa using congrFun (congrFun hstar i) j)
    exact ⟨c.re, by rw [hc, Complex.conj_eq_iff_re.mp hc_conj]⟩

/-- **Uniqueness of the unitary-invariant Hermitian form (matrix form):** over `ℂ`, every
Hermitian matrix `A` on `∀ τ, BoundedSSYT (N τ) (μ τ)` invariant under `∏_τ U(N_τ)` acting by
`schurMatrix` is a real scalar multiple of `kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ))`. -/
theorem exists_eq_real_smul_kroneckerPi_gramMatrix_of_isHermitian
    {A : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ}
    (hA : A.IsHermitian)
    (hinv : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)))ᴴ * A *
        kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) = A) :
    ∃ r : ℝ, A = (r : ℂ) • kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) := by
  classical
  set G : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ :=
    kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ))
  have hG_pos : G.PosDef := posDef_kroneckerPi_gramMatrix fun x hx ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.pos_iff]
    exact ⟨Complex.normSq_pos.mpr hx, rfl⟩
  have hG_unit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG_pos.isUnit
  have hcomm : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      (G⁻¹ * A) * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) =
        kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) *
          (G⁻¹ * A) := by
    intro u
    set Su := kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ))
    set Su' :=
      kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((u⁻¹) τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ))
    have hSu_mul : Su' * Su = 1 := by
      rw [← kroneckerPi_mul, ← kroneckerPi_one]
      refine congrArg kroneckerPi (funext fun τ ↦ ?_)
      rw [← schurMatrix_mul]
      have : ((u⁻¹) τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ) *
          (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ) = 1 := by simp [Pi.inv_apply]
      rw [this, schurMatrix_one]
    have hG_comm : Su'ᴴ * G = G * Su := by
      have hG_inv : Su'ᴴ * G * Su' = G := by
        rw [conjTranspose_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul]
        exact congrArg kroneckerPi (funext fun τ ↦
          conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup ((u⁻¹) τ).prop)
      calc Su'ᴴ * G = (Su'ᴴ * G * Su') * Su := by rw [Matrix.mul_assoc, hSu_mul, Matrix.mul_one]
        _ = G * Su := by rw [hG_inv]
    have hA_comm : Su'ᴴ * A = A * Su := by
      calc Su'ᴴ * A = (Su'ᴴ * A * Su') * Su := by rw [Matrix.mul_assoc, hSu_mul, Matrix.mul_one]
        _ = A * Su := by rw [hinv u⁻¹]
    have hmul : G * (Su * (G⁻¹ * A)) = G * ((G⁻¹ * A) * Su) := by
      calc G * (Su * (G⁻¹ * A)) = (Su'ᴴ * G) * (G⁻¹ * A) := by rw [← Matrix.mul_assoc, hG_comm]
        _ = Su'ᴴ * A := by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc G,
              Matrix.mul_nonsing_inv G hG_unit, Matrix.one_mul]
        _ = (G * G⁻¹) * A * Su := by rw [hA_comm, Matrix.mul_nonsing_inv G hG_unit, Matrix.one_mul]
        _ = G * ((G⁻¹ * A) * Su) := by simp only [Matrix.mul_assoc]
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG_unit, Matrix.one_mul] using
      (congrArg (G⁻¹ * ·) hmul).symm
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_kroneckerPi_schurMatrix hcomm
  refine exists_eq_real_smul_of_eq_smul_of_isHermitian (c := c) hA hG_pos.isHermitian ?_
  calc A = G * (G⁻¹ * A) := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG_unit,
          Matrix.one_mul]
    _ = c • G := by rw [hc, Matrix.mul_smul, Matrix.mul_one]

/-- **Uniqueness of the unitary-invariant Hermitian form (sesquilinear-form version):** over `ℂ`,
if `A` is Hermitian and `star (S(u) *ᵥ ξ) ⬝ᵥ (A *ᵥ (S(u) *ᵥ η)) = star ξ ⬝ᵥ (A *ᵥ η)` for all
`u ∈ ∏_τ U(N_τ)` and all vectors `ξ, η`, then `A` is a real scalar multiple of
`kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ))`. -/
theorem exists_eq_real_smul_kroneckerPi_gramMatrix_of_star_dotProduct_mulVec
    {A : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ}
    (hA : A.IsHermitian)
    (hinv : ∀ (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ)
      (ξ η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ),
      star (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ ℂ)) *ᵥ ξ) ⬝ᵥ
          (A *ᵥ (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ ℂ)) *ᵥ η)) =
        star ξ ⬝ᵥ (A *ᵥ η)) :
    ∃ r : ℝ, A = (r : ℂ) • kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) := by
  classical
  refine exists_eq_real_smul_kroneckerPi_gramMatrix_of_isHermitian hA fun u ↦ ?_
  ext i j
  have h := hinv u (Pi.single i 1) (Pi.single j 1)
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec, vecMul_vecMul] at h
  simpa [Matrix.mulVec_single, Matrix.single_vecMul, dotProduct_single] using h

/-- **Single-place uniqueness of the unitary-invariant Hermitian form:** over `ℂ`, every Hermitian
matrix `A` on `BoundedSSYT N μ` invariant under `U(N)` acting by `schurMatrix μ` is a real scalar
multiple of `gramMatrix ℂ N μ`. -/
theorem exists_eq_real_smul_gramMatrix_of_isHermitian {N : ℕ} {μ : YoungDiagram}
    {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℂ} (hA : A.IsHermitian)
    (hinv : ∀ u : unitaryGroup (Fin N) ℂ,
      (schurMatrix μ (u : Matrix (Fin N) (Fin N) ℂ))ᴴ * A *
        schurMatrix μ (u : Matrix (Fin N) (Fin N) ℂ) = A) :
    ∃ r : ℝ, A = (r : ℂ) • gramMatrix ℂ N μ := by
  let e : (PUnit.{1} → BoundedSSYT N μ) ≃ BoundedSSYT N μ := Equiv.funUnique PUnit.{1} _
  have hA' : (A.submatrix e e).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_submatrix, hA.eq]
  obtain ⟨r, hr⟩ := exists_eq_real_smul_kroneckerPi_gramMatrix_of_isHermitian
    (Φ := PUnit.{1}) (N := fun _ ↦ N) (μ := fun _ ↦ μ) hA' fun u ↦ by
      have hSu : kroneckerPi (fun _ : PUnit.{1} ↦ schurMatrix μ (u PUnit.unit : Matrix _ _ ℂ)) =
          (schurMatrix μ (u PUnit.unit : Matrix _ _ ℂ)).submatrix e e := by
        ext a b; simp [kroneckerPi_apply, e]
      rw [hSu, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv _ _ e e e, Matrix.submatrix_mul_equiv _ _ e e e,
        hinv (u PUnit.unit)]
  refine ⟨r, ?_⟩
  ext i j
  have hij := congrFun (congrFun hr (e.symm i)) (e.symm j)
  simpa [kroneckerPi_apply, e] using hij

end Uniqueness

end TauCeti.DualWeylModule
