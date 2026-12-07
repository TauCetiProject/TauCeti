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
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# Uniqueness of the unitary-invariant Hermitian form on dual Weyl modules

Over `ℂ`, every Hermitian matrix (equivalently, every Hermitian sesquilinear form) on
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ` that is invariant under `∏_τ U(N_τ)` acting via
`kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ))` is a real scalar multiple of the multi-place Weyl
Gram matrix `kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ))`. This combines positive definiteness
of the Gram matrix (`TauCeti.DualWeylModule.posDef_kroneckerPi_gramMatrix`) with multi-place
Schur's lemma (`TauCeti.DualWeylModule.exists_eq_smul_one_of_commute_kroneckerPi_schurMatrix`).

## Main results

* `TauCeti.DualWeylModule.kroneckerPi_tensorEmbedding_mulVec_injective` and
  `TauCeti.DualWeylModule.posDef_kroneckerPi_gramMatrix`: injectivity of the multi-place tensor
  embedding and positive definiteness of the multi-place Weyl Gram matrix.
* `TauCeti.DualWeylModule.kroneckerPi_schurMatrix_inv_mul`: the multi-place Schur matrix of `u⁻¹`
  is a left inverse of the multi-place Schur matrix of `u` for `u ∈ ∏_τ U(N_τ)`.
* `exists_eq_real_smul_kroneckerPi_gramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq` (in
  `TauCeti.DualWeylModule`): every `∏_τ U(N_τ)`-invariant Hermitian matrix is a real multiple of
  the multi-place Gram matrix.
* `TauCeti.DualWeylModule.exists_eq_real_smul_kroneckerPi_gramMatrix_of_star_dotProduct_mulVec`:
  the same uniqueness stated in sesquilinear-form terms.
* `exists_eq_real_smul_gramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq` (in
  `TauCeti.DualWeylModule`): single-place uniqueness of a `U(N)`-invariant Hermitian matrix.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.
* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003), II.8.17.

## Provenance

Original formalization built on
`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic`,
`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint`, and
`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible`.
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace TauCeti.DualWeylModule

section MultiPlacePosDef

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}

/-- The multi-place tensor embedding `kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ))` has
injective `mulVec` over every commutative ring `R`. -/
theorem kroneckerPi_tensorEmbedding_mulVec_injective [DecidableEq Φ] :
    Function.Injective (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ))).mulVec := by
  classical
  let emb : (∀ τ, BoundedSSYT (N τ) (μ τ)) → (∀ τ, ColumnStrictFilling (N τ) (μ τ)) :=
    fun T τ ↦ ColumnStrictFilling.ofBoundedSSYT (T τ)
  have h1 : (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ))).submatrix emb id = 1 :=
    (Matrix.kroneckerPi_submatrix
      (e := fun τ ↦ ColumnStrictFilling.ofBoundedSSYT (N := N τ) (μ := μ τ))
      (f := fun _ ↦ id) (fun τ ↦ tensorEmbedding R (N τ) (μ τ))).symm.trans
      (by simp only [submatrix_tensorEmbedding_ofBoundedSSYT, kroneckerPi_one])
  intro v₁ v₂ hv
  have hsub₁ := submatrix_mulVec_equiv (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ)))
    v₁ emb (Equiv.refl _)
  have hsub₂ := submatrix_mulVec_equiv (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ)))
    v₂ emb (Equiv.refl _)
  rw [Equiv.coe_refl, h1, one_mulVec] at hsub₁ hsub₂
  rw [hsub₁, hsub₂]
  simpa using congrArg (· ∘ emb) hv

/-- **Multi-place positive definiteness of the Weyl Gram matrix:** over any commutative star ring
with a translation-invariant partial order in which `0 < star x * x` for every `x ≠ 0` (such as
`ℤ`, `ℚ`, `ℝ`, or `ℂ`), `kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ))` is positive definite. -/
theorem posDef_kroneckerPi_gramMatrix [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R]
    (h : ∀ x : R, x ≠ 0 → 0 < star x * x) :
    (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ))).PosDef := by
  classical
  have hG_eq : kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) =
      (kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ)))ᴴ *
        kroneckerPi (fun τ ↦ tensorEmbedding R (N τ) (μ τ)) := by
    rw [conjTranspose_kroneckerPi, ← kroneckerPi_mul]
    refine congrArg kroneckerPi (funext fun τ ↦ ?_)
    rw [gramMatrix_def, ← conjTranspose_tensorEmbedding]
  rw [hG_eq]
  exact PosDef.conjTranspose_mul_self_of_star_mul_self_pos h _
    kroneckerPi_tensorEmbedding_mulVec_injective

end MultiPlacePosDef

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}

/-- For any family of unitary matrices `u ∈ ∏_τ U(N_τ)`, the multi-place Schur matrix of `u⁻¹` is
a left inverse of the multi-place Schur matrix of `u`. -/
theorem kroneckerPi_schurMatrix_inv_mul {R : Type*} [CommRing R] [StarRing R]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (u : ∀ τ, unitaryGroup (Fin (N τ)) R) :
    kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((u⁻¹) τ : Matrix (Fin (N τ)) (Fin (N τ)) R)) *
        kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) R)) = 1 := by
  rw [← kroneckerPi_mul, ← kroneckerPi_one]
  refine congrArg kroneckerPi (funext fun τ ↦ ?_)
  rw [← schurMatrix_mul]
  have hτ : ((u⁻¹) τ : Matrix (Fin (N τ)) (Fin (N τ)) R) *
      (u τ : Matrix (Fin (N τ)) (Fin (N τ)) R) = 1 := by
    simp [Pi.inv_apply]
  rw [hτ, schurMatrix_one]

/-- **Uniqueness of the unitary-invariant Hermitian form (matrix form):** over `ℂ`, every
Hermitian matrix `A` on `∀ τ, BoundedSSYT (N τ) (μ τ)` invariant under `∏_τ U(N_τ)` acting by
`schurMatrix` is a real scalar multiple of `kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ))`. -/
theorem exists_eq_real_smul_kroneckerPi_gramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq
    {A : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ}
    (hA : A.IsHermitian)
    (hinv : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)))ᴴ * A *
        kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) = A) :
    ∃ r : ℝ, A = (r : ℂ) • kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) := by
  classical
  set G : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ :=
    kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ))
  have hG_pos : G.PosDef := posDef_kroneckerPi_gramMatrix fun _ hx ↦
    star_mul_self_pos (isRegular_iff_ne_zero.mpr hx)
  have hG_unit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG_pos.isUnit
  have hcomm : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      (G⁻¹ * A) * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) =
        kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) *
          (G⁻¹ * A) := fun u ↦ by
    have hG_inv :
        (kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((u⁻¹) τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)))ᴴ *
          G * kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((u⁻¹) τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) =
        G := by
      rw [conjTranspose_kroneckerPi_mul_mul]
      exact congrArg kroneckerPi (funext fun τ ↦
        conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup ((u⁻¹) τ).prop)
    exact Matrix.commute_inv_mul_of_mul_mul_eq hG_unit
      (kroneckerPi_schurMatrix_inv_mul u) hG_inv (hinv u⁻¹)
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_kroneckerPi_schurMatrix hcomm
  refine hA.exists_eq_real_smul_of_eq_smul (c := c) hG_pos.isHermitian ?_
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
  refine exists_eq_real_smul_kroneckerPi_gramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq hA
    fun u ↦ ?_
  ext i j
  have h := hinv u (Pi.single i 1) (Pi.single j 1)
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec, vecMul_vecMul] at h
  simpa [Matrix.mulVec_single, Matrix.single_vecMul, dotProduct_single] using h

/-- **Single-place uniqueness of the unitary-invariant Hermitian form:** over `ℂ`, every Hermitian
matrix `A` on `BoundedSSYT N μ` invariant under `U(N)` acting by `schurMatrix μ` is a real scalar
multiple of `gramMatrix ℂ N μ`. -/
theorem exists_eq_real_smul_gramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq
    {N : ℕ} {μ : YoungDiagram} {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℂ}
    (hA : A.IsHermitian)
    (hinv : ∀ u : unitaryGroup (Fin N) ℂ,
      (schurMatrix μ (u : Matrix (Fin N) (Fin N) ℂ))ᴴ * A *
        schurMatrix μ (u : Matrix (Fin N) (Fin N) ℂ) = A) :
    ∃ r : ℝ, A = (r : ℂ) • gramMatrix ℂ N μ := by
  let e : (PUnit.{1} → BoundedSSYT N μ) ≃ BoundedSSYT N μ :=
    Equiv.piUnique (fun _ : PUnit.{1} ↦ BoundedSSYT N μ)
  have hA' : (A.submatrix e e).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_submatrix, hA.eq]
  obtain ⟨r, hr⟩ :=
    exists_eq_real_smul_kroneckerPi_gramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq
      (Φ := PUnit.{1}) (N := fun _ ↦ N) (μ := fun _ ↦ μ) hA' fun u ↦ by
        rw [Matrix.kroneckerPi_unique (a := fun _ : PUnit.{1} ↦ BoundedSSYT N μ)
          (b := fun _ : PUnit.{1} ↦ BoundedSSYT N μ), Matrix.conjTranspose_submatrix,
          Matrix.submatrix_mul_equiv _ _ e e e, Matrix.submatrix_mul_equiv _ _ e e e,
          hinv (u PUnit.unit)]
  rw [Matrix.kroneckerPi_unique (a := fun _ : PUnit.{1} ↦ BoundedSSYT N μ)
    (b := fun _ : PUnit.{1} ↦ BoundedSSYT N μ)] at hr
  refine ⟨r, ?_⟩
  ext i j
  simpa [e] using congrFun (congrFun hr (e.symm i)) (e.symm j)

end TauCeti.DualWeylModule
