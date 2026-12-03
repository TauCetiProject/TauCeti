/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Isometry
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Orthogonal.Basis
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Hermitian spaces over finite fields

Let `K` be a field with an involution `σ` that is not the identity. If every element fixed by `σ`
is a norm `σ z * z`, then every finite-dimensional hermitian space over `K` has an orthonormal
basis (`TauCeti.SignedHermitianSpace.exists_basis_form_eq_ite`), hence is isometric to the
standard space `∑ σ (xᵢ) yᵢ` of the same dimension
(`TauCeti.SignedHermitianSpace.equivalent_standard_of_forall_exists_mul_eq`). Indeed an
orthogonal basis `x₁, …, xₙ` has diagonal values `aᵢ = h(xᵢ, xᵢ)` fixed by `σ`, and rescaling
`xᵢ` by `zᵢ` with `σ zᵢ * zᵢ = aᵢ⁻¹` makes it orthonormal.

For a quadratic extension of finite fields `E/F` with its nontrivial automorphism `σ`, the norm
`E → F`, `z ↦ σ z * z`, is surjective, and the elements fixed by `σ` are those of `F`
(`Algebra.IsQuadraticExtension.exists_apply_mul_eq_of_finite`). So over `𝔽_{q²}/𝔽_q` every
hermitian space of dimension `n` is isometric to the standard one
(`TauCeti.SignedHermitianSpace.exists_basis_form_eq_ite_of_finite`,
`TauCeti.SignedHermitianSpace.equivalent_standard_of_finite`).

## Main statements

* `TauCeti.SignedHermitianSpace.isometryEquivStandard`: an orthonormal basis gives an isometry
  with the standard hermitian space.
* `TauCeti.SignedHermitianSpace.exists_basis_form_eq_ite`: if `σ` is nontrivial and every fixed
  element is a norm, a finite-dimensional hermitian space has an orthonormal basis.
* `TauCeti.SignedHermitianSpace.equivalent_standard_of_finite`: over a quadratic extension of
  finite fields, every finite-dimensional hermitian space is isometric to the standard one.
-/

public section

open Module

namespace TauCeti.SignedHermitianSpace

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K}
  (H : SignedHermitianSpace K V σ 1)

/-- The value of a hermitian form on two scaled vectors: `h(c x, d y) = σ c * (d * h(x, y))`. -/
private theorem form_smul_smul (c d : K) (x y : V) :
    H.form (c • x) (d • y) = σ c * (d * H.form x y) := by
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
  ring

/-- An **orthonormal basis** `bᵢ`, `h(bᵢ, bⱼ) = δᵢⱼ`, identifies a hermitian space with the
standard space `∑ σ (xᵢ) yᵢ` through the coordinates in `b`. -/
noncomputable def isometryEquivStandard [RingHomInvPair σ σ] {n : Type*} [Fintype n]
    [DecidableEq n] (b : Basis n K V) (hb : ∀ i j, H.form (b i) (b j) = if i = j then 1 else 0) :
    IsometryEquiv H (standard σ n) where
  toLinearEquiv := b.equivFun
  map_app' x y := by
    have key : H.form x y = ∑ i, σ (b.equivFun x i) * b.equivFun y i := by
      conv_lhs => rw [← b.sum_equivFun x, ← b.sum_equivFun y]
      simp only [map_sum, LinearMap.sum_apply, form_smul_smul, hb, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [key]
    simp

/-- The isometry `isometryEquivStandard` sends a vector to its coordinates in the basis. -/
@[simp]
theorem isometryEquivStandard_apply [RingHomInvPair σ σ] {n : Type*} [Fintype n]
    [DecidableEq n] (b : Basis n K V) (hb : ∀ i j, H.form (b i) (b j) = if i = j then 1 else 0)
    (x : V) : H.isometryEquivStandard b hb x = b.equivFun x := by
  simp [← IsometryEquiv.coe_toLinearEquiv, isometryEquivStandard]

/-- **Orthonormal bases.** Over a field whose involution `σ` is not the identity, if every element
fixed by `σ` is a norm `σ z * z`, then a finite-dimensional hermitian space has an orthonormal
basis: rescale an orthogonal basis by elements whose norms are the inverse diagonal values. -/
theorem exists_basis_form_eq_ite [FiniteDimensional K V] (hσ : ∃ z, σ z ≠ z)
    (hN : ∀ a, σ a = a → ∃ z, σ z * z = a) :
    ∃ b : Basis (Fin (finrank K V)) K V,
      ∀ i j, H.form (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨b, hb, hb₀⟩ := H.exists_isOrthoᵢ_basis hσ
  have hfix (i) : σ (H.form (b i) (b i))⁻¹ = (H.form (b i) (b i))⁻¹ := by
    rw [map_inv₀, H.apply_form_self, one_smul]
  choose z hz using fun i ↦ hN _ (hfix i)
  have hz₀ (i) : z i ≠ 0 := by
    rintro h
    have := hz i
    rw [h, mul_zero] at this
    exact inv_ne_zero (hb₀ i) this.symm
  refine ⟨b.unitsSMul fun i ↦ Units.mk0 (z i) (hz₀ i), fun i j ↦ ?_⟩
  rw [Basis.unitsSMul_apply, Basis.unitsSMul_apply, Units.smul_def, Units.smul_def, Units.val_mk0,
    Units.val_mk0, form_smul_smul]
  split_ifs with h
  · subst h
    rw [← mul_assoc, hz, inv_mul_cancel₀ (hb₀ i)]
  · rw [show H.form (b i) (b j) = 0 from hb h, mul_zero, mul_zero]

/-- Over a field whose involution `σ` is not the identity, if every element fixed by `σ` is a norm
`σ z * z`, then every finite-dimensional hermitian space is isometric to the standard space of the
same dimension. -/
theorem equivalent_standard_of_forall_exists_mul_eq [RingHomInvPair σ σ] [FiniteDimensional K V]
    (hσ : ∃ z, σ z ≠ z) (hN : ∀ a, σ a = a → ∃ z, σ z * z = a) :
    Equivalent H (standard σ (Fin (finrank K V))) := by
  obtain ⟨b, hb⟩ := H.exists_basis_form_eq_ite hσ hN
  exact (H.isometryEquivStandard b hb).equivalent

end Field

end TauCeti.SignedHermitianSpace

/-- **The norm of a quadratic extension of finite fields is surjective.** For a quadratic
extension `E/F` with `E` finite and its nontrivial automorphism `σ`, every element fixed by `σ` is
a norm `σ z * z`. -/
theorem Algebra.IsQuadraticExtension.exists_apply_mul_eq_of_finite {F E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E}
    (hσ : σ ≠ 1) {a : E} (ha : σ a = a) : ∃ z, σ z * z = a := by
  obtain ⟨c, rfl⟩ := (mem_range_algebraMap_iff_apply_eq_self F E hσ).2 ha
  obtain ⟨z, rfl⟩ := FiniteField.norm_surjective F E c
  exact ⟨z, by rw [algebraMap_norm_eq_mul F E hσ, mul_comm]⟩

namespace TauCeti.SignedHermitianSpace

section FiniteField

variable {F E V : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
  [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] (H : SignedHermitianSpace E V (σ : E →+* E) 1)

/-- **Hermitian spaces over finite fields have orthonormal bases.** For a quadratic extension of
finite fields `E/F` with its nontrivial automorphism `σ`, every finite-dimensional hermitian space
has an orthonormal basis. -/
theorem exists_basis_form_eq_ite_of_finite (hσ : σ ≠ 1) :
    ∃ b : Basis (Fin (finrank E V)) E V,
      ∀ i j, H.form (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨z, hz⟩ : ∃ z, σ z ≠ z := by
    by_contra! h
    exact hσ (AlgEquiv.ext h)
  exact H.exists_basis_form_eq_ite ⟨z, hz⟩ fun a ha ↦
    Algebra.IsQuadraticExtension.exists_apply_mul_eq_of_finite hσ ha

/-- **Classification of hermitian spaces over finite fields.** For a quadratic extension of finite
fields `E/F` with its nontrivial automorphism `σ`, every finite-dimensional hermitian space is
isometric to the standard space `∑ σ (xᵢ) yᵢ` of the same dimension. -/
theorem equivalent_standard_of_finite [RingHomInvPair (σ : E →+* E) (σ : E →+* E)]
    (hσ : σ ≠ 1) : Equivalent H (standard (σ : E →+* E) (Fin (finrank E V))) := by
  obtain ⟨b, hb⟩ := H.exists_basis_form_eq_ite_of_finite hσ
  exact (H.isometryEquivStandard b hb).equivalent

end FiniteField

end TauCeti.SignedHermitianSpace
