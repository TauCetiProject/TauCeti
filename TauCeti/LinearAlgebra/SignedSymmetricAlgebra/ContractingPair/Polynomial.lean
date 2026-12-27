/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.Comparison
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Differential and homotopy on the polynomial tensor product

Transport the pair to the ordinary tensor product of the symmetric algebra
on the even variables with the exterior algebra on the odd variables.
Its augmentation sets all variables to zero. Both operators change antifield
number by one and the homotopy identity holds for arbitrary polynomials.
-/

public section

noncomputable section

namespace TauCeti.KoszulTate

open SignedSym
open scoped TensorProduct

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

local notation "T" => SymmetricAlgebra R V ⊗[R] ExteriorAlgebra R V
local notation "G" => grading R V

/-- Evaluation at zero in both polynomial factors, over any commutative ring. -/
def tensorAugmentation : T →ₐ[R] R :=
  Algebra.TensorProduct.productMap SymmetricAlgebra.algebraMapInv ExteriorAlgebra.algebraMapInv

@[simp] theorem tensorAugmentation_symmetric (x : V) :
    tensorAugmentation R V (SymmetricAlgebra.ι R V x ⊗ₜ[R] 1) = 0 := by
  rw [tensorAugmentation, Algebra.TensorProduct.productMap_left_apply,
    SymmetricAlgebra.algebraMapInv_ι]

@[simp] theorem tensorAugmentation_exterior (x : V) :
    tensorAugmentation R V (1 ⊗ₜ[R] ExteriorAlgebra.ι R x) = 0 := by
  rw [tensorAugmentation, Algebra.TensorProduct.productMap_right_apply,
    ExteriorAlgebra.algebraMapInv_ι]

private theorem nonpositive_piece {p : ℤ} {a : SignedSym G} (ha : a ∈ signedSymPiece G p)
    (hp : p ≤ 0) : (p < 0 → a = 0) ∧ algebraMap R _ (augmentation G a) = a := by
  refine homogeneous_induction G (P := fun p a ↦ p ≤ 0 →
    (p < 0 → a = 0) ∧ algebraMap R _ (augmentation G a) = a)
    (by simp) ?_ ?_ (by simp) ?_ ?_ ha hp
  · intro p x hx h
    rw [mem_grading_iff] at hx
    have hx0 : x = 0 := Prod.ext (hx.1 (by omega)) (hx.2 (by omega))
    simp [hx0]
  · intro p q a b ha hb h
    by_cases h₁ : p < 0
    · simp [(ha h₁.le).1 h₁]
    by_cases h₂ : q < 0
    · simp [(hb h₂.le).1 h₂]
    refine ⟨by omega, ?_⟩
    rw [map_mul, map_mul, (ha (by omega)).2, (hb (by omega)).2]
  · intro p x y hx hy h
    exact ⟨fun hl ↦ by rw [(hx h).1 hl, (hy h).1 hl, add_zero],
      by rw [map_add, map_add, (hx h).2, (hy h).2]⟩
  · intro p r x hx h
    refine ⟨fun hl ↦ by rw [(hx h).1 hl, smul_zero], ?_⟩
    rw [map_smul, smul_eq_mul, map_mul, (hx h).2, Algebra.smul_def]

variable [Invertible (2 : R)]

local notation "E" => tensorEquiv R V

/-- The antifield-number grading transported to the polynomial tensor product. -/
def tensorGrading : InternalGrading R T ℤ :=
  (InternalGrading.ofDecomposition (signedSymPiece G)).map (tensorEquiv R V).toLinearEquiv

/-- The submodule of polynomials of antifield number `p`. -/
abbrev tensorPiece : ℤ → Submodule R T := (tensorGrading R V).piece

theorem tensorEquiv_mem_tensorPiece_iff (p : ℤ) (a : SignedSym G) :
    E a ∈ tensorPiece R V p ↔ a ∈ signedSymPiece G p := by
  simpa only [tensorPiece, tensorGrading, InternalGrading.ofDecomposition_piece,
    AlgEquiv.toLinearEquiv_apply] using
    InternalGrading.apply_mem_map_piece_iff
      (InternalGrading.ofDecomposition (signedSymPiece G)) (tensorEquiv R V).toLinearEquiv p a

instance : SetLike.GradedMonoid (tensorPiece R V) := by
  have h : tensorPiece R V = fun p ↦
      (signedSymPiece G p).map (tensorEquiv R V).toAlgHom.toLinearMap := by
    funext p
    rw [tensorPiece, tensorGrading, InternalGrading.map_piece,
      InternalGrading.ofDecomposition_piece, AlgEquiv.toAlgHom_toLinearMap]
  rw [h]
  exact TauCeti.GradedAlgebra.gradedMonoid_map (signedSymPiece G) (tensorEquiv R V).toAlgHom

instance : GradedAlgebra (tensorPiece R V) :=
  (tensorGrading R V).isInternal.gradedAlgebra

theorem symmetric_mem_tensorPiece (x : V) :
    SymmetricAlgebra.ι R V x ⊗ₜ[R] 1 ∈ tensorPiece R V 2 := by
  rw [← tensorEquiv_c, tensorEquiv_mem_tensorPiece_iff]
  exact c_mem_signedSymPiece R V x

theorem exterior_mem_tensorPiece (x : V) :
    1 ⊗ₜ[R] ExteriorAlgebra.ι R x ∈ tensorPiece R V 1 := by
  rw [← tensorEquiv_z, tensorEquiv_mem_tensorPiece_iff]
  exact z_mem_signedSymPiece R V x

@[simp] theorem tensorAugmentation_tensorEquiv (x : SignedSym G) :
    tensorAugmentation R V (E x) = augmentation G x := by
  have he : (tensorAugmentation R V).comp (tensorEquiv R V).toAlgHom = augmentation G := by
    apply SignedSym.hom_ext G
    rintro ⟨v, w⟩
    have h : generator G (v, w) = c R V v + z R V w := by
      rw [c_apply, z_apply, ← map_add]
      simp
    rw [augmentation_generator, h]
    simp
  exact DFunLike.congr_fun he x

local notation "A" => tensorAugmentation R V

theorem tensorPiece_eq_bot_of_neg {p : ℤ} (hp : p < 0) : tensorPiece R V p = ⊥ := by
  refine eq_bot_iff.mpr fun a ha ↦ ?_
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorEquiv_mem_tensorPiece_iff] at ha
  rw [(nonpositive_piece R V ha hp.le).1 hp, map_zero]
  exact zero_mem _

theorem algebraMap_tensorAugmentation_of_mem {a : T} (ha : a ∈ tensorPiece R V 0) :
    algebraMap R T (A a) = a := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorEquiv_mem_tensorPiece_iff] at ha
  rw [tensorAugmentation_tensorEquiv, ← (tensorEquiv R V).commutes,
    (nonpositive_piece R V ha le_rfl).2]

/-- Degree zero consists precisely of coefficients. -/
def tensorPieceZeroEquiv : tensorPiece R V 0 ≃ₗ[R] R where
  toFun x := A x.val
  invFun r := ⟨algebraMap R T r, SetLike.algebraMap_mem_graded _ _⟩
  left_inv x := Subtype.ext (algebraMap_tensorAugmentation_of_mem R V x.property)
  right_inv r := (tensorAugmentation R V).commutes r
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

@[simp] theorem tensorPieceZeroEquiv_apply (x : tensorPiece R V 0) :
    tensorPieceZeroEquiv R V x = A x.val := (rfl)

@[simp] theorem coe_tensorPieceZeroEquiv_symm_apply (r : R) :
    ((tensorPieceZeroEquiv R V).symm r).val = algebraMap R T r := (rfl)

/-- The polynomial differential sends each symmetric generator to its exterior partner. -/
def tensorDifferential : Module.End R T :=
  (tensorEquiv R V).toLinearEquiv.conj (differential R V)

local notation "D" => tensorDifferential R V

@[simp] theorem tensorDifferential_tensorEquiv (x : SignedSym G) :
    D (E x) = E (differential R V x) := by
  simp [tensorDifferential, LinearEquiv.conj_apply_apply]

theorem tensorDifferential_algebraMap (r : R) : D (algebraMap R T r) = 0 := by
  rw [← (tensorEquiv R V).commutes, tensorDifferential_tensorEquiv, differential_algebraMap,
    map_zero]

@[simp] theorem tensorDifferential_symmetric (x : V) :
    D (SymmetricAlgebra.ι R V x ⊗ₜ[R] 1) = 1 ⊗ₜ[R] ExteriorAlgebra.ι R x := by
  rw [← tensorEquiv_c, tensorDifferential_tensorEquiv, differential_c, tensorEquiv_z]

@[simp] theorem tensorDifferential_exterior (x : V) :
    D (1 ⊗ₜ[R] ExteriorAlgebra.ι R x) = 0 := by
  rw [← tensorEquiv_z, tensorDifferential_tensorEquiv, differential_z, map_zero]

@[simp] theorem tensorDifferential_tensorDifferential (a : T) : D (D a) = 0 := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  simp

theorem tensorDifferential_mem_tensorPiece {p : ℤ} {a : T} (ha : a ∈ tensorPiece R V p) :
    D a ∈ tensorPiece R V (p - 1) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorEquiv_mem_tensorPiece_iff] at ha
  rw [tensorDifferential_tensorEquiv, tensorEquiv_mem_tensorPiece_iff]
  exact (isHomogeneous_differential R V).map_mem ha

theorem tensorDifferential_mul {p : ℤ} {a : T} (ha : a ∈ tensorPiece R V p) (b : T) :
    D (a * b) = D a * b + ((-1 : ℤˣ) ^ p) • (a * D b) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  obtain ⟨y, rfl⟩ := (tensorEquiv R V).surjective b
  rw [tensorEquiv_mem_tensorPiece_iff] at ha
  rw [← map_mul, tensorDifferential_tensorEquiv, differential_mul R V ha, map_add,
    map_zsmul_unit, map_mul, map_mul, tensorDifferential_tensorEquiv,
    tensorDifferential_tensorEquiv]

@[simp] theorem tensorAugmentation_tensorDifferential (a : T) :
    tensorAugmentation R V (D a) = 0 := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorDifferential_tensorEquiv, tensorAugmentation_tensorEquiv,
    differential_eq_endDerivation, augmentation_endDerivation]

variable [Algebra ℚ R]

/-- The reverse derivation normalized by the sum of the two polynomial lengths. -/
def tensorHomotopy : Module.End R T :=
  (tensorEquiv R V).toLinearEquiv.conj (homotopy R V)

local notation "H" => tensorHomotopy R V

@[simp] theorem tensorHomotopy_tensorEquiv (x : SignedSym G) :
    H (E x) = E (homotopy R V x) := by
  simp [tensorHomotopy, LinearEquiv.conj_apply_apply]

theorem tensorHomotopy_algebraMap (r : R) : H (algebraMap R T r) = 0 := by
  rw [← (tensorEquiv R V).commutes, tensorHomotopy_tensorEquiv, homotopy_algebraMap, map_zero]

@[simp] theorem tensorHomotopy_symmetric (x : V) :
    H (SymmetricAlgebra.ι R V x ⊗ₜ[R] 1) = 0 := by
  rw [← tensorEquiv_c, tensorHomotopy_tensorEquiv, homotopy_c, map_zero]

@[simp] theorem tensorHomotopy_exterior (x : V) :
    H (1 ⊗ₜ[R] ExteriorAlgebra.ι R x) = SymmetricAlgebra.ι R V x ⊗ₜ[R] 1 := by
  rw [← tensorEquiv_z, tensorHomotopy_tensorEquiv, homotopy_z, tensorEquiv_c]

@[simp] theorem tensorHomotopy_tensorHomotopy (a : T) : H (H a) = 0 := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  simp

theorem tensorHomotopy_mem_tensorPiece {p : ℤ} {a : T} (ha : a ∈ tensorPiece R V p) :
    H a ∈ tensorPiece R V (p + 1) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorEquiv_mem_tensorPiece_iff] at ha
  rw [tensorHomotopy_tensorEquiv, tensorEquiv_mem_tensorPiece_iff]
  exact (isHomogeneous_homotopy R V).map_mem ha

/-- The polynomial contraction is a homotopy to the inclusion of the constant term. -/
theorem tensorDifferential_tensorHomotopy_add_tensorHomotopy_tensorDifferential (a : T) :
    D (H a) + H (D a) = a - algebraMap R T (tensorAugmentation R V a) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorHomotopy_tensorEquiv, tensorDifferential_tensorEquiv,
    tensorDifferential_tensorEquiv, tensorHomotopy_tensorEquiv, ← map_add,
    differential_homotopy_add_homotopy_differential, map_sub, AlgEquiv.commutes,
    tensorAugmentation_tensorEquiv]

/-- Every cycle of nonzero antifield number bounds inside the polynomial tensor product. -/
theorem tensorDifferential_tensorHomotopy_of_cycle {p : ℤ} (hp : p ≠ 0) {a : T}
    (ha : a ∈ tensorPiece R V p) (h : D a = 0) : D (H a) = a := by
  have he : tensorAugmentation R V a = 0 := by
    obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
    rw [tensorEquiv_mem_tensorPiece_iff] at ha
    exact (tensorAugmentation_tensorEquiv R V x).trans
      (augmentation_eq_zero_of_mem_signedSymPiece hp ha)
  simpa only [h, he, map_zero, add_zero, sub_zero] using
    tensorDifferential_tensorHomotopy_add_tensorHomotopy_tensorDifferential R V a

@[simp] theorem tensorAugmentation_tensorHomotopy (a : T) :
    tensorAugmentation R V (H a) = 0 := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorHomotopy_tensorEquiv, tensorAugmentation_tensorEquiv, homotopy_eq_radialHomotopy,
    radialHomotopy_apply, invLength_endDerivation, augmentation_endDerivation]

/-- The polynomial tensor product retracts onto its constant term. -/
def tensorContraction : LinearSpecialContraction D (0 : Module.End R R) where
  incl := Algebra.linearMap R T
  proj := (tensorAugmentation R V).toLinearMap
  homotopy := H
  dM_comp_incl := by
    apply LinearMap.ext
    intro r
    simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.zero_apply, map_zero]
      using tensorDifferential_algebraMap R V r
  proj_comp_dM := LinearMap.ext (tensorAugmentation_tensorDifferential R V)
  proj_comp_incl := LinearMap.ext fun r ↦ (tensorAugmentation R V).commutes r
  dM_comp_homotopy_add_homotopy_comp_dM :=
    LinearMap.ext (tensorDifferential_tensorHomotopy_add_tensorHomotopy_tensorDifferential R V)
  homotopy_comp_incl := LinearMap.ext (tensorHomotopy_algebraMap R V)
  proj_comp_homotopy := LinearMap.ext (tensorAugmentation_tensorHomotopy R V)
  homotopy_comp_homotopy := LinearMap.ext (tensorHomotopy_tensorHomotopy R V)

@[simp] theorem tensorContraction_incl :
    (tensorContraction R V).incl = Algebra.linearMap R T := (rfl)

@[simp] theorem tensorContraction_proj :
    (tensorContraction R V).proj = (tensorAugmentation R V).toLinearMap := (rfl)

@[simp] theorem tensorContraction_homotopy :
    (tensorContraction R V).homotopy = H := (rfl)

end TauCeti.KoszulTate
