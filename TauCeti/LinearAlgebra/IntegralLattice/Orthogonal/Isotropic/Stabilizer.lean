/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isometry
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Quotient
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Transvection

/-!
# Isometries fixing an isotropic vector

The stabilizer of a lattice vector acts on the quotient of its orthogonal complement
by the radical. For a nondegenerate lattice and an isotropic vector `δ` admitting a
partner `e` with `δ · e = 1`, this action is split surjective. Its kernel consists
of Eichler transvections along `δ`. No condition on the norm of `e` is needed.

The section fixes the plane spanned by `δ` and `e` pointwise. It acts through the
canonical identification of the orthogonal summand with the isotropic quotient.
Each element of the stabilizer factors into a transvection and this lift of its action.

## Main results

* `mem_ker_isotropicQuotientAction_iff` characterizes the kernel.
* `isotropicQuotientAction_section` gives the splitting identity.
* `exists_eichlerTransvection_mul_isotropicQuotientLift` gives the factorization.
-/

public noncomputable section

open Submodule Module

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  (δ : L)

local notation "E" => L.isotropicQuotient δ
local notation "P" => L.integralForm.orthogonal (ℤ ∙ δ)
local notation "q" => L.isotropicQuotientMap δ

/-- The integral isometries fixing a specified lattice vector. -/
def vectorStabilizer : Subgroup (Isometry L L) :=
  (MulAction.stabilizer (L ≃ₗ[ℤ] L) δ).comap (Isometry.carrierEquivHom L)

/-- An isometry belongs to the stabilizer exactly when it fixes the vector. -/
@[simp] theorem mem_vectorStabilizer_iff (g : Isometry L L) :
    g ∈ vectorStabilizer δ ↔ g.carrierEquiv δ = δ := by
  rw [vectorStabilizer, Subgroup.mem_comap, MulAction.mem_stabilizer_iff,
    Isometry.carrierEquivHom_apply]
  rfl

/-- Every element of the stabilizer fixes the specified vector. -/
@[simp] theorem vectorStabilizer_apply (g : vectorStabilizer δ) : g.val.carrierEquiv δ = δ :=
  (mem_vectorStabilizer_iff δ g.val).mp g.property

/-- Restriction of a stabilizer element to the orthogonal complement. -/
def vectorStabilizerOrthogonal (g : vectorStabilizer δ) : P →ₗ[ℤ] P :=
  g.val.carrierEquiv.toLinearMap.restrict fun x hx ↦ by
    rw [LinearMap.BilinForm.mem_orthogonal_span_singleton_iff] at hx ⊢
    have he := g.val.carrierEquiv_map_integralForm δ x
    rw [vectorStabilizer_apply, hx] at he
    exact he

/-- Restriction acts by the ambient isometry on underlying lattice vectors. -/
@[simp] theorem coe_vectorStabilizerOrthogonal (g : vectorStabilizer δ) (x : P) :
    (vectorStabilizerOrthogonal δ g x : L) = g.val.carrierEquiv x := (rfl)

/-- The linear map induced on the quotient of the orthogonal complement by its radical. -/
def isotropicQuotientActionMap (g : vectorStabilizer δ) : E →ₗ[ℤ] E :=
  LinearMap.liftOfSurjective (f := q) (L.restrictRadicalQuotientMap_surjective P)
    ⟨(q).comp (vectorStabilizerOrthogonal δ g), by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, restrictRadicalQuotientMap_eq_zero_iff_forall]
      rw [LinearMap.mem_ker, restrictRadicalQuotientMap_eq_zero_iff_forall] at hx
      intro y
      have h := g.val.carrierEquiv_map_integralForm x (vectorStabilizerOrthogonal δ g⁻¹ y)
      rw [coe_vectorStabilizerOrthogonal, Subgroup.coe_inv, Isometry.carrierEquiv_inv,
        LinearEquiv.apply_symm_apply] at h
      have he := hx (vectorStabilizerOrthogonal δ g⁻¹ y)
      rw [coe_vectorStabilizerOrthogonal, Subgroup.coe_inv, Isometry.carrierEquiv_inv] at he
      exact h.trans he⟩

/-- The induced map acts on representatives by restriction. -/
@[simp] theorem isotropicQuotientActionMap_apply (g : vectorStabilizer δ) (x : P) :
    isotropicQuotientActionMap δ g (q x) = q (vectorStabilizerOrthogonal δ g x) := by
  rw [isotropicQuotientActionMap, LinearMap.equivOfSurjective_apply]
  rfl

/-- The induced maps respect composition. -/
theorem isotropicQuotientActionMap_mul (g h : vectorStabilizer δ) (y : E) :
    isotropicQuotientActionMap δ (g * h) y =
      isotropicQuotientActionMap δ g (isotropicQuotientActionMap δ h y) := by
  obtain ⟨x, rfl⟩ := L.restrictRadicalQuotientMap_surjective P y
  rw [isotropicQuotientActionMap_apply, isotropicQuotientActionMap_apply,
    isotropicQuotientActionMap_apply]
  apply congrArg (q)
  ext
  simp [Isometry.carrierEquiv_mul_apply]

/-- The identity acts trivially on the quotient. -/
@[simp] theorem isotropicQuotientActionMap_one (y : E) :
    isotropicQuotientActionMap δ 1 y = y := by
  obtain ⟨x, rfl⟩ := L.restrictRadicalQuotientMap_surjective P y
  rw [isotropicQuotientActionMap_apply]
  exact congrArg (q) (Subtype.ext (by simp))

/-- The action of the vector stabilizer by integral isometries of the quotient. -/
def isotropicQuotientAction : vectorStabilizer δ →* Isometry E E where
  toFun g := Isometry.ofCarrierEquiv
    (LinearEquiv.ofLinearMap (isotropicQuotientActionMap δ g)
      (isotropicQuotientActionMap δ g⁻¹)
      (LinearMap.ext fun y ↦ by
        rw [LinearMap.comp_apply, ← isotropicQuotientActionMap_mul, mul_inv_cancel,
          isotropicQuotientActionMap_one, LinearMap.id_apply])
      (LinearMap.ext fun y ↦ by
        rw [LinearMap.comp_apply, ← isotropicQuotientActionMap_mul, inv_mul_cancel,
          isotropicQuotientActionMap_one, LinearMap.id_apply])) (by
        intro y z
        obtain ⟨x, rfl⟩ := L.restrictRadicalQuotientMap_surjective P y
        obtain ⟨w, rfl⟩ := L.restrictRadicalQuotientMap_surjective P z
        simp only [LinearEquiv.coe_ofLinearMap, isotropicQuotientActionMap_apply,
          integralForm_restrictRadicalQuotientMap, coe_vectorStabilizerOrthogonal,
          Isometry.carrierEquiv_map_integralForm])
  map_one' := by
    apply Isometry.carrierEquiv_injective
    ext x : 1
    simp
  map_mul' g h := by
    apply Isometry.carrierEquiv_injective
    ext x : 1
    simp [isotropicQuotientActionMap_mul]

/-- The quotient action on a class is represented by the image of its representative. -/
@[simp] theorem isotropicQuotientAction_apply (g : vectorStabilizer δ) (x : P) :
    (isotropicQuotientAction δ g).carrierEquiv (q x) = q (vectorStabilizerOrthogonal δ g x) := by
  simp [isotropicQuotientAction]

variable [L.IsNondegenerate] {δ} {e : L}
  (h0 : L.integralForm δ δ = 0) (he : L.integralForm δ e = 1)

include h0 he in
/-- In a nondegenerate lattice, when the isotropic vector admits a partner pairing to one,
the kernel consists exactly of Eichler transvections. -/
theorem mem_ker_isotropicQuotientAction_iff (g : vectorStabilizer δ) :
    g ∈ (isotropicQuotientAction δ).ker ↔
      ∃ w : L.evenOrthogonal δ, g.val = eichlerTransvection
        (show L.integralNorm δ = 0 by rwa [integralNorm_apply]) w := by
  have hp : IsPrimitive δ := isPrimitive_def.mpr
    ⟨L.integralForm e, (L.isSymm_integralForm.eq e δ).trans he⟩
  rw [MonoidHom.mem_ker, exists_eichlerTransvection_eq_iff_of_integralForm_eq_one _ he,
    and_iff_right (vectorStabilizer_apply δ g)]
  have hh (x : P) : (isotropicQuotientAction δ g).carrierEquiv (q x) = q x ↔
      g.val.carrierEquiv x - x ∈ ℤ ∙ δ := by
    rw [isotropicQuotientAction_apply, ← sub_eq_zero, ← map_sub,
      L.isotropicQuotientMap_eq_zero_iff hp, Submodule.coe_sub, coe_vectorStabilizerOrthogonal]
  constructor
  · intro h x hx
    apply (hh ⟨x, hx⟩).mp
    rw [h, Isometry.carrierEquiv_one_apply]
  · intro h
    apply Isometry.carrierEquiv_injective
    ext y : 1
    obtain ⟨x, rfl⟩ := L.restrictRadicalQuotientMap_surjective P y
    rw [Isometry.carrierEquiv_one_apply]
    exact (hh x).mpr (h x x.property)

open TensorProduct
local notation "H" => span ℤ (Set.range ![δ, e])
local notation "N" => L.integralForm.orthogonal H
local notation "B" => ofIntegralForm (L.integralForm.restrict H) (L.isSymm_integralForm.restrict H)
local notation "s" => L.orthogonalSpanPairEquivIsotropicQuotient h0 he

/-- The orthogonal sum of the plane and the isotropic quotient identifies with the lattice. -/
def isotropicSplittingIsometry : Isometry ((B).orthogonalSum E) L :=
  ((Isometry.refl _).orthogonalSum
    (L.orthogonalSpanPairIsometryIsotropicQuotient h0 he).symm).trans
    (L.orthogonalSplittingIsometry H (L.bijective_restrict_span_pair h0 he))

/-- In the splitting, a plane vector and a class represented in the orthogonal summand add to
their sum in the ambient space. -/
theorem isotropicSplittingIsometry_apply (x : H) (z : N) :
    isotropicSplittingIsometry h0 he (1 ⊗ₜ[ℤ] x, ((s z : E) : _)) =
      ((x : L) : V) + ((z : L) : V) := by
  rw [isotropicSplittingIsometry, Isometry.trans_apply, Isometry.orthogonalSum_apply,
    Isometry.refl_apply, ← Isometry.coe_carrierEquiv_symm_apply,
    carrierEquiv_orthogonalSpanPairIsometryIsotropicQuotient]
  simp only [LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_symm,
    ofIntegralForm.coe_carrierEquiv_apply, orthogonalSplittingIsometry_apply_one_tmul]

/-- Lift quotient isometries by fixing the chosen plane pointwise. -/
def isotropicQuotientLift : Isometry E E →* Isometry L L :=
  (isotropicSplittingIsometry h0 he).conjMulEquiv.toMonoidHom.comp
    ((Isometry.orthogonalSumHom B E).comp (MonoidHom.inr _ _))

/-- The lift acts separately on the plane and its orthogonal complement. -/
theorem isotropicQuotientLift_apply_add (g : Isometry E E) (x : H) (z : N) :
    (isotropicQuotientLift h0 he g).carrierEquiv ((x : L) + z) =
      (x : L) + ((s).symm (g.carrierEquiv (s z)) : L) := by
  apply Subtype.ext
  rw [Isometry.coe_carrierEquiv_apply, Submodule.coe_add, Submodule.coe_add,
    ← isotropicSplittingIsometry_apply h0 he, ← isotropicSplittingIsometry_apply h0 he,
    LinearEquiv.apply_symm_apply]
  simp [isotropicQuotientLift, Isometry.conjMulEquiv_apply,
    Isometry.orthogonalSumHom_apply, Isometry.orthogonalSum_apply,
    Isometry.coe_carrierEquiv_apply]

/-- The lift is the identity on the plane spanned by the chosen pair. -/
theorem isotropicQuotientLift_apply_of_mem (g : Isometry E E) {x : L} (hx : x ∈ H) :
    (isotropicQuotientLift h0 he g).carrierEquiv x = x := by
  simpa only [map_zero, Submodule.coe_zero, add_zero] using
    isotropicQuotientLift_apply_add h0 he g ⟨x, hx⟩ 0

/-- On the orthogonal summand the lift is conjugate to the given quotient action. -/
theorem isotropicQuotientLift_apply_orthogonal (g : Isometry E E) (z : N) :
    (isotropicQuotientLift h0 he g).carrierEquiv z =
      ((s).symm (g.carrierEquiv (s z)) : L) := by
  simpa using isotropicQuotientLift_apply_add h0 he g 0 z

/-- The lift as a homomorphism into the stabilizer of the isotropic vector. -/
def isotropicQuotientSection : Isometry E E →* vectorStabilizer δ :=
  (isotropicQuotientLift h0 he).codRestrict _ fun g ↦ by
    rw [mem_vectorStabilizer_iff]
    exact isotropicQuotientLift_apply_of_mem h0 he g (subset_span ⟨0, rfl⟩)

/-- Forgetting stabilizer membership recovers the lift. -/
@[simp] theorem coe_isotropicQuotientSection (g : Isometry E E) :
    (isotropicQuotientSection h0 he g).val = isotropicQuotientLift h0 he g := (rfl)

/-- The chosen lift is a right inverse to the action on the isotropic quotient. -/
@[simp] theorem isotropicQuotientAction_section (g : Isometry E E) :
    isotropicQuotientAction δ (isotropicQuotientSection h0 he g) = g := by
  apply Isometry.carrierEquiv_injective
  ext y : 1
  obtain ⟨z, rfl⟩ := (s).surjective y
  conv_lhs => rw [orthogonalSpanPairEquivIsotropicQuotient_apply,
    isotropicQuotientAction_apply]
  conv_rhs => rw [← (s).apply_symm_apply (g.carrierEquiv (s z)),
    orthogonalSpanPairEquivIsotropicQuotient_apply]
  apply congrArg (q)
  apply Subtype.ext
  rw [coe_vectorStabilizerOrthogonal, coe_isotropicQuotientSection]
  exact isotropicQuotientLift_apply_orthogonal h0 he g z

include h0 he in
/-- Every quotient isometry lifts when the isotropic vector admits a partner pairing to one. -/
theorem isotropicQuotientAction_surjective :
    Function.Surjective (isotropicQuotientAction δ) :=
  Function.RightInverse.surjective (isotropicQuotientAction_section h0 he)

include h0 he in
/-- With a chosen partner, every isometry fixing the isotropic vector is a transvection
followed in the product by the lift of its action on the quotient. -/
theorem exists_eichlerTransvection_mul_isotropicQuotientLift (g : vectorStabilizer δ) :
    ∃ w : L.evenOrthogonal δ,
      g.val = eichlerTransvection (show L.integralNorm δ = 0 by rwa [integralNorm_apply]) w *
        isotropicQuotientLift h0 he (isotropicQuotientAction δ g) := by
  let u := isotropicQuotientSection h0 he (isotropicQuotientAction δ g)
  have hk : g * u⁻¹ ∈ (isotropicQuotientAction δ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show isotropicQuotientAction δ u = _ from
      isotropicQuotientAction_section h0 he _, mul_inv_cancel]
  obtain ⟨w, hw⟩ := (mem_ker_isotropicQuotientAction_iff h0 he _).mp hk
  rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_eq_iff_eq_mul] at hw
  exact ⟨w, hw⟩

end TauCeti.IntegralLattice
