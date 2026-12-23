/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Skeleton.Units
public import TauCeti.RingTheory.PicardGroup.Skeleton
import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.Coalgebra.Comodule.Weight.Vector

/-!
# The equivariant Picard group of a comodule algebra

Let `H` be a commutative bialgebra over `R`, and let `A` be a commutative `H`-comodule algebra. The
*equivariant Picard group* `TauCeti.EquivariantPic R H A` is the group of isomorphism classes of
invertible objects in the symmetric monoidal category of relative Hopf modules. For the affine
monoid scheme `G = Spec H` that acts on `X = Spec A`, these are the invertible `G`-equivariant
quasi-coherent modules on `X`.

If `H` is a Hopf algebra, a character `χ` of `G` is a group-like element of `H`. It gives the module
`A` with the coaction `a ↦ ∑ a₀ ⊗ a₁ χ`. The class of this module is trivial in `Pic A`, but in the
equivariant Picard group it is trivial if and only if a unit `a` of `A` satisfies
`coact a = a ⊗ χ`. If `A = R` is a field, these classes are the complete equivariant Picard group.

## Main definitions

* `TauCeti.EquivariantPic R H A`: the equivariant Picard group.
* `TauCeti.EquivariantPic.toPic`: the homomorphism to `Pic A` that forgets the coaction.
* `TauCeti.EquivariantPic.ofGroupLike`: the homomorphism from the characters.
* `TauCeti.EquivariantPic.groupLikeEquiv`: over a field, `EquivariantPic k H k` is the group of
  characters.
* `TauCeti.EquivariantPic.monoidAlgebraEquiv`: for the diagonalizable group with character group
  `G`, this group is `G`.

## Main results

* `TauCeti.EquivariantPic.ofGroupLike_eq_one_iff`: the characters with trivial class.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer, 1994,
  Chapter 1, §3.
* M. Takeuchi, *Relative Hopf modules: equivalences and freeness criteria*, J. Algebra **60**
  (1979), 452–471.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w u v

namespace TauCeti

open Comodule (coact)

namespace RelativeHopfModuleCat

variable {R : Type u} {H : Type v} {A : Type w} [CommSemiring R] [CommSemiring H]
  [CommRing A] [Algebra R A]

section Invertible

variable [Bialgebra R H] [ComoduleAlgebra R H A]

/-- An object with a tensor inverse is an invertible `A`-module. -/
theorem invertible_of_iso {X Y : RelativeHopfModuleCat.{w} R H A}
    (e : X ⊗ Y ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A)) : Module.Invertible A X :=
  .left (N := Y) (by exact isoToLinearEquiv e)

private theorem invertible_out (L : (Skeleton (RelativeHopfModuleCat.{w} R H A))ˣ) :
    Module.Invertible A L.val.out :=
  invertible_of_iso (Y := L.inv.out) (Quotient.eq.mp L.val_inv).some

/-- The isomorphism classes of invertible objects form a small set, because the `A`-modules under
them do. -/
instance : Small.{max v w} (Skeleton (RelativeHopfModuleCat.{w} R H A))ˣ := by
  let _ (P : CommRing.Pic A) : Module R P := Module.compHom P (algebraMap R A)
  have _ (P : CommRing.Pic A) : IsScalarTower R A P := .of_algebraMap_smul fun _ _ ↦ rfl
  let T := Σ P : CommRing.Pic A, {_c : Comodule R H P // IsRelativeHopfModule R H A P}
  let g : T → Skeleton (RelativeHopfModuleCat.{w} R H A) := fun ⟨P, c, h⟩ ↦
    let _ := c
    have := h
    toSkeleton (of R H A P)
  have hg (L : (Skeleton (RelativeHopfModuleCat.{w} R H A))ˣ) : L.val ∈ Set.range g := by
    have := invertible_out L
    let e := (CommRing.Pic.mk.linearEquiv A L.val.out).symm
    exact ⟨⟨_, (ofLinearEquiv L.val.out e).comodule,
        (ofLinearEquiv L.val.out e).isRelativeHopfModule⟩,
      Quotient.mk_eq_iff_out.mpr ⟨(isoOfLinearEquiv L.val.out e).symm⟩⟩
  exact small_of_injective (f := fun L ↦ (⟨L.val, hg L⟩ : Set.range g)) fun _ _ h ↦
    Units.ext (congrArg Subtype.val h)

end Invertible

/-! ### The twist of `A` by a character -/

section Bialgebra

variable [Bialgebra R H] [ComoduleAlgebra R H A]

/-- The coaction `a ↦ ∑ a₀ ⊗ a₁ χ` on `A`. -/
private noncomputable def twistCoact (χ : GroupLike R H) : A →ₗ[R] A ⊗[R] H :=
  LinearMap.mulRight R ((1 : A) ⊗ₜ[R] χ.val) ∘ₗ coact

attribute [local instance] Comodule.tensor in
private theorem rid_tensorCoact (χ : GroupLike R H) (z : A ⊗[R] R) :
    letI := Comodule.groupLike (M := R) χ
    twistCoact χ (TensorProduct.AlgebraTensorModule.rid R A A z) =
      ((TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap.restrictScalars R).rTensor H
        (coact z) := by
  let := Comodule.groupLike (M := R) χ
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    have h (x : A ⊗[R] H) : r • x * ((1 : A) ⊗ₜ[R] χ.val) =
        ((TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap.restrictScalars R).rTensor H
          (Comodule.tensorCombine (x ⊗ₜ[R] (r ⊗ₜ[R] χ.val))) := by
      induction x with
      | add x y hx hy => simp only [smul_add, add_mul, TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a h => simp [TensorProduct.smul_tmul']
    simpa [twistCoact] using h (coact a)

attribute [local instance] Comodule.tensor in
/-- The comodule `A` with the coaction `twistCoact χ`, as a quotient of `A ⊗[R] R`. -/
@[instance_reducible]
private noncomputable def twistComodule (χ : GroupLike R H) : Comodule R H A :=
  letI := Comodule.groupLike (M := R) χ
  .ofSurjective ((TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap.restrictScalars R)
    (TensorProduct.AlgebraTensorModule.rid R A A).surjective (twistCoact χ)
    (LinearMap.ext fun z ↦ (rid_tensorCoact χ z).symm)

attribute [local instance] Comodule.tensor in
private theorem coact_twistComodule (χ : GroupLike R H) :
    letI := twistComodule (A := A) χ
    coact (R := R) (C := H) (M := A) = twistCoact (A := A) χ := by
  let := Comodule.groupLike (M := R) χ
  unfold twistComodule
  exact Comodule.ofSurjective_coact ..

attribute [local instance] Comodule.tensor in
private theorem isRelativeHopfModule_twistComodule (χ : GroupLike R H) :
    letI := twistComodule (A := A) χ
    IsRelativeHopfModule R H A A := by
  let := Comodule.groupLike (M := R) χ
  have := IsRelativeHopfModule.tensor R H A A R
  -- Fix the coaction of `A ⊗[R] R`, which uses the coaction of `A`, before the twisted one.
  let _ : Comodule R H (A ⊗[R] R) := inferInstance
  let := twistComodule (A := A) χ
  exact .of_surjective (N := A ⊗[R] R) (P := A)
    (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap
    (TensorProduct.AlgebraTensorModule.rid R A A).surjective (rid_tensorCoact χ)

/-- The relative Hopf module `A` with the coaction `a ↦ ∑ a₀ ⊗ a₁ χ`, for a group-like element `χ`
of `H`. For the action of `G = Spec H` on `X = Spec A`, this is the trivial line bundle on which `G`
acts through the character `χ`. -/
noncomputable def twist (χ : GroupLike R H) : RelativeHopfModuleCat.{w} R H A where
  carrier := A
  comodule := twistComodule χ
  isRelativeHopfModule := isRelativeHopfModule_twistComodule χ

/-- The underlying module of the twist is `A`. -/
noncomputable def twistEquiv (χ : GroupLike R H) : A ≃ₗ[A] twist (A := A) χ :=
  .refl A A

/-- The coaction on the twist is `a ↦ ∑ a₀ ⊗ a₁ χ`. -/
@[simp]
theorem coact_twistEquiv (χ : GroupLike R H) (a : A) :
    coact (R := R) (C := H) (twistEquiv χ a) =
      ((twistEquiv χ).toLinearMap.restrictScalars R).rTensor H
        (coact a * ((1 : A) ⊗ₜ[R] χ.val)) := by
  refine (LinearMap.congr_fun (coact_twistComodule χ) a).trans ?_
  -- `twistEquiv χ` is the identity of `A`.
  simp only [twistEquiv, twistCoact, LinearMap.comp_apply,
    LinearMap.mulRight_apply]
  exact (LinearMap.rTensor_id_apply H A _).symm

/-- The twist by the trivial character is the unit. -/
noncomputable def twistOne : 𝟙_ (RelativeHopfModuleCat.{w} R H A) ≅ twist 1 :=
  isoMk (twistEquiv 1) fun a ↦ by
    refine (coact_twistEquiv 1 a).trans ?_
    rw [GroupLike.val_one, ← Algebra.TensorProduct.one_def, mul_one]

@[simp]
theorem twistOne_hom_hom (a : A) :
    (twistOne (R := R) (H := H) (A := A)).hom.hom a = twistEquiv 1 a :=
  (LinearMap.congr_fun (isoMk_hom_hom ..) _).trans
    (congrFun (LinearEquiv.coe_toLinearMap (twistEquiv 1)) a)

@[simp]
theorem twistOne_inv_hom (a : A) :
    (twistOne (R := R) (H := H) (A := A)).inv.hom (twistEquiv 1 a) = a :=
  (LinearMap.congr_fun (isoMk_inv_hom ..) _).trans ((twistEquiv 1).symm_apply_apply a)

/-- The multiplication `a ⊗ b ↦ a b` as an equivalence from the tensor product of two twists. -/
private noncomputable def twistMulEquiv (χ ψ : GroupLike R H) :
    twist (A := A) χ ⊗[A] twist (A := A) ψ ≃ₗ[A] twist (A := A) (χ * ψ) :=
  (TensorProduct.congr (twistEquiv χ).symm (twistEquiv ψ).symm).trans
    ((TensorProduct.lid A A).trans (twistEquiv (χ * ψ)))

private theorem twistMulEquiv_tmul (χ ψ : GroupLike R H) (a b : A) :
    twistMulEquiv χ ψ (twistEquiv χ a ⊗ₜ twistEquiv ψ b) = twistEquiv (χ * ψ) (a * b) := by
  simp [twistMulEquiv]

private theorem rTensor_twistMulEquiv (χ ψ : GroupLike R H) (x y : A ⊗[R] H) :
    ((twistMulEquiv (A := A) χ ψ).toLinearMap.restrictScalars R).rTensor H
        ((TensorProduct.mapOfCompatibleSMul A R R (twist (A := A) χ) (twist (A := A) ψ)).rTensor H
          (Comodule.tensorCombine (((twistEquiv χ).toLinearMap.restrictScalars R).rTensor H x ⊗ₜ[R]
            ((twistEquiv ψ).toLinearMap.restrictScalars R).rTensor H y))) =
      ((twistEquiv (χ * ψ)).toLinearMap.restrictScalars R).rTensor H (x * y) := by
  induction x with
  | add x x' hx hx' => simp only [map_add, add_mul, TensorProduct.add_tmul, hx, hx']
  | tmul a h =>
    induction y with
    | add y y' hy hy' => simp only [map_add, mul_add, TensorProduct.tmul_add, hy, hy']
    | tmul b h' => simp [twistMulEquiv_tmul]

private theorem coact_twistMulEquiv (χ ψ : GroupLike R H)
    (z : twist (A := A) χ ⊗[A] twist (A := A) ψ) :
    coact (R := R) (C := H) (twistMulEquiv χ ψ z) =
      ((twistMulEquiv χ ψ).toLinearMap.restrictScalars R).rTensor H
        (IsRelativeHopfModule.baseTensorCoact R H A _ _ z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m n =>
    obtain ⟨a, rfl⟩ := (twistEquiv χ).surjective m
    obtain ⟨b, rfl⟩ := (twistEquiv ψ).surjective n
    rw [IsRelativeHopfModule.baseTensorCoact_tmul, coact_twistEquiv, coact_twistEquiv,
      rTensor_twistMulEquiv, twistMulEquiv_tmul, coact_twistEquiv, mul_mul_mul_comm,
      ComoduleAlgebra.coact_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, GroupLike.val_mul]

/-- The tensor product of the twists by two characters is the twist by their product. -/
noncomputable def twistMul (χ ψ : GroupLike R H) :
    twist (A := A) χ ⊗ twist ψ ≅ twist (χ * ψ) :=
  isoMk (twistMulEquiv χ ψ) (by exact coact_twistMulEquiv χ ψ)

@[simp]
theorem twistMul_hom_hom_tmul (χ ψ : GroupLike R H) (a b : A) :
    (twistMul χ ψ).hom.hom (twistEquiv χ a ⊗ₜ[A] twistEquiv ψ b) = twistEquiv (χ * ψ) (a * b) :=
  (LinearMap.congr_fun (isoMk_hom_hom ..) _).trans (twistMulEquiv_tmul χ ψ a b)

@[simp]
theorem twistMul_inv_hom (χ ψ : GroupLike R H) (a : A) :
    (twistMul χ ψ).inv.hom (twistEquiv (χ * ψ) a) = twistEquiv χ a ⊗ₜ[A] twistEquiv ψ 1 := by
  refine (LinearMap.congr_fun (isoMk_inv_hom ..) _).trans ((LinearEquiv.symm_apply_eq _).mpr ?_)
  exact ((twistMulEquiv_tmul χ ψ a 1).trans (by rw [mul_one])).symm

end Bialgebra

section HopfAlgebra

variable [HopfAlgebra R H] [ComoduleAlgebra R H A]

/-- The twist by `χ⁻¹` is a tensor inverse of the twist by `χ`. -/
noncomputable def twistInv (χ : GroupLike R H) :
    twist (A := A) χ ⊗ twist χ⁻¹ ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A) :=
  twistMul χ χ⁻¹ ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ twistOne.symm

@[simp]
theorem twistInv_hom_hom_tmul (χ : GroupLike R H) (a b : A) :
    (twistInv χ).hom.hom (twistEquiv χ a ⊗ₜ[A] twistEquiv χ⁻¹ b) = a * b := by
  have h (φ : GroupLike R H) (hφ : φ = 1) :
      (eqToIso (congrArg (twist (A := A)) hφ) ≪≫ twistOne.symm).hom.hom (twistEquiv φ (a * b)) =
        a * b := by
    subst hφ
    simp
  refine Eq.trans ?_ (h _ (mul_inv_cancel χ))
  rw [twistInv, Iso.trans_hom, comp_hom, LinearMap.comp_apply, twistMul_hom_hom_tmul]

@[simp]
theorem twistInv_inv_hom (χ : GroupLike R H) (a : A) :
    (twistInv χ).inv.hom a = twistEquiv χ a ⊗ₜ[A] twistEquiv χ⁻¹ 1 := by
  have h (φ : GroupLike R H) (hφ : φ = 1) :
      (eqToIso (congrArg (twist (A := A)) hφ) ≪≫ twistOne.symm).inv.hom a = twistEquiv φ a := by
    subst hφ
    simp
  rw [twistInv, Iso.trans_inv, comp_hom, LinearMap.comp_apply]
  exact (congrArg _ (h _ (mul_inv_cancel χ))).trans (twistMul_inv_hom χ χ⁻¹ a)

end HopfAlgebra

end RelativeHopfModuleCat

open RelativeHopfModuleCat

variable {R : Type u} {H : Type v} {A : Type w} [CommSemiring R] [CommSemiring H]
  [CommRing A] [Algebra R A]

section Defs

variable [Bialgebra R H] [ComoduleAlgebra R H A]

variable (R H A) in
/-- The **equivariant Picard group** of a commutative comodule algebra `A` over a commutative
bialgebra `H`: the invertible objects of the monoidal category of relative Hopf modules, up to
isomorphism. For the action of `G = Spec H` on `X = Spec A`, these are the invertible
`G`-equivariant quasi-coherent modules on `X`. -/
-- Exposed, as `CommRing.Pic` is, because the instance of a group must unfold it.
@[expose]
def EquivariantPic : Type (max v w) :=
  Shrink.{max v w} (Skeleton (RelativeHopfModuleCat.{w} R H A))ˣ

namespace EquivariantPic

noncomputable instance : CommGroup (EquivariantPic R H A) :=
  fast_instance%
    (equivShrink (Skeleton (RelativeHopfModuleCat.{w} R H A))ˣ).symm.commGroup

/-- The equivariant Picard group as the units of the monoid of isomorphism classes. -/
noncomputable def toUnits :
    EquivariantPic R H A ≃* (Skeleton (RelativeHopfModuleCat.{w} R H A))ˣ :=
  (equivShrink (Skeleton (RelativeHopfModuleCat.{w} R H A))ˣ).symm.mulEquiv

variable {X Y X' Y' Z W : RelativeHopfModuleCat.{w} R H A}

/-- The class of a relative Hopf module `X` with a tensor inverse `Y`. -/
noncomputable def mkOfTensorIsoUnit (e : X ⊗ Y ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A)) :
    EquivariantPic R H A :=
  toUnits.symm (Skeleton.unitsMkOfTensorIsoUnit e)

@[simp]
theorem toUnits_mkOfTensorIsoUnit (e : X ⊗ Y ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A)) :
    toUnits (mkOfTensorIsoUnit e) = Skeleton.unitsMkOfTensorIsoUnit e :=
  toUnits.apply_symm_apply _

theorem val_toUnits_mkOfTensorIsoUnit (e : X ⊗ Y ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A)) :
    (toUnits (mkOfTensorIsoUnit e)).val = toSkeleton X := by
  rw [toUnits_mkOfTensorIsoUnit, Skeleton.val_unitsMkOfTensorIsoUnit]

theorem val_inv_toUnits_mkOfTensorIsoUnit (e : X ⊗ Y ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A)) :
    (toUnits (mkOfTensorIsoUnit e))⁻¹.val = toSkeleton Y := by
  rw [toUnits_mkOfTensorIsoUnit, Skeleton.val_inv_unitsMkOfTensorIsoUnit]

/-- The inverse of the class of `X` with tensor inverse `Y` is the class of `Y`. -/
@[simp]
theorem inv_mkOfTensorIsoUnit (e : X ⊗ Y ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A)) :
    (mkOfTensorIsoUnit e)⁻¹ = mkOfTensorIsoUnit ((β_ Y X) ≪≫ e) :=
  toUnits.injective <| by
    rw [map_inv, toUnits_mkOfTensorIsoUnit, toUnits_mkOfTensorIsoUnit,
      Skeleton.inv_unitsMkOfTensorIsoUnit]

/-- Each element of the equivariant Picard group is the class of a relative Hopf module. -/
theorem exists_mkOfTensorIsoUnit_eq (L : EquivariantPic R H A) :
    ∃ (X Y : RelativeHopfModuleCat.{w} R H A) (e : X ⊗ Y ≅ 𝟙_ _), mkOfTensorIsoUnit e = L := by
  obtain ⟨X, Y, e, h⟩ := Skeleton.exists_unitsMkOfTensorIsoUnit_eq (toUnits L)
  exact ⟨X, Y, e, toUnits.injective <| (toUnits_mkOfTensorIsoUnit e).trans h⟩

/-- Two classes are equal if and only if the relative Hopf modules are isomorphic. -/
theorem mkOfTensorIsoUnit_eq_mkOfTensorIsoUnit_iff (e : X ⊗ Y ≅ 𝟙_ _) (e' : X' ⊗ Y' ≅ 𝟙_ _) :
    mkOfTensorIsoUnit e = mkOfTensorIsoUnit e' ↔ Nonempty (X ≅ X') := by
  rw [← toUnits.apply_eq_iff_eq, toUnits_mkOfTensorIsoUnit, toUnits_mkOfTensorIsoUnit,
    Skeleton.unitsMkOfTensorIsoUnit_eq_unitsMkOfTensorIsoUnit_iff]

/-- A class is trivial if and only if the relative Hopf module is isomorphic to `A`. -/
theorem mkOfTensorIsoUnit_eq_one_iff (e : X ⊗ Y ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A)) :
    mkOfTensorIsoUnit e = 1 ↔ Nonempty (X ≅ 𝟙_ _) := by
  rw [← toUnits.apply_eq_iff_eq, map_one, toUnits_mkOfTensorIsoUnit,
    Skeleton.unitsMkOfTensorIsoUnit_eq_one_iff]

/-- The product of two classes is the class of the tensor product. -/
theorem mkOfTensorIsoUnit_mul_eq_iff (e : X ⊗ Y ≅ 𝟙_ _) (e' : X' ⊗ Y' ≅ 𝟙_ _)
    (f : Z ⊗ W ≅ 𝟙_ (RelativeHopfModuleCat.{w} R H A)) :
    mkOfTensorIsoUnit e * mkOfTensorIsoUnit e' = mkOfTensorIsoUnit f ↔
      Nonempty (X ⊗ X' ≅ Z) := by
  rw [← toUnits.apply_eq_iff_eq, map_mul, toUnits_mkOfTensorIsoUnit, toUnits_mkOfTensorIsoUnit,
    toUnits_mkOfTensorIsoUnit, Skeleton.unitsMkOfTensorIsoUnit_mul_eq_iff]

/-- The homomorphism to the Picard group of `A` that forgets the coaction. It is induced by the
monoidal functor `TauCeti.RelativeHopfModuleCat.toModuleCat`. -/
noncomputable def toPic : EquivariantPic R H A →* CommRing.Pic A :=
  (CommRing.Pic.unitsSkeletonMulEquiv A).toMonoidHom.comp
    ((Units.map (Skeleton.monoidHom (toModuleCat R H A))).comp toUnits.toMonoidHom)

/-- The class of `X` goes to the class of the `A`-module `X`. -/
@[simp]
theorem toPic_mkOfTensorIsoUnit (e : X ⊗ Y ≅ 𝟙_ _) :
    toPic (mkOfTensorIsoUnit e) =
      letI := invertible_of_iso e
      CommRing.Pic.mk A X := by
  let := invertible_of_iso e
  have h : (Units.map (Skeleton.monoidHom (toModuleCat R H A))
      (toUnits (mkOfTensorIsoUnit e))).val = toSkeleton ((toModuleCat R H A).obj X) := by
    rw [Units.coe_map, val_toUnits_mkOfTensorIsoUnit]
    exact (toModuleCat R H A).mapSkeleton_obj_toSkeleton X
  refine (CommRing.Pic.unitsSkeletonMulEquiv_apply A _).trans
    ((CommRing.Pic.mk_eq_mk_iff (R := A) (N := X)).mpr ⟨?_⟩)
  exact (Quotient.eq_mk_iff_out.mp h).some.toLinearEquiv

end EquivariantPic

end Defs

namespace EquivariantPic

section Characters

variable [HopfAlgebra R H] [ComoduleAlgebra R H A]

/-- The class of `A` with the coaction `a ↦ ∑ a₀ ⊗ a₁ χ`, as a homomorphism from the group-like
elements `χ` of `H`. These are the characters of the affine group scheme `Spec H`. -/
noncomputable def ofGroupLike : GroupLike R H →* EquivariantPic R H A where
  toFun χ := mkOfTensorIsoUnit (twistInv χ)
  map_one' := (mkOfTensorIsoUnit_eq_one_iff _).mpr ⟨twistOne.symm⟩
  map_mul' χ ψ := ((mkOfTensorIsoUnit_mul_eq_iff _ _ _).mpr ⟨twistMul χ ψ⟩).symm

/-- The class of a character is the class of the twist of `A` by it. -/
theorem ofGroupLike_apply (χ : GroupLike R H) :
    ofGroupLike (A := A) χ = mkOfTensorIsoUnit (twistInv χ) :=
  (rfl)

/-- The class of a character `χ` is the class of `X` if and only if the twist of `A` by `χ` is
isomorphic to `X`. -/
theorem ofGroupLike_eq_mkOfTensorIsoUnit_iff (χ : GroupLike R H)
    {X Y : RelativeHopfModuleCat.{w} R H A} (e : X ⊗ Y ≅ 𝟙_ _) :
    ofGroupLike χ = mkOfTensorIsoUnit e ↔ Nonempty (twist χ ≅ X) :=
  mkOfTensorIsoUnit_eq_mkOfTensorIsoUnit_iff (twistInv χ) e

/-- The class of a character goes to the trivial class of the Picard group of `A`. -/
@[simp]
theorem toPic_ofGroupLike (χ : GroupLike R H) : toPic (ofGroupLike (A := A) χ) = 1 := by
  have := invertible_of_iso (twistInv (A := A) χ)
  exact (toPic_mkOfTensorIsoUnit (twistInv χ)).trans
    (CommRing.Pic.mk_eq_one_iff.mpr ⟨(twistEquiv χ).symm⟩)

/-- The class of a character `χ` is trivial if and only if `χ` is the weight of a unit of `A`. -/
theorem ofGroupLike_eq_one_iff (χ : GroupLike R H) :
    ofGroupLike (A := A) χ = 1 ↔
      ∃ a : Aˣ, coact (R := R) (C := H) (a : A) = (a : A) ⊗ₜ[R] χ.val := by
  refine (mkOfTensorIsoUnit_eq_one_iff (twistInv χ)).trans ⟨fun ⟨f⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · let g : A ≃ₗ[A] A := (twistEquiv χ).trans (isoToLinearEquiv f)
    have hg : g.symm 1 * g 1 = 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, g.apply_symm_apply]
    refine ⟨.mkOfMulEqOne (g 1) (g.symm 1) ((mul_comm _ _).trans hg), ?_⟩
    have hf : g 1 = f.hom.hom (twistEquiv χ 1) := isoToLinearEquiv_apply f _
    rw [Units.val_mkOfMulEqOne]
    rw [hf]
    refine (f.hom.map_coact (twistEquiv χ 1)).trans ?_
    rw [coact_twistEquiv, ComoduleAlgebra.coact_one, one_mul, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul]
    -- The module under the unit object is `A`, so both sides are `f (twistEquiv χ 1) ⊗ χ`.
    rfl
  · let e : twist (A := A) χ ≃ₗ[A] A := (twistEquiv χ).symm.trans (LinearEquiv.smulOfUnit a)
    have he (b : A) : e (twistEquiv χ b) = a * b := by
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      exact Units.smul_def a b
    have h (x : A ⊗[R] H) : ((a : A) ⊗ₜ[R] χ.val) * x = (e.toLinearMap.restrictScalars R).rTensor H
        (((twistEquiv χ).toLinearMap.restrictScalars R).rTensor H (x * ((1 : A) ⊗ₜ[R] χ.val))) := by
      induction x with
      | add x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy]
      | tmul b h => simp [he, mul_comm χ.val]
    refine ⟨isoMk (Y := of R H A A) e fun m ↦ ?_⟩
    obtain ⟨b, rfl⟩ := (twistEquiv χ).surjective m
    rw [he, ComoduleAlgebra.coact_mul, ha, coact_twistEquiv, h]

end Characters

section Field

-- For `A = k`, a relative Hopf module `X` has two instances of `Module k X`. This lemma keeps `k`
-- and `A` apart, so that only one of them occurs.
private theorem ofGroupLike_surjective_of_surjective {k : Type u} [Field k] {H : Type v}
    [CommSemiring H] [HopfAlgebra k H] {A : Type w} [CommRing A] [Nontrivial A] [Algebra k A]
    [ComoduleAlgebra k H A] [Subsingleton (CommRing.Pic A)]
    (hA : Function.Surjective (algebraMap k A)) :
    Function.Surjective (ofGroupLike : GroupLike k H →* EquivariantPic k H A) := fun L ↦ by
  obtain ⟨X, Y, e, rfl⟩ := exists_mkOfTensorIsoUnit_eq L
  have := invertible_of_iso e
  obtain ⟨φ⟩ := CommRing.Pic.mk_eq_one_iff.mp (Subsingleton.elim (CommRing.Pic.mk A X) 1)
  have hφ (a : A) : φ.symm a = a • φ.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  obtain ⟨c, hc⟩ : ∃ c : H, coact (R := k) (C := H) (φ.symm 1) = φ.symm 1 ⊗ₜ[k] c := by
    induction coact (R := k) (C := H) (φ.symm 1) with
    | add x y hx hy =>
      obtain ⟨⟨c, hc⟩, d, hd⟩ := And.intro hx hy
      exact ⟨c + d, by rw [TensorProduct.tmul_add, hc, hd]⟩
    | tmul x h =>
      obtain ⟨r, hr⟩ := hA (φ x)
      refine ⟨r • h, ?_⟩
      rw [← TensorProduct.smul_tmul, ← algebraMap_smul A r, hr, ← hφ, φ.symm_apply_apply]
  have hχ : IsGroupLikeElem k c := Comodule.isGroupLikeElem_of_coact_eq_tmul (by simp) hc
  refine ⟨⟨c, hχ⟩, (ofGroupLike_eq_mkOfTensorIsoUnit_iff _ e).mpr
    ⟨isoMk ((twistEquiv _).symm.trans φ.symm) fun m ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := (twistEquiv _).surjective m
  obtain ⟨r, rfl⟩ := hA a
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hφ, algebraMap_smul, map_smul, hc,
    coact_twistEquiv, ComoduleAlgebra.coact_algebraMap]
  simp [hφ (algebraMap k A r), TensorProduct.smul_tmul']

variable {k : Type w} [Field k] {H : Type v} [CommSemiring H] [HopfAlgebra k H]
  [ComoduleAlgebra k H k]

/-- Each invertible comodule over a field `k` is the twist of `k` by a unique character. -/
theorem ofGroupLike_bijective :
    Function.Bijective (ofGroupLike : GroupLike k H →* EquivariantPic k H k) := by
  have hk (r : k) : coact (R := k) (C := H) r = r ⊗ₜ[k] 1 :=
    ComoduleAlgebra.coact_algebraMap k H k r
  refine ⟨(injective_iff_map_eq_one _).mpr fun χ h ↦ ?_, fun L ↦ ?_⟩
  · obtain ⟨a, ha⟩ := (ofGroupLike_eq_one_iff χ).mp h
    exact GroupLike.val_injective (Comodule.eq_of_coact_eq_tmul a.ne_zero ha (hk a))
  · exact ofGroupLike_surjective_of_surjective (fun r ↦ ⟨r, rfl⟩) L

/-- The equivariant Picard group of a point is the group of characters. -/
noncomputable def groupLikeEquiv : GroupLike k H ≃* EquivariantPic k H k :=
  .ofBijective ofGroupLike ofGroupLike_bijective

@[simp]
theorem groupLikeEquiv_apply (χ : GroupLike k H) : groupLikeEquiv χ = ofGroupLike χ :=
  (rfl)

/-- For the diagonalizable group with character group `G`, the equivariant Picard group of a point
is `G`. For `G = Multiplicative ℤ` this is the multiplicative group `𝔾_m`. -/
noncomputable def monoidAlgebraEquiv (G : Type v) [CommGroup G]
    [ComoduleAlgebra k (MonoidAlgebra k G) k] : G ≃* EquivariantPic k (MonoidAlgebra k G) k :=
  (MonoidAlgebra.groupLikeEquiv k (H := G)).symm.trans
    (groupLikeEquiv (H := MonoidAlgebra k G))

@[simp]
theorem monoidAlgebraEquiv_apply (G : Type v) [CommGroup G]
    [ComoduleAlgebra k (MonoidAlgebra k G) k] (g : G) :
    monoidAlgebraEquiv (k := k) G g =
      ofGroupLike (H := MonoidAlgebra k G) (MonoidAlgebra.groupLikeOf k G g) :=
  congrArg (ofGroupLike (H := MonoidAlgebra k G)) ((MulEquiv.symm_apply_eq _).mpr
    ((MonoidAlgebra.groupLikeEquiv_apply_eq_iff k _ _).mpr
      (MonoidAlgebra.val_groupLikeOf k g)).symm)

end Field

end EquivariantPic

end TauCeti
