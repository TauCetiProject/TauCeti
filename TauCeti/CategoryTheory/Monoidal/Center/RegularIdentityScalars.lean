/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Aut.Basic
public import TauCeti.CategoryTheory.Monoidal.Center.RegularBimodule
public import TauCeti.CategoryTheory.Monoidal.Center.Simple

/-!
# Scalar automorphisms of the regular bimodule identity

The identity object in the Drinfeld centre gives a canonical bimodule endofunctor of the regular
bimodule. Its bimodule natural automorphisms are precisely the nonzero scalars. The equivalence
below reads an automorphism at the tensor unit and identifies the resulting endomorphism with a
scalar by Schur's lemma.

This is the 2-morphism calculation in the Brauer--Picard 2-group. It is distinct from the group of
monoidal natural automorphisms of the identity functor and from the group of isomorphism classes
of invertible objects of the centre.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Theorem 4.3.8(i)
  and section 7.13.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxLeftLinear Functor.LaxRightLinear

universe w v u

namespace TauCeti

variable (k : Type w) [Field k] [IsAlgClosed k]
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
  [Limits.HasKernels (Center C)]
  [(Center.forget C).PreservesMonomorphisms] [Simple (𝟙_ C)]
  [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- Bimodule natural automorphisms of the canonical regular-bimodule identity representative are
the nonzero scalars. -/
def regularIdentityAutMulEquivUnits :
    Aut ((RegularBimoduleFunctor.ofCenter C).obj (𝟙_ (Center C))) ≃* kˣ :=
  (Functor.FullyFaithful.autMulEquivOfFullyFaithful
      (Functor.FullyFaithful.ofFullyFaithful (RegularBimoduleFunctor.ofCenter C))
      (𝟙_ (Center C))).symm |>.trans
    (Aut.unitsEndEquivAut (X := 𝟙_ (Center C))).symm |>.trans
      (Units.mapEquiv (endAlgEquivOfSimple k (𝟙_ (Center C))).toMulEquiv)

/-- The automorphism corresponding to a unit `c` acts on every object by the scalar `c`. -/
@[simp]
theorem regularIdentityAutMulEquivUnits_symm_apply_hom_app (c : kˣ) (X : C) :
    ((regularIdentityAutMulEquivUnits k C).symm c).asIso.hom.hom.app X =
      (c : k) • 𝟙 (((RegularBimoduleFunctor.ofCenter C).obj
        (𝟙_ (Center C))).toFunctor.obj X) := by
  change _ = (c : k) • 𝟙 (X ⊗ (𝟙_ (Center C)).1)
  simp [regularIdentityAutMulEquivUnits, endAlgEquivOfSimple_symm_apply]

/-- The inverse of the scalar automorphism for `c` acts by the inverse scalar. -/
@[simp]
theorem regularIdentityAutMulEquivUnits_symm_apply_inv_app (c : kˣ) (X : C) :
    ((regularIdentityAutMulEquivUnits k C).symm c).asIso.inv.hom.app X =
      (↑(c⁻¹) : k) • 𝟙 (((RegularBimoduleFunctor.ofCenter C).obj
        (𝟙_ (Center C))).toFunctor.obj X) := by
  rw [← regularIdentityAutMulEquivUnits_symm_apply_hom_app (k := k) (C := C) c⁻¹ X,
    map_inv, Aut.inv_asIso, Iso.symm_hom]

/-- Every regular-identity bimodule automorphism acts by its associated scalar. -/
@[simp]
theorem regularIdentityAutMulEquivUnits_hom_app
    (a : Aut ((RegularBimoduleFunctor.ofCenter C).obj (𝟙_ (Center C)))) (X : C) :
    a.asIso.hom.hom.app X = (regularIdentityAutMulEquivUnits k C a : k) •
      𝟙 (((RegularBimoduleFunctor.ofCenter C).obj
        (𝟙_ (Center C))).toFunctor.obj X) := by
  simpa using regularIdentityAutMulEquivUnits_symm_apply_hom_app
    (k := k) (C := C) (regularIdentityAutMulEquivUnits k C a) X

/-- In particular, the component at the tensor unit is multiplication by the associated scalar. -/
@[simp]
theorem regularIdentityAutMulEquivUnits_hom_app_unit
    (a : Aut ((RegularBimoduleFunctor.ofCenter C).obj (𝟙_ (Center C)))) :
    a.asIso.hom.hom.app (𝟙_ C) = (regularIdentityAutMulEquivUnits k C a : k) •
      𝟙 (((RegularBimoduleFunctor.ofCenter C).obj
        (𝟙_ (Center C))).toFunctor.obj (𝟙_ C)) :=
  regularIdentityAutMulEquivUnits_hom_app k C a (𝟙_ C)

/-- The scalar identification respects the automorphism multiplication convention. -/
@[simp]
theorem regularIdentityAutMulEquivUnits_mul
    (a b : Aut ((RegularBimoduleFunctor.ofCenter C).obj (𝟙_ (Center C)))) :
    regularIdentityAutMulEquivUnits k C (a * b) =
      regularIdentityAutMulEquivUnits k C a * regularIdentityAutMulEquivUnits k C b :=
  map_mul _ _ _

omit [Preadditive C] [MonoidalPreadditive C] [Limits.HasKernels (Center C)]
  [(Center.forget C).PreservesMonomorphisms] [Simple (𝟙_ C)] in
/-- Mathlib's automorphism multiplication is diagrammatic: the component of `a * b` first
applies the component of `b`, then that of `a`. -/
@[simp]
theorem regularIdentityAut_mul_hom_app
    (a b : Aut ((RegularBimoduleFunctor.ofCenter C).obj (𝟙_ (Center C)))) (X : C) :
    (a * b).asIso.hom.hom.app X = b.asIso.hom.hom.app X ≫ a.asIso.hom.hom.app X := by
  rfl

/-- Two regular-identity automorphisms agree exactly when their scalars agree. -/
theorem regularIdentityAut_eq_iff_scalar_eq
    (a b : Aut ((RegularBimoduleFunctor.ofCenter C).obj (𝟙_ (Center C)))) :
    a = b ↔ regularIdentityAutMulEquivUnits k C a =
      regularIdentityAutMulEquivUnits k C b :=
  ⟨fun h ↦ congrArg (regularIdentityAutMulEquivUnits k C) h,
    fun h ↦ (regularIdentityAutMulEquivUnits k C).injective h⟩

/-- The forward scalar automorphism commutes with the left lineators. -/
theorem regularIdentityAut_hom_leftLineator (c : kˣ) (X Y : C) :
    μₗ ((RegularBimoduleFunctor.ofCenter C).obj (𝟙_ (Center C))).toFunctor X Y ≫
        ((regularIdentityAutMulEquivUnits k C).symm c).asIso.hom.hom.app (X ⊗ Y) =
      X ◁ ((regularIdentityAutMulEquivUnits k C).symm c).asIso.hom.hom.app Y ≫
        μₗ ((RegularBimoduleFunctor.ofCenter C).obj (𝟙_ (Center C))).toFunctor X Y :=
  MonoidalCategory.selfLeftAction_μₗ_comp_app _ _ _

/-- The forward scalar automorphism commutes with the right lineators. -/
theorem regularIdentityAut_hom_rightLineator (c : kˣ) (X Y : C) :
    μᵣ ((RegularBimoduleFunctor.ofCenter C).obj (𝟙_ (Center C))).toFunctor X Y ≫
        ((regularIdentityAutMulEquivUnits k C).symm c).asIso.hom.hom.app (X ⊗ Y) =
      ((regularIdentityAutMulEquivUnits k C).symm c).asIso.hom.hom.app X ▷ Y ≫
        μᵣ ((RegularBimoduleFunctor.ofCenter C).obj (𝟙_ (Center C))).toFunctor X Y :=
  RegularBimoduleFunctor.Hom.μᵣ_comp_app _ _ _

end TauCeti
