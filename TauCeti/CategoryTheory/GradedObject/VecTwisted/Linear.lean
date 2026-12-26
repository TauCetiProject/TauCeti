/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.CategoryTheory.GradedObject.VecTwisted
import TauCeti.CategoryTheory.GradedObject.VecTwisted.Homogeneous

/-!
# The tensor product of `Vec^ω_G` is bilinear, and `Vec^ω_G` has finite biproducts

For a commutative ring `R` and a normalized `3`-cocycle on a monoid `G`, the tensor product of
morphisms of `VecTwisted R G c` is `R`-linear in each variable, because it acts factorwise on tensor
products of homogeneous elements. The finite biproduct of a family of objects is the product module
in each degree (`TauCeti.VecTwisted.pi`).

## Main definitions

* `TauCeti.VecTwisted.pi`: the object whose component in each degree is the product of the
  components of a finite family.
* `TauCeti.VecTwisted.piBicone` and `TauCeti.VecTwisted.piBiconeIsBilimit`: it is a biproduct of the
  family.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.VecTwisted

variable {R G : Type u} [CommRing R] [Monoid G] {c : GradedObject.TwistingCocycle (Additive G) R}

section Monoidal

variable [DecidableEq G]

/-- The tensor product of `Vec^ω_G` is additive in each variable. -/
instance : MonoidalPreadditive (VecTwisted R G c) where
  whiskerLeft_zero := tensor_hom_ext fun _ _ _ _ _ _ ↦ by
    rw [whiskerLeft_hom_tmul]
    simp
  zero_whiskerRight := tensor_hom_ext fun _ _ _ _ _ _ ↦ by
    rw [whiskerRight_hom_tmul]
    simp
  whiskerLeft_add _ _ := tensor_hom_ext fun _ _ _ _ _ _ ↦ by
    simp only [ObjectProperty.add_hom, TwistedGradedObject.add_apply, ModuleCat.hom_add,
      LinearMap.add_apply, whiskerLeft_hom_tmul, map_add]
  add_whiskerRight _ _ := tensor_hom_ext fun _ _ _ _ _ _ ↦ by
    simp only [ObjectProperty.add_hom, TwistedGradedObject.add_apply, ModuleCat.hom_add,
      LinearMap.add_apply, whiskerRight_hom_tmul, map_add]

/-- The tensor product of `Vec^ω_G` is linear over the base ring in each variable. -/
instance : MonoidalLinear R (VecTwisted R G c) where
  whiskerLeft_smul _ _ _ _ _ := tensor_hom_ext fun _ _ _ _ _ _ ↦ by
    simp only [ObjectProperty.smul_hom, TwistedGradedObject.smul_apply, ModuleCat.hom_smul,
      LinearMap.smul_apply, whiskerLeft_hom_tmul, map_smul]
  smul_whiskerRight _ _ _ _ _ := tensor_hom_ext fun _ _ _ _ _ _ ↦ by
    simp only [ObjectProperty.smul_hom, TwistedGradedObject.smul_apply, ModuleCat.hom_smul,
      LinearMap.smul_apply, whiskerRight_hom_tmul, map_smul]

end Monoidal

section Biproduct

variable {J : Type} [Finite J] (X : J → VecTwisted R G c)

/-- The object of `Vec^ω_G` whose component in each degree is the product of the components of a
finite family of objects. -/
def pi : VecTwisted R G c where
  obj n := ModuleCat.of R (∀ j, (X j).obj n)
  property := by
    refine (objects_iff c _).mpr ⟨(CategoryTheory.GradedObject.hasFiniteSupport_iff_finite _).mpr <|
      (Set.finite_iUnion fun j ↦ (CategoryTheory.GradedObject.hasFiniteSupport_iff_finite _).mp
        (X j).hasFiniteSupport).subset fun n hn ↦ ?_, fun n ↦
        ⟨inferInstanceAs (Module.Finite R (∀ j, (X j).obj n)),
          inferInstanceAs (Module.Projective R (∀ j, (X j).obj n))⟩⟩
    by_contra h
    refine (CategoryTheory.GradedObject.mem_support _ n).mp hn
      (ModuleCat.isZero_iff_subsingleton.mpr ?_)
    have (j : J) : Subsingleton ((X j).obj n) := by
      refine ModuleCat.isZero_iff_subsingleton.mp (not_not.mp fun hj ↦ h ?_)
      exact Set.mem_iUnion_of_mem j ((CategoryTheory.GradedObject.mem_support _ n).mpr hj)
    exact inferInstanceAs (Subsingleton (∀ j, (X j).obj n))

@[simp]
theorem pi_obj (n : Additive G) : (pi X).obj n = ModuleCat.of R (∀ j, (X j).obj n) := (rfl)

open Classical in
/-- The product in each degree, with its projections and inclusions. -/
def piBicone : Bicone X where
  pt := pi X
  π j := ObjectProperty.homMk fun n ↦ ModuleCat.ofHom (LinearMap.proj j)
  ι j := ObjectProperty.homMk fun n ↦ ModuleCat.ofHom (LinearMap.single R (fun j ↦ (X j).obj n) j)
  ι_π i j := by
    refine ObjectProperty.hom_ext _ (CategoryTheory.GradedObject.hom_ext _ _ fun n ↦
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    -- The components of the inclusions and projections are those of the product of modules.
    obtain rfl | h := eq_or_ne i j
    · rw [dite_eq_left rfl, eqToHom_refl]
      exact Pi.single_eq_same (M := fun j ↦ (X j).obj n) i x
    · rw [dite_eq_right h]
      exact Pi.single_eq_of_ne (M := fun j ↦ (X j).obj n) h.symm x

@[simp]
theorem piBicone_pt : (piBicone X).pt = pi X := (rfl)

/-- The product in each degree is a biproduct. -/
def piBiconeIsBilimit : (piBicone X).IsBilimit :=
  letI := Fintype.ofFinite J
  isBilimitOfIsLimit _ <| Fan.IsLimit.mk _
    (fun s ↦ ObjectProperty.homMk fun n ↦
      ModuleCat.ofHom (LinearMap.pi fun j ↦ ((s.proj j).hom n).hom))
    -- Both statements hold in each degree by the universal property of the product of modules.
    (fun _ _ ↦ rfl)
    fun _ _ h ↦ ObjectProperty.hom_ext _ <| CategoryTheory.GradedObject.hom_ext _ _ fun n ↦
      ModuleCat.hom_ext <| LinearMap.ext fun x ↦ funext fun j ↦ congr((($(h j)).hom n).hom x)

/-- `Vec^ω_G` has finite biproducts, computed in each degree. -/
instance : HasFiniteBiproducts (VecTwisted R G c) where
  out _ := ⟨fun X ↦ ⟨⟨piBicone X, piBiconeIsBilimit X⟩⟩⟩

end Biproduct

end TauCeti.VecTwisted
