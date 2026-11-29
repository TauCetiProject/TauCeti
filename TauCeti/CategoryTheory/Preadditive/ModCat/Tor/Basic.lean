/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.LeftDerived.Additive
public import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor

import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
import TauCeti.CategoryTheory.Abelian.LeftDerived

/-!
# Tor over a preadditive category

For an essentially small preadditive category `C`, `ModCat.tor n` sends a right module `G`
and a left module `F` to the degree-`n` left derived functor of `G ⊗_C -` at `F`. Thus
any projective resolution of `F` computes Tor as the homology of its tensor with `G`.
The resolution formula is natural in `G` and in maps of resolutions of `F`.

## References

* J. L. Fisher, *The tensor product of functors, satellites, and derived functors*,
  J. Algebra 8 (1968), 277–294, §2, (2.5.1). Fisher uses covariant functors in the first slot.
* The bifunctor follows the construction of `CategoryTheory.Tor` for monoidal abelian
  categories, with the coend tensor product in place of the monoidal tensor.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- The Tor bifunctor over `C`, obtained by deriving the coend tensor product in the left module.
Its slices reduce to the corresponding left derived functors, so their morphisms can be used
directly with the projective resolution API. -/
@[expose]
def tor (n : ℕ) : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ AddCommGrpCat.{w} where
  obj G := (tensor.obj G).leftDerived n
  map f := NatTrans.leftDerived (tensor.map f) n

@[simp]
theorem tor_obj (n : ℕ) (G : ModCat.{w} Cᵒᵖ) : (tor n).obj G = (tensor.obj G).leftDerived n :=
  (rfl)

@[simp]
theorem tor_map (n : ℕ) {G G' : ModCat.{w} Cᵒᵖ} (f : G ⟶ G') :
    (tor n).map f = NatTrans.leftDerived (tensor.map f) n :=
  (rfl)

instance (n : ℕ) : (tor (C := C) n).Additive where
  map_add := by
    intro X Y f g
    rw [tor_map, Functor.map_add, NatTrans.leftDerived_add]
    rfl

instance (n : ℕ) (G : ModCat.{w} Cᵒᵖ) : ((tor n).obj G).Additive :=
  inferInstanceAs (((tensor.obj G).leftDerived n).Additive)

/-- The canonical comparison from degree-zero Tor to the coend tensor product. -/
def fromTorZero : tor (C := C) 0 ⟶ tensor where
  app G := (tensor.obj G).fromLeftDerivedZero
  naturality _ _ f := NatTrans.leftDerived_zero_comp_fromLeftDerivedZero (tensor.map f)

@[simp]
theorem fromTorZero_app (G : ModCat.{w} Cᵒᵖ) :
    fromTorZero.app G = (tensor.obj G).fromLeftDerivedZero :=
  (rfl)

instance (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) [Projective F] :
    IsIso ((fromTorZero.app G).app F) :=
  inferInstanceAs (IsIso ((tensor.obj G).fromLeftDerivedZero.app F))

/-- Positive-degree Tor vanishes when the left module is projective. -/
theorem isZero_tor_succ_of_projective (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C)
    [Projective F] (n : ℕ) : IsZero (((tor (n + 1)).obj G).obj F) := by
  rw [tor_obj]
  exact (tensor.obj G).isZero_leftDerived_obj_projective_succ n F

/-- Compute Tor by tensoring a projective resolution of the left module and taking homology. -/
def torIsoHomology (G : ModCat.{w} Cᵒᵖ) {F : ModCat.{w} C}
    (P : ProjectiveResolution F) (n : ℕ) :
    ((tor n).obj G).obj F ≅
      (HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n).obj
        (((tensor.obj G).mapHomologicalComplex _).obj P.complex) :=
  P.isoLeftDerivedObj (tensor.obj G) n

/-- A morphism of right modules acts on Tor by the induced map on the homology of the
tensor complexes of a fixed projective resolution. -/
@[reassoc]
theorem tor_map_app_comp_torIsoHomology_hom {G G' : ModCat.{w} Cᵒᵖ}
    (f : G ⟶ G') {F : ModCat.{w} C} (P : ProjectiveResolution F) (n : ℕ) :
    ((tor n).map f).app F ≫ (torIsoHomology G' P n).hom =
      (torIsoHomology G P n).hom ≫
        (HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n).map
          ((NatTrans.mapHomologicalComplex (tensor.map f) _).app P.complex) := by
  dsimp only [tor, torIsoHomology]
  simp only [P.leftDerived_app_eq (tensor.map f) n, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- A chain map lifting a morphism of left modules computes its action on Tor
by applying the tensor functor to the chain map and taking homology. -/
@[reassoc]
theorem tor_obj_map_comp_torIsoHomology_hom (G : ModCat.{w} Cᵒᵖ) {F F' : ModCat.{w} C}
    (f : F ⟶ F') (P : ProjectiveResolution F) (Q : ProjectiveResolution F')
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f) (n : ℕ) :
    ((tor n).obj G).map f ≫ (torIsoHomology G Q n).hom =
      (torIsoHomology G P n).hom ≫
        ((tensor.obj G).mapHomologicalComplex _ ⋙
          HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n).map φ :=
  P.isoLeftDerivedObj_hom_naturality f Q φ comm (tensor.obj G) n

section Representable

variable [EssentiallySmall.{v} C]

omit [EssentiallySmall.{w} C] in
/-- Positive-degree Tor vanishes when the right module is representable, since tensoring with
it is naturally isomorphic to the exact evaluation functor. -/
theorem isZero_tor_succ_yoneda_left (X : C) (F : ModCat.{v} C) (n : ℕ) :
    IsZero (((tor (n + 1)).obj ((yoneda Cᵒᵖ).obj (op X))).obj F) := by
  let : (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).IsClosedUnderFiniteLimits := {}
  let : (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).IsClosedUnderFiniteColimits := {}
  let T := tensor.obj ((yoneda Cᵒᵖ).obj (op X))
  have : PreservesFiniteLimits T := preservesFiniteLimits_of_natIso (yonedaTensorIso X).symm
  have : PreservesFiniteColimits T := preservesFiniteColimits_of_natIso (yonedaTensorIso X).symm
  rw [tor_obj]
  exact T.isZero_leftDerived_succ F n

end Representable

end TauCeti.ModCat
