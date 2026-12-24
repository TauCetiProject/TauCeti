/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect.Basic
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import Mathlib.CategoryTheory.Elements

/-!
# Change of base for perfect algebras

For a perfect algebra `A` over `B`, a map `A ⟶ D` of perfect `B`-algebras makes `D` a perfect
`A`-algebra (`TauCeti.PerfectAlgCat.over`), and restriction of scalars along `B → A` is a functor
from perfect `A`-algebras to perfect `B`-algebras (`TauCeti.PerfectAlgCat.restrictScalars`).
Together they identify the category of elements of the functor of points of `A` on perfect
`B`-algebras with the category of perfect `A`-algebras.

* `TauCeti.PerfectAlgCat.perfectAlgToPoints`: a perfect `A`-algebra as a point of `A`.
* `TauCeti.PerfectAlgCat.pointsEquivPerfectAlg`: the category of elements of the points of `A` is
  the category of perfect `A`-algebras.

## Provenance

Adapted from `New.Variety.hasUniversalPoints_restrictPerfectAlg` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory CategoryTheory.Functor

namespace TauCeti.PerfectAlgCat

variable {p : ℕ} {B : Type u} [CommRing B]

/-- For a map `f : A ⟶ D` of perfect `B`-algebras, `over f` is `D` regarded as a perfect `A`-algebra
through `f`. -/
noncomputable abbrev over {A D : PerfectAlgCat p B} (f : A ⟶ D) : PerfectAlgCat p A.obj :=
  letI : Algebra A.obj D.obj := f.hom.hom.toRingHom.toAlgebra
  ⟨CommAlgCat.of A.obj D.obj,
    CommAlgCat.isPerfectFpAlgebra_iff.2
      ((CommAlgCat.isPerfectFpAlgebra_iff (S := D.obj)).1 D.property)⟩

/-- The `A`-algebra structure of `over f` is `f`. -/
theorem algebraMap_over_apply {A D : PerfectAlgCat p B} (f : A ⟶ D) (a : A.obj) :
    algebraMap A.obj (over f).obj a = f.hom.hom a :=
  rfl

/-- Restriction of scalars along `B → A`, as a functor from perfect `A`-algebras to perfect
`B`-algebras. -/
noncomputable abbrev restrictScalars (A : PerfectAlgCat p B) :
    PerfectAlgCat p A.obj ⥤ PerfectAlgCat p B :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CommAlgCat.restrictScalars (algebraMap B A.obj))
    fun D ↦ CommAlgCat.isPerfectFpAlgebra_iff.2
      ((CommAlgCat.isPerfectFpAlgebra_iff (S := D.obj)).1 D.property)

variable (A : PerfectAlgCat p B)

local notation "Y" => coyoneda.obj (Opposite.op A)

-- The body is exposed so that the point given by `D` is seen to live in the restriction of scalars
-- of `D`, which the characterising lemmas below state.
/-- A perfect `A`-algebra `D` gives the point `algebraMap A D` of `A` in the restriction of
scalars of `D`. -/
@[expose] noncomputable def perfectAlgToPoints :
    PerfectAlgCat p A.obj ⥤ (Y).Elements where
  obj D := (Y).elementsMk ((restrictScalars A).obj D)
    ⟨ConcreteCategory.ofHom (C := CommAlgCat.{u} B)
      { toRingHom := algebraMap A.obj D.obj
        commutes' := fun _ ↦ rfl }⟩
  map f := Functor.Elements.homMk ((restrictScalars A).map f) <|
    ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun a ↦
      -- `restrictScalars` does not change the underlying ring maps
      f.hom.hom.commutes a
  map_id _ := Functor.Elements.hom_ext ((restrictScalars A).map_id _)
  map_comp f g := Functor.Elements.hom_ext ((restrictScalars A).map_comp f g)

/-- The point of `A` given by a perfect `A`-algebra `E` is its algebra map. -/
@[simp]
theorem perfectAlgToPoints_obj_val_hom_apply (E : PerfectAlgCat p A.obj) (a : A.obj) :
    ((perfectAlgToPoints A).obj E).val.hom.hom a = algebraMap A.obj E.obj a :=
  rfl

/-- The projection from the category of points restricts the scalars of a perfect algebra. -/
noncomputable def perfectAlgToPointsCompForgetIso :
    perfectAlgToPoints A ⋙ Elements.π (Y) ≅ restrictScalars A :=
  Iso.refl _

/-- The components of `perfectAlgToPointsCompForgetIso` are identities. -/
@[simp]
theorem perfectAlgToPointsCompForgetIso_hom_app (E : PerfectAlgCat p A.obj) :
    (perfectAlgToPointsCompForgetIso A).hom.app E = 𝟙 _ :=
  (rfl)

/-- A point of `A` is isomorphic to its target viewed as a perfect `A`-algebra. -/
private noncomputable def pointsUnderlyingIso (D : (Y).Elements) :
    D.obj ≅ (restrictScalars A).obj (over D.val) :=
  ObjectProperty.isoMk _ (CommAlgCat.isoRestrictScalarsObjOfHom (algebraMap B A.obj) D.obj.obj
    D.val.hom.hom.toRingHom (RingHom.ext fun b ↦ D.val.hom.hom.commutes b))

/-- `perfectAlgToPoints A` is faithful. -/
instance : (perfectAlgToPoints A).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun x ↦
    congrArg (fun f ↦ f.hom.hom.hom x) h))

/-- `perfectAlgToPoints A` is full. -/
instance : (perfectAlgToPoints A).Full where
  map_surjective {D E} f := by
    let g : D ⟶ E := ⟨ConcreteCategory.ofHom (C := CommAlgCat.{u} A.obj)
      { f.hom.hom.hom.toRingHom with
        commutes' := fun a ↦
          congrArg (fun g : A ⟶ (A.perfectAlgToPoints.obj E).obj ↦ g.hom.hom a) f.map_val }⟩
    exact ⟨g, Functor.Elements.hom_ext (ObjectProperty.hom_ext _
      (CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)))⟩

/-- Every point of `A` is a perfect algebra over `A`, up to isomorphism. -/
instance : (perfectAlgToPoints A).EssSurj where
  mem_essImage D := by
    refine ⟨over D.val, ⟨(Functor.Elements.isoMk (pointsUnderlyingIso A D) ?_).symm⟩⟩
    exact ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun x ↦
      CommAlgCat.isoRestrictScalarsObjOfHom_hom_hom_apply _ _ _ _ (D.val.hom.hom x)))

/-- `perfectAlgToPoints A` is an equivalence. -/
instance : (perfectAlgToPoints A).IsEquivalence where

/-- The category of elements of the points of `A` is the category of perfect `A`-algebras. -/
noncomputable abbrev pointsEquivPerfectAlg : (Y).Elements ≌ PerfectAlgCat p A.obj :=
  (perfectAlgToPoints A).asEquivalence.symm

end TauCeti.PerfectAlgCat
