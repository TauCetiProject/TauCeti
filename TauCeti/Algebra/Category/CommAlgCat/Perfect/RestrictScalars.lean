/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect
public import TauCeti.Algebra.Category.Ring.Perfect
public import Mathlib.CategoryTheory.Elements

/-!
# Change of base for perfect algebras

For a perfect algebra `A` over `B`, a map `A ⟶ D` of perfect `B`-algebras makes `D` a perfect
`A`-algebra (`TauCeti.CommAlgCat.PerfectFpAlgCat.over`). With restriction of scalars along `B → A`
(`TauCeti.CommAlgCat.perfectRestrictScalars`), this identifies the category of elements of the
functor of points of `A` on perfect `B`-algebras with the category of perfect `A`-algebras.

Forgetting the base altogether gives a functor from perfect `B`-algebras to perfect rings.

* `TauCeti.CommAlgCat.perfectForgetToRing`: the perfect ring underlying a perfect algebra.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.perfectAlgToPoints`: a perfect `A`-algebra as a point of `A`.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.pointsEquivPerfectAlg`: the category of elements of the points
  of `A` is the category of perfect `A`-algebras.

## Provenance

Adapted from `New.Variety.hasUniversalPoints_restrictPerfectAlg` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe v u

open CategoryTheory CategoryTheory.Functor

/-- The functor from perfect `R`-algebras of characteristic `p` to perfect rings of characteristic
`p` which forgets the `R`-algebra structure. An abbreviation, so that its values and maps unfold to
the underlying rings and ring homomorphisms. -/
noncomputable abbrev TauCeti.CommAlgCat.perfectForgetToRing (p : ℕ) (R : Type v) [CommRing R] :
    PerfectFpAlgCat.{u} p R ⥤ (TauCeti.isPerfectFpAlgebra.{u} p).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) fun S ↦
    isPerfectFpAlgebra_iff.mpr (_root_.CommAlgCat.isPerfectFpAlgebra_iff.mp S.property)

namespace TauCeti.CommAlgCat.PerfectFpAlgCat

variable {p : ℕ} {B : Type u} [CommRing B]

/-- For a map `f : A ⟶ D` of perfect `B`-algebras, `over f` is `D` regarded as a perfect `A`-algebra
through `f`. -/
noncomputable abbrev over {A D : PerfectFpAlgCat.{u} p B} (f : A ⟶ D) :
    PerfectFpAlgCat.{u} p A.obj :=
  letI : Algebra A.obj D.obj := f.hom.hom.toRingHom.toAlgebra
  ⟨CommAlgCat.of A.obj D.obj,
    CommAlgCat.isPerfectFpAlgebra_iff.2
      ((CommAlgCat.isPerfectFpAlgebra_iff (S := D.obj)).1 D.property)⟩

/-- The `A`-algebra structure of `over f` is `f`. -/
theorem algebraMap_over_apply {A D : PerfectFpAlgCat.{u} p B} (f : A ⟶ D) (a : A.obj) :
    algebraMap A.obj (over f).obj a = f.hom.hom a :=
  rfl

variable (A : PerfectFpAlgCat.{u} p B)

local notation "Y" => coyoneda.obj (Opposite.op A)

-- The body is exposed so that the point given by `D` is seen to live in the restriction of scalars
-- of `D`, which the characterising lemmas below state.
/-- A perfect `A`-algebra `D` gives the point `algebraMap A D` of `A` in the restriction of
scalars of `D`. -/
@[expose] noncomputable def perfectAlgToPoints :
    PerfectFpAlgCat.{u} p A.obj ⥤ (Y).Elements where
  obj D := (Y).elementsMk ((perfectRestrictScalars (algebraMap B A.obj)).obj D)
    (perfectStructureMap D)
  map f := Functor.Elements.homMk ((perfectRestrictScalars (algebraMap B A.obj)).map f)
    (perfectStructureMap_comp_map f)
  map_id _ := Functor.Elements.hom_ext ((perfectRestrictScalars (algebraMap B A.obj)).map_id _)
  map_comp f g :=
    Functor.Elements.hom_ext ((perfectRestrictScalars (algebraMap B A.obj)).map_comp f g)

/-- The point of `A` given by a perfect `A`-algebra `E` is its algebra map. -/
@[simp]
theorem perfectAlgToPoints_obj_val_hom_apply (E : PerfectFpAlgCat.{u} p A.obj) (a : A.obj) :
    ((perfectAlgToPoints A).obj E).val.hom.hom a = algebraMap A.obj E.obj a :=
  perfectStructureMap_hom_hom_apply E a

/-- The projection from the category of points restricts the scalars of a perfect algebra. -/
noncomputable def perfectAlgToPointsCompForgetIso :
    perfectAlgToPoints A ⋙ Elements.π (Y) ≅
      perfectRestrictScalars (algebraMap B A.obj) :=
  Iso.refl _

/-- The components of `perfectAlgToPointsCompForgetIso` are identities. -/
@[simp]
theorem perfectAlgToPointsCompForgetIso_hom_app (E : PerfectFpAlgCat.{u} p A.obj) :
    (perfectAlgToPointsCompForgetIso A).hom.app E = 𝟙 _ :=
  (rfl)

/-- `perfectAlgToPoints A` is faithful. -/
instance : (perfectAlgToPoints A).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun x ↦
    congrArg (fun f ↦ f.hom.hom.hom x) h))

/-- `perfectAlgToPoints A` is full. -/
instance : (perfectAlgToPoints A).Full where
  map_surjective f :=
    (exists_perfectRestrictScalars_map_eq f.hom f.map_val).imp fun _ h ↦
      Functor.Elements.hom_ext h

/-- Every point of `A` is a perfect algebra over `A`, up to isomorphism. -/
instance : (perfectAlgToPoints A).EssSurj where
  mem_essImage D := by
    obtain ⟨T, e, he⟩ := exists_iso_perfectRestrictScalars_obj D.val
    exact ⟨T, ⟨(Functor.Elements.isoMk e he).symm⟩⟩

/-- `perfectAlgToPoints A` is an equivalence. -/
instance : (perfectAlgToPoints A).IsEquivalence where

/-- The category of elements of the points of `A` is the category of perfect `A`-algebras. -/
noncomputable abbrev pointsEquivPerfectAlg : (Y).Elements ≌ PerfectFpAlgCat.{u} p A.obj :=
  (perfectAlgToPoints A).asEquivalence.symm

end TauCeti.CommAlgCat.PerfectFpAlgCat
