/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.CategoryTheory.Comma.Over.Pullback
public import TauCeti.CategoryTheory.Sites.Over.Pullback
public import TauCeti.CategoryTheory.Sites.Pullback

/-!
# Direct and inverse images of sheaves on big sites

Let `J` be a Grothendieck topology on schemes, such as the étale or the fppf topology, and
`f : Y ⟶ X` a morphism of schemes. Base change `Over.pullback f : Over X ⥤ Over Y` is continuous
for the induced topologies on the big sites, so restriction along it is the direct image of big
`J`-sheaves `f.bigPushforward J A`, sending a sheaf `F` on `Y`-schemes to `T ↦ F(T ×_X Y)`. The
inverse image is Mathlib's `J.overMapPullback A f`, the restriction along `Over.map f`, left
adjoint to the direct image (`f.bigAdjunction J A`) since `Over.map f ⊣ Over.pullback f`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.bigPushforward`: the direct image of big `J`-sheaves along a
  morphism of schemes.
* `AlgebraicGeometry.Scheme.Hom.bigAdjunction`: the inverse image
  `GrothendieckTopology.overMapPullback` is left adjoint to the direct image.
* `AlgebraicGeometry.Scheme.bigPushforwardBaseChangeIso`: direct images commute with restriction
  along every base change.
* `AlgebraicGeometry.Scheme.Hom.bigPullbackConstantSheafIso`: inverse image preserves constant
  sheaves whenever the sites admit weak sheafification.
-/

public section

universe v' u u'

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (J : GrothendieckTopology Scheme.{u}) (A : Type u') [Category.{v'} A]
  {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The direct image of big `J`-sheaves along `f : Y ⟶ X`: a sheaf `F` on `Y`-schemes gives the
sheaf `T ↦ F(T ×_X Y)` on `X`-schemes, the restriction along base change `Over.pullback f`, which
is continuous for the induced topologies. -/
noncomputable abbrev Hom.bigPushforward : Sheaf (J.over Y) A ⥤ Sheaf (J.over X) A :=
  (Over.pullback f).sheafPushforwardContinuous A (J.over X) (J.over Y)

/-- The inverse image of big `J`-sheaves along `f`, Mathlib's `J.overMapPullback A f` (a sheaf `G`
on `X`-schemes gives the sheaf `V ↦ G(V)` on `Y`-schemes, regarding a `Y`-scheme as an `X`-scheme
via `f`), is left adjoint to the direct image, as `Over.map f` is left adjoint to
`Over.pullback f`. -/
noncomputable abbrev Hom.bigAdjunction : J.overMapPullback A f ⊣ f.bigPushforward J A :=
  (Over.mapPullbackAdj f).sheafPushforwardContinuous (J.over Y) (J.over X)

instance bigPushforward_isRightAdjoint : (f.bigPushforward J A).IsRightAdjoint :=
  (f.bigAdjunction J A).isRightAdjoint

section BaseChange

variable {X' Y' : Scheme.{u}} {f} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} {g : X' ⟶ X}

/-- **Base change for direct images on big sites.** For a cartesian square with sides
`f : Y ⟶ X` and `g : X' ⟶ X`, the restriction to `X'` of the direct image along `f` is the direct
image along the base change `f' : Y' ⟶ X'` of the restriction to `Y'`. No hypothesis on the
morphisms is needed, as restriction to a big site over `X'` is evaluation at `X'`-schemes. -/
noncomputable def bigPushforwardBaseChangeIso (sq : IsPullback f' g' g f) :
    f.bigPushforward J A ⋙ J.overMapPullback A g ≅
      J.overMapPullback A g' ⋙ f'.bigPushforward J A :=
  letI := Functor.isContinuous_comp (Over.pullback f') (Over.map g') (J.over X') (J.over Y')
    (J.over Y)
  letI := Functor.isContinuous_comp (Over.map g) (Over.pullback f) (J.over X') (J.over X)
    (J.over Y)
  -- Both composites of pushforwards are the pushforwards along the composite functors, by
  -- definition (`Functor.sheafPushforwardContinuousComp`).
  Functor.sheafPushforwardContinuousIso sq.overPullbackCompMapIso.symm A (J.over X') (J.over Y)

/-- Over `T`, the base change isomorphism restricts the sections of `F` along the identification
`T ×_X' Y' ≅ T ×_X Y` of schemes over `Y`. -/
@[simp]
theorem bigPushforwardBaseChangeIso_hom_app_hom_app (sq : IsPullback f' g' g f)
    (F : Sheaf (J.over Y) A) (T : (Over X')ᵒᵖ) :
    ((bigPushforwardBaseChangeIso J A sq).hom.app F).hom.app T =
      F.obj.map (sq.overPullbackCompMapIso.hom.app T.unop).op :=
  (rfl)

/-- Over `T`, the inverse of the base change isomorphism restricts the sections of `F` along the
identification `T ×_X Y ≅ T ×_X' Y'` of schemes over `Y`. -/
@[simp]
theorem bigPushforwardBaseChangeIso_inv_app_hom_app (sq : IsPullback f' g' g f)
    (F : Sheaf (J.over Y) A) (T : (Over X')ᵒᵖ) :
    ((bigPushforwardBaseChangeIso J A sq).inv.app F).hom.app T =
      F.obj.map (sq.overPullbackCompMapIso.inv.app T.unop).op :=
  (rfl)

end BaseChange

variable [HasWeakSheafify (J.over X) A] [HasWeakSheafify (J.over Y) A]

/-- The constant sheaf on `Y` with value `M` is the inverse image of the constant sheaf on `X`
with the same value. -/
noncomputable def Hom.bigPullbackConstantSheafIso (M : A) :
    (constantSheaf (J.over Y) A).obj M ≅
      (J.overMapPullback A f).obj ((constantSheaf (J.over X) A).obj M) := by
  let : (Over.pullback f).Final := final_of_representablyFlat _
  exact ((Over.pullback f).sheafPullbackConstantSheafIso A (J.over X) (J.over Y) M).symm ≪≫
    ((Over.mapPullbackAdj f).sheafPullbackIso A (J.over Y) (J.over X)).app _

/-- The big-site comparison uses the constant-sheaf comparison for base change followed by the
comparison between the two inverse-image functors. -/
theorem Hom.bigPullbackConstantSheafIso_eq (M : A) :
    letI : (Over.pullback f).Final := final_of_representablyFlat _
    f.bigPullbackConstantSheafIso J A M =
      ((Over.pullback f).sheafPullbackConstantSheafIso A (J.over X) (J.over Y) M).symm ≪≫
        ((Over.mapPullbackAdj f).sheafPullbackIso A (J.over Y) (J.over X)).app _ := by
  unfold Hom.bigPullbackConstantSheafIso
  rfl

end AlgebraicGeometry.Scheme
