/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.BaseChange
public import TauCeti.Algebra.Category.CommAlgCat.TestRing
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.UniversalPoints

/-!
# The cohomology of a base change on test rings

Let `Y` be a functor on rings over `R` and `S` an `R`-algebra. A point of the base change
`Y_S = Y ×_{Hom(R, -)} Hom(S, -)` with values in a ring `B` is a point of `Y` together with a
map `S ⟶ B` over `R`. So the points of `Y_S` with values in an `S`-algebra `B` whose structure
map is the algebra map form a subfunctor `CategoryTheory.Functor.baseChangeAlgPoints` of `Y_S` on
`S`-algebras: the points of `Y` over `R` with values in `S`-algebras.

Every point `z` of `Y_S` with values in a test ring `B` is universal over itself: the structure
map of `z` makes `B` a test `S`-algebra, and `z` is a point of `baseChangeAlgPoints` with values
in it. Hence the comparison map from the cohomology of `Y_S` on test rings to the cohomology of
`baseChangeAlgPoints` on test `S`-algebras is bijective in every degree, for every coefficient
functor (`CategoryTheory.Functor.isExtComparisonBijective_baseChangeAlgPoints`).

## Main definitions and results

* `CategoryTheory.Functor.baseChangeAlgPoints`: the points of `Y_S` on `S`-algebras whose structure
  map is the algebra map.
* `CategoryTheory.Functor.baseChangeAlgPointsTestι`: its inclusion into `Y_S`, as a map over the
  forgetful functor `TauCeti.TestRingOver.toTestRingCat` from test `S`-algebras to test rings.
* `CategoryTheory.Functor.hasUniversalPoints_baseChangeAlgPoints`,
  `CategoryTheory.Functor.isExtComparisonBijective_baseChangeAlgPoints`: every point of `Y_S` on a
  test ring is universal, so the comparison is bijective in every degree.

## Provenance

Adapted and generalized from
<https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC, which descends from
<https://github.com/lsernau/grh-lean>), file `src/Lib/Cohomology/SmoothBaseChange.lean`
(`New.Variety.algToBaseChange`, `New.Variety.isBijective_algToBaseChange`). There `Y` is a scheme
over `Spec R` with its points functor `New.Variety.algPointsOf`; here `Y` is any functor on rings
over `R` with main's base change `CategoryTheory.Functor.baseChange`.
-/

public section

open CategoryTheory Limits Opposite TauCeti

universe t t' u

namespace CategoryTheory.Functor

variable {R : CommRingCat.{u}} (Y : CommRingCat.{u} ⥤ Type (u + 1))
  (s : Y ⟶ uliftCoyoneda.{u + 1}.obj (op R)) (S : Under R)

/-- The structure map of the image of a point of `Y_S` under a ring map `f` is the structure map
of the point followed by `f`. -/
lemma baseChangeSnd_app_map_down {B B' : CommRingCat.{u}} (f : B ⟶ B')
    (z : ((Y.baseChange s).obj (op S)).obj B) :
    ((Y.baseChangeSnd s (op S)).app B' (((Y.baseChange s).obj (op S)).map f z)).down =
      ((Y.baseChangeSnd s (op S)).app B z).down ≫ f := by
  rw [NatTrans.naturality_apply (Y.baseChangeSnd s (op S)) f z]
  rfl

/-- The points of the base change `Y_S` with values in an `S`-algebra `B` whose structure map is
the algebra map `S ⟶ B`: the points of `Y` over `R` with values in `S`-algebras. Community
`New.Variety.algPointsOf`, embedded by `New.Variety.algToBaseChange`. -/
def baseChangeAlgPoints :
    Subfunctor (forget₂ (CommAlgCat.{u} S.right) CommRingCat.{u} ⋙ (Y.baseChange s).obj (op S))
    where
  obj B := {z | ((Y.baseChangeSnd s (op S)).app _ z).down =
    CommRingCat.ofHom (algebraMap S.right B)}
  map {B B'} f z hz := by
    change ((Y.baseChangeSnd s (op S)).app _ (((Y.baseChange s).obj (op S)).map
      ((forget₂ (CommAlgCat.{u} S.right) CommRingCat.{u}).map f) z)).down =
        CommRingCat.ofHom (algebraMap S.right B')
    rw [baseChangeSnd_app_map_down,
      show ((Y.baseChangeSnd s (op S)).app _ z).down = CommRingCat.ofHom (algebraMap S.right B)
        from hz]
    exact CommRingCat.hom_ext (RingHom.ext fun a ↦ f.hom.commutes a)

/-- A point of `Y_S` lies in `baseChangeAlgPoints` exactly when its structure map is the algebra
map. -/
lemma mem_baseChangeAlgPoints_obj_iff {B : CommAlgCat.{u} S.right}
    (z : ((Y.baseChange s).obj (op S)).obj ((forget₂ (CommAlgCat.{u} S.right) CommRingCat).obj B)) :
    z ∈ (Y.baseChangeAlgPoints s S).obj B ↔
      ((Y.baseChangeSnd s (op S)).app _ z).down = CommRingCat.ofHom (algebraMap S.right B) :=
  Iff.rfl

/-- The inclusion of `baseChangeAlgPoints` on test `S`-algebras into `Y_S` on test rings, as a map
over the forgetful functor `TestRingOver.toTestRingCat`. -/
noncomputable abbrev baseChangeAlgPointsTestι :
    (ObjectProperty.ι (CommAlgCat.isTestRing.{u} S.right) ⋙ (Y.baseChangeAlgPoints s S).toFunctor) ⟶
      TestRingOver.toTestRingCat.{u} S.right ⋙
        (ObjectProperty.ι CommRingCat.isTestRing.{u} ⋙ (Y.baseChange s).obj (op S)) :=
  Functor.whiskerLeft (ObjectProperty.ι _) (Y.baseChangeAlgPoints s S).ι

/-- **Every point of a base change is universal.** A point `z` of `Y_S` with values in a test
ring `B` is universal over itself: its structure map makes `B` a test `S`-algebra, at which `z`
is a point of `baseChangeAlgPoints`, and every other such point over `z` comes from a unique map
of test `S`-algebras. -/
theorem hasUniversalPoints_baseChangeAlgPoints (F : TestRingCat.{u} ⥤ AddCommGrpCat.{u + 1}) :
    HasUniversalPoints.{0, u, u + 1, u, u + 1} (TestRingOver.toTestRingCat.{u} S.right)
      (𝟙 (TestRingOver.toTestRingCat.{u} S.right ⋙ F)) (Y.baseChangeAlgPointsTestι s S) := by
  refine (hasUniversalPoints_iff _ _ _).2 fun c z ↦ ?_
  let ψ : S.right ⟶ c.obj := ((Y.baseChangeSnd s (op S)).app c.obj z).down
  let _ : Algebra S.right c.obj := ψ.hom.toAlgebra
  let B : TestRingOver.{u} S.right :=
    ⟨CommAlgCat.of S.right c.obj, (CommAlgCat.isTestRing_iff _ _).mpr inferInstance⟩
  have hz : z ∈ (Y.baseChangeAlgPoints s S).obj B.obj := by
    rw [mem_baseChangeAlgPoints_obj_iff]
    exact (CommRingCat.ofHom_hom ψ).symm
  refine ⟨B, ⟨z, hz⟩, 𝟙 c, ⟨?_, fun D z' f hz' ↦ ?_, ?_⟩⟩
  · erw [Functor.map_id]
    rfl
  · have hz'' : z'.val = ((Y.baseChange s).obj (op S)).map f.hom z := hz'
    -- `f` is a map of `S`-algebras: both structure maps are the one of `z'`
    have hcomm : ψ ≫ f.hom = CommRingCat.ofHom (algebraMap S.right D.obj) := by
      have h := z'.property
      rw [mem_baseChangeAlgPoints_obj_iff] at h
      rw [← h, hz'']
      exact (baseChangeSnd_app_map_down Y s S f.hom z).symm
    let g : B ⟶ D := ObjectProperty.homMk (CommAlgCat.ofHom
      { toRingHom := f.hom.hom
        commutes' := fun a ↦ (congrArg (fun k ↦ k.hom a) hcomm :) })
    refine ⟨g, ⟨Subtype.ext ?_, ?_⟩, fun g' ⟨_, hg'⟩ ↦ ?_⟩
    · exact hz''.symm
    · ext x
      rfl
    · ext x
      exact congrArg (fun k : c ⟶ (TestRingOver.toTestRingCat.{u} S.right).obj D ↦ k.hom.hom x) hg'
  · exact (ConcreteCategory.bijective_of_isIso _).comp
      (ConcreteCategory.bijective_of_isIso (F.mapIso (Iso.refl c)).hom)

variable [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{u + 1})]
  [HasExt.{t'} (TestRingOver.{u} S.right ⥤ AddCommGrpCat.{u + 1})]
  [EnoughInjectives (TestRingCat.{u} ⥤ AddCommGrpCat.{u + 1})]
  [EnoughInjectives (TestRingOver.{u} S.right ⥤ AddCommGrpCat.{u + 1})]

/-- **Cohomology of a base change on test rings.** For every coefficient functor `F` on test
rings, the comparison from the cohomology of `Y_S` on test rings with coefficients in `F` to the
cohomology of the points of `Y` over `R` on test `S`-algebras is bijective in every degree.
Community `New.Variety.isBijective_algToBaseChange`. -/
theorem isExtComparisonBijective_baseChangeAlgPoints
    (F : TestRingCat.{u} ⥤ AddCommGrpCat.{u + 1}) :
    IsExtComparisonBijective.{t, t'} (TestRingOver.toTestRingCat.{u} S.right)
      (𝟙 (TestRingOver.toTestRingCat.{u} S.right ⋙ F))
      (freeComparisonMap (TestRingOver.toTestRingCat.{u} S.right)
        (Y.baseChangeAlgPointsTestι s S)) :=
  (Y.hasUniversalPoints_baseChangeAlgPoints s S F).isExtComparisonBijective

end CategoryTheory.Functor
