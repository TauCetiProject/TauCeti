/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.TestRing
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.BaseChange.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.UniversalPoints

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The cohomology of a base change on test rings

Let `Z` be a functor on rings with a map `t : Z ⟶ Hom(A, -)`, a functor over the ring `A`. The
points `z` of `Z` with values in an `A`-algebra `B` whose structure map `t z : A ⟶ B` is the
algebra map form a subfunctor `CategoryTheory.Functor.algPoints` of `Z` on `A`-algebras.

Every point `z` of `Z` with values in a test ring `B` is universal over itself: the structure
map of `z` makes `B` a test `A`-algebra, and `z` is a point of `algPoints` with values in it.
Hence the comparison map from the cohomology of `Z` on test rings to the cohomology of `algPoints`
on test `A`-algebras is bijective in every degree, for every coefficient functor
(`CategoryTheory.Functor.isExtComparisonBijective_algPoints`).

For a functor `Y` on rings over `R` and an `R`-algebra `S`, the base change
`Y_S = Y ×_{Hom(R, -)} Hom(S, -)` is a functor over `S`, and the projection `Y_S ⟶ Y` identifies
its `algPoints` with the points of `Y` over `R` with values in `S`-algebras
(`CategoryTheory.Functor.algPointsOver`, `CategoryTheory.Functor.baseChangeAlgPointsIso`). So the
cohomology of `Y_S` on test rings is the cohomology of the points of `Y` over `R` on test
`S`-algebras (`CategoryTheory.Functor.isExtComparisonBijective_algPointsOver`).

## Main definitions and results

* `CategoryTheory.Functor.algPoints`: the points of a functor over `A` on `A`-algebras whose
  structure map is the algebra map, with its inclusion `CategoryTheory.Functor.algPointsTestι`
  on test `A`-algebras over the forgetful functor `TauCeti.TestRingOver.toTestRingCat`.
* `CategoryTheory.Functor.hasUniversalPoints_algPoints`,
  `CategoryTheory.Functor.isExtComparisonBijective_algPoints`: every point on a test ring is
  universal, so the comparison is bijective in every degree.
* `CategoryTheory.Functor.algPointsOver`: the points of a functor `Y` over `R` with values in
  `S`-algebras, and `CategoryTheory.Functor.baseChangeAlgPointsIso`, its identification with the
  `algPoints` of the base change `Y_S`.
* `CategoryTheory.Functor.isExtComparisonBijective_algPointsOver`: the cohomology of `Y_S` on test
  rings agrees with that of the points of `Y` over `R` on test `S`-algebras.

## Provenance

Adapted and generalized from
<https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC, which descends from
<https://github.com/lsernau/grh-lean>), file `src/Lib/Cohomology/SmoothBaseChange.lean`
(`New.Variety.algToBaseChange`, `New.Variety.isBijective_algToBaseChange`). There `Y` is a scheme
over `Spec R` with its points functor `New.Variety.algPointsOf`; here the comparison is proved for
any functor over a ring, and the base change of a functor on rings over `R` is the base change
`CategoryTheory.Functor.baseChange`.
-/

public section

open CategoryTheory Limits Opposite TauCeti

universe t t' w u

namespace CategoryTheory.Functor

section AlgPoints

variable {A : CommRingCat.{u}} (Z : CommRingCat.{u} ⥤ Type (max w u))
  (t : Z ⟶ uliftCoyoneda.{w}.obj (op A))

/-- The points of a functor `Z` over `A` with values in an `A`-algebra `B` whose structure map
`A ⟶ B` is the algebra map. -/
def algPoints : Subfunctor (forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙ Z) where
  obj B := {z | (t.app _ z).down = CommRingCat.ofHom (algebraMap A B)}
  map {B B'} f z hz := by
    -- membership in the preimage of a set-builder set, at the composite `forget₂ ⋙ Z`
    change (t.app _ (Z.map ((forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map f) z)).down =
      CommRingCat.ofHom (algebraMap A B')
    rw [uliftCoyoneda_naturality_down, show (t.app _ z).down = _ from hz]
    exact CommRingCat.hom_ext (RingHom.ext fun a ↦ f.hom.commutes a)

/-- A point of `Z` lies in `algPoints` exactly when its structure map is the algebra map. -/
@[simp]
lemma mem_algPoints_obj_iff {B : CommAlgCat.{u} A}
    (z : Z.obj ((forget₂ (CommAlgCat.{u} A) CommRingCat).obj B)) :
    z ∈ (Z.algPoints t).obj B ↔ (t.app _ z).down = CommRingCat.ofHom (algebraMap A B) :=
  Iff.rfl

/-- The inclusion of `algPoints` on test `A`-algebras into `Z` on test rings, as a map over the
forgetful functor `TestRingOver.toTestRingCat`. -/
noncomputable abbrev algPointsTestι :
    (ObjectProperty.ι (CommAlgCat.isTestRing.{u} A) ⋙ (Z.algPoints t).toFunctor) ⟶
      TestRingOver.toTestRingCat.{u} A ⋙ (ObjectProperty.ι CommRingCat.isTestRing.{u} ⋙ Z) :=
  Functor.whiskerLeft (ObjectProperty.ι _) (Z.algPoints t).ι

/-- `algPointsTestι` sends a point of `algPoints` to the underlying point of `Z`. -/
lemma algPointsTestι_app_apply (B : TestRingOver.{u} A) (z : (Z.algPoints t).obj B.obj) :
    (Z.algPointsTestι t).app B z = z.val :=
  rfl

end AlgPoints

section Universal

variable {A : CommRingCat.{u}} (Z : CommRingCat.{u} ⥤ Type (max w (u + 1)))
  (t : Z ⟶ uliftCoyoneda.{max w (u + 1)}.obj (op A))

/-- **Every point of a functor over `A` is universal.** A point `z` of `Z` with values in a test
ring `c` is universal over itself: its structure map makes `c` a test `A`-algebra, at which `z`
is a point of `algPoints`, and every other such point over `z` comes from a unique map of test
`A`-algebras. -/
theorem hasUniversalPoints_algPoints (F : TestRingCat.{u} ⥤ AddCommGrpCat.{max w (u + 1)}) :
    HasUniversalPoints.{w, u, u + 1, u, u + 1} (TestRingOver.toTestRingCat.{u} A)
      (𝟙 (TestRingOver.toTestRingCat.{u} A ⋙ F)) (Z.algPointsTestι t) := by
  refine (hasUniversalPoints_iff _ _ _).2 fun c z ↦ ?_
  let ψ : A ⟶ c.obj := (t.app c.obj z).down
  let _ : Algebra A c.obj := ψ.hom.toAlgebra
  have : IsTestRing c.obj := (CommRingCat.isTestRing_iff _).mp c.property
  let B : TestRingOver.{u} A := TestRingOver.ofAlg A c.obj
  -- the test ring underlying `B` is `c`, and `𝟙 c` is used as a map `c ⟶ (toTestRingCat A).obj B`
  have hz : z ∈ (Z.algPoints t).obj B.obj :=
    (Z.mem_algPoints_obj_iff t _).2 (CommRingCat.ofHom_hom ψ).symm
  refine ⟨B, ⟨z, hz⟩, 𝟙 c, ⟨?_, fun D z' f hz' ↦ ?_, ?_⟩⟩
  · exact (ConcreteCategory.congr_hom ((ObjectProperty.ι _ ⋙ Z).map_id c) z).symm
  · rw [algPointsTestι_app_apply] at hz'
    -- `f` is a map of `A`-algebras: both structure maps are the one of `z'`
    have hcomm : ψ ≫ f.hom = CommRingCat.ofHom (algebraMap A D.obj) := by
      rw [← (Z.mem_algPoints_obj_iff t _).1 z'.property, hz']
      exact (uliftCoyoneda_naturality_down t f.hom z).symm
    let g : B ⟶ D := ObjectProperty.homMk (CommAlgCat.ofHom
      { toRingHom := f.hom.hom
        commutes' := fun a ↦ (congrArg (fun k ↦ k.hom a) hcomm :) })
    refine ⟨g, ⟨Subtype.ext hz'.symm, ?_⟩, fun g' ⟨_, hg'⟩ ↦ ?_⟩
    · ext x
      rfl
    · ext x
      exact congrArg (fun k : c ⟶ (TestRingOver.toTestRingCat.{u} A).obj D ↦ k.hom.hom x) hg'
  · -- the map is `F.map (𝟙 c)` followed by the component of `𝟙`, both identities
    exact (ConcreteCategory.bijective_of_isIso _).comp
      (ConcreteCategory.bijective_of_isIso (F.mapIso (Iso.refl c)).hom)

variable [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max w (u + 1)})]
  [HasExt.{t'} (TestRingOver.{u} A ⥤ AddCommGrpCat.{max w (u + 1)})]
  [EnoughInjectives (TestRingCat.{u} ⥤ AddCommGrpCat.{max w (u + 1)})]
  [EnoughInjectives (TestRingOver.{u} A ⥤ AddCommGrpCat.{max w (u + 1)})]

/-- **Cohomology of a functor over `A` on test `A`-algebras.** For every coefficient functor `F`
on test rings, the comparison from the cohomology of `Z` on test rings with coefficients in `F`
to the cohomology of `algPoints` on test `A`-algebras is bijective in every degree. -/
theorem isExtComparisonBijective_algPoints
    (F : TestRingCat.{u} ⥤ AddCommGrpCat.{max w (u + 1)}) :
    IsExtComparisonBijective.{t, t'} (TestRingOver.toTestRingCat.{u} A)
      (𝟙 (TestRingOver.toTestRingCat.{u} A ⋙ F))
      (freeComparisonMap (TestRingOver.toTestRingCat.{u} A) (Z.algPointsTestι t)) :=
  (Z.hasUniversalPoints_algPoints t F).isExtComparisonBijective

end Universal

section BaseChange

variable {R : CommRingCat.{u}} (Y : CommRingCat.{u} ⥤ Type (max w u))
  (s : Y ⟶ uliftCoyoneda.{w}.obj (op R)) (S : Under R)

/-- The points of a functor `Y` over `R` with values in `S`-algebras: the points `y` with values in
an `S`-algebra `B` whose structure map `R ⟶ B` is the composite `R ⟶ S ⟶ B`. They are the points
of `algPoints` of `Y` over `R` at `B` with its scalars restricted to `R` (as functors on rings,
restricting scalars along `R ⟶ S` and forgetting agree with forgetting). -/
noncomputable def algPointsOver :
    Subfunctor (forget₂ (CommAlgCat.{u} S.right) CommRingCat.{u} ⋙ Y) :=
  (Y.algPoints s).whiskerLeft (CommAlgCat.restrictScalars S.hom.hom)

/-- A point of `Y` lies in `algPointsOver` exactly when its structure map factors as
`R ⟶ S ⟶ B`. -/
@[simp]
lemma mem_algPointsOver_obj_iff {B : CommAlgCat.{u} S.right}
    (y : Y.obj ((forget₂ (CommAlgCat.{u} S.right) CommRingCat).obj B)) :
    y ∈ (Y.algPointsOver s S).obj B ↔
      (s.app _ y).down = S.hom ≫ CommRingCat.ofHom (algebraMap S.right B) :=
  (Subfunctor.mem_whiskerLeft_obj_iff _ _ _).trans <| (Y.mem_algPoints_obj_iff s _).trans <|
    Iff.of_eq <| congrArg _ <| CommRingCat.hom_ext <| RingHom.ext fun r ↦
      CommAlgCat.algebraMap_restrictScalarsObj S.hom.hom B r

/-- The projection `Y_S ⟶ Y` sends a point of `Y_S` whose structure map is the algebra map to a
point of `Y` over `R` with values in an `S`-algebra. -/
lemma baseChangeFst_app_mem_algPointsOver {B : CommAlgCat.{u} S.right}
    (z : (((Y.baseChange s).obj (op S)).algPoints (Y.baseChangeSnd s (op S))).obj B) :
    (Y.baseChangeFst s (op S)).app _ z.val ∈ (Y.algPointsOver s S).obj B := by
  rw [mem_algPointsOver_obj_iff, ← (mem_algPoints_obj_iff _ _ _).1 z.property]
  exact congrArg ULift.down
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.isPullback_baseChange s (op S)).w _) z.val)

/-- The projection `Y_S ⟶ Y`, from the points of `Y_S` whose structure map is the algebra map to
the points of `Y` over `R` with values in `S`-algebras. -/
noncomputable def baseChangeAlgPointsHom :
    (((Y.baseChange s).obj (op S)).algPoints (Y.baseChangeSnd s (op S))).toFunctor ⟶
      (Y.algPointsOver s S).toFunctor :=
  Subfunctor.lift (Subfunctor.ι _ ≫ Functor.whiskerLeft _ (Y.baseChangeFst s (op S)))
    (by rintro B _ ⟨z, rfl⟩; exact Y.baseChangeFst_app_mem_algPointsOver s S z)

/-- `baseChangeAlgPointsHom` followed by the inclusion into `Y` is the projection `Y_S ⟶ Y`. -/
@[reassoc (attr := simp)]
lemma baseChangeAlgPointsHom_ι :
    Y.baseChangeAlgPointsHom s S ≫ (Y.algPointsOver s S).ι =
      (((Y.baseChange s).obj (op S)).algPoints (Y.baseChangeSnd s (op S))).ι ≫
        Functor.whiskerLeft _ (Y.baseChangeFst s (op S)) :=
  (rfl)

/-- `baseChangeAlgPointsHom` is the projection `Y_S ⟶ Y` on underlying points. -/
lemma baseChangeAlgPointsHom_app_apply_val {B : CommAlgCat.{u} S.right}
    (z : (((Y.baseChange s).obj (op S)).algPoints (Y.baseChangeSnd s (op S))).obj B) :
    ((Y.baseChangeAlgPointsHom s S).app B z).val = (Y.baseChangeFst s (op S)).app _ z.val :=
  (rfl)

instance : IsIso (Y.baseChangeAlgPointsHom s S) := by
  have (B : CommAlgCat.{u} S.right) : IsIso ((Y.baseChangeAlgPointsHom s S).app B) := by
    -- `Y_S` is a fibre product of types at `B`
    have hpb :=
      ((evaluation _ _).obj ((forget₂ (CommAlgCat.{u} S.right) CommRingCat).obj B)).map_isPullback
        (Y.isPullback_baseChange s (op S))
    refine (isIso_iff_bijective _).2 ⟨fun z z' h ↦ ?_, fun y ↦ ?_⟩
    · refine Subtype.ext (Types.ext_of_isPullback hpb (congrArg Subtype.val h) (ULift.ext ?_))
      exact ((mem_algPoints_obj_iff _ _ _).1 z.property).trans
        ((mem_algPoints_obj_iff _ _ _).1 z'.property).symm
    · obtain ⟨z, hz, hz'⟩ := Types.exists_of_isPullback hpb y.val
        (ULift.up (CommRingCat.ofHom (algebraMap S.right B)))
        (ULift.ext ((Y.mem_algPointsOver_obj_iff s S _).1 y.property))
      exact ⟨⟨z, (mem_algPoints_obj_iff _ _ _).2 (congrArg ULift.down hz')⟩, Subtype.ext hz⟩
  exact NatIso.isIso_of_isIso_app _

/-- The points of the base change `Y_S` whose structure map is the algebra map are the points of
`Y` over `R` with values in `S`-algebras, through the projection `Y_S ⟶ Y`. -/
noncomputable def baseChangeAlgPointsIso :
    (((Y.baseChange s).obj (op S)).algPoints (Y.baseChangeSnd s (op S))).toFunctor ≅
      (Y.algPointsOver s S).toFunctor :=
  asIso (Y.baseChangeAlgPointsHom s S)

/-- The isomorphism `baseChangeAlgPointsIso` is given by the projection `Y_S ⟶ Y`. -/
@[simp]
lemma baseChangeAlgPointsIso_hom :
    (Y.baseChangeAlgPointsIso s S).hom = Y.baseChangeAlgPointsHom s S :=
  (rfl)

/-- The inverse of `baseChangeAlgPointsIso` followed by the projection `Y_S ⟶ Y` is the inclusion
into `Y`. -/
@[reassoc (attr := simp)]
lemma baseChangeAlgPointsIso_inv_ι_baseChangeFst :
    (Y.baseChangeAlgPointsIso s S).inv ≫
        (((Y.baseChange s).obj (op S)).algPoints (Y.baseChangeSnd s (op S))).ι ≫
          Functor.whiskerLeft _ (Y.baseChangeFst s (op S)) =
      (Y.algPointsOver s S).ι := by
  rw [Iso.inv_comp_eq, baseChangeAlgPointsIso_hom, baseChangeAlgPointsHom_ι]

/-- The point of `Y_S` corresponding to a point `y` of `Y` over `R` projects to `y`. -/
lemma baseChangeFst_app_baseChangeAlgPointsIso_inv_app_val {B : CommAlgCat.{u} S.right}
    (y : (Y.algPointsOver s S).obj B) :
    (Y.baseChangeFst s (op S)).app _ ((Y.baseChangeAlgPointsIso s S).inv.app B y).val = y.val :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (Y.baseChangeAlgPointsIso_inv_ι_baseChangeFst s S) B) y

end BaseChange

section BaseChangeComparison

variable {R : CommRingCat.{u}} (Y : CommRingCat.{u} ⥤ Type (max w (u + 1)))
  (s : Y ⟶ uliftCoyoneda.{max w (u + 1)}.obj (op R)) (S : Under R)

/-- The map from the points of `Y` over `R` on test `S`-algebras to the base change `Y_S` on test
rings, over the forgetful functor `TestRingOver.toTestRingCat`: the inverse of
`baseChangeAlgPointsIso` followed by `algPointsTestι`. -/
noncomputable abbrev algPointsOverTestι :
    (ObjectProperty.ι (CommAlgCat.isTestRing.{u} S.right) ⋙ (Y.algPointsOver s S).toFunctor) ⟶
      TestRingOver.toTestRingCat.{u} S.right ⋙
        (ObjectProperty.ι CommRingCat.isTestRing.{u} ⋙ (Y.baseChange s).obj (op S)) :=
  Functor.whiskerLeft (ObjectProperty.ι _) (Y.baseChangeAlgPointsIso s S).inv ≫
    ((Y.baseChange s).obj (op S)).algPointsTestι (Y.baseChangeSnd s (op S))

/-- The point of `Y_S` that `algPointsOverTestι` assigns to a point `y` of `Y` over `R` with values
in a test `S`-algebra projects to `y`. -/
lemma baseChangeFst_app_algPointsOverTestι_app (B : TestRingOver.{u} S.right)
    (y : (Y.algPointsOver s S).obj B.obj) :
    (Y.baseChangeFst s (op S)).app _ ((Y.algPointsOverTestι s S).app B y) = y.val :=
  Y.baseChangeFst_app_baseChangeAlgPointsIso_inv_app_val s S y

/-- The point of `Y_S` that `algPointsOverTestι` assigns to a point of `Y` over `R` with values in
a test `S`-algebra `B` has the algebra map `S ⟶ B` as its structure map. -/
lemma baseChangeSnd_app_algPointsOverTestι_app_down (B : TestRingOver.{u} S.right)
    (y : (Y.algPointsOver s S).obj B.obj) :
    ((Y.baseChangeSnd s (op S)).app _ ((Y.algPointsOverTestι s S).app B y)).down =
      CommRingCat.ofHom (algebraMap S.right B.obj) :=
  (mem_algPoints_obj_iff _ _ _).1 ((Y.baseChangeAlgPointsIso s S).inv.app B.obj y).property

variable [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max w (u + 1)})]
  [HasExt.{t'} (TestRingOver.{u} S.right ⥤ AddCommGrpCat.{max w (u + 1)})]
  [EnoughInjectives (TestRingCat.{u} ⥤ AddCommGrpCat.{max w (u + 1)})]
  [EnoughInjectives (TestRingOver.{u} S.right ⥤ AddCommGrpCat.{max w (u + 1)})]

/-- **Cohomology of a base change on test rings.** For every coefficient functor `F` on test
rings, the comparison from the cohomology of the base change `Y_S` on test rings with
coefficients in `F` to the cohomology of the points of `Y` over `R` on test `S`-algebras is
bijective in every degree. -/
theorem isExtComparisonBijective_algPointsOver
    (F : TestRingCat.{u} ⥤ AddCommGrpCat.{max w (u + 1)}) :
    IsExtComparisonBijective.{t, t'} (TestRingOver.toTestRingCat.{u} S.right)
      (𝟙 (TestRingOver.toTestRingCat.{u} S.right ⋙ F))
      (freeComparisonMap (TestRingOver.toTestRingCat.{u} S.right)
        (Y.algPointsOverTestι s S)) :=
  (((Y.baseChange s).obj (op S)).hasUniversalPoints_algPoints (Y.baseChangeSnd s (op S))
    F).isExtComparisonBijective_of_isPullback
      (Functor.whiskerLeft (ObjectProperty.ι _) (Y.baseChangeAlgPointsIso s S).inv) (𝟙 _)
      (IsPullback.of_vert_isIso ⟨NatTrans.ext (funext fun _ ↦ rfl)⟩)

end BaseChangeComparison

end CategoryTheory.Functor
