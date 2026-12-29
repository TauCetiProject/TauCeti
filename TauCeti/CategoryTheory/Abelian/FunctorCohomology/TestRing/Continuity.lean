/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.AdjoinFinset
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.BaseChange.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Continuity
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TestRing

import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.Algebra.Category.Ring.TestRing.Envelope
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense
import TauCeti.CategoryTheory.Comma.Arrow.FunctorCategory
import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic

/-!
# Functors on rings over which cohomology is continuous

Let `Λ` be an abelian group and `Y : CommRingCat ⥤ Type` a functor on rings. The cohomology
`Hⁿ_Λ` (`TauCeti.TestRingCat.cohomology`) is *continuous over `Y`* if, for every small cofiltered
system of functors `D_j` with compatible affine maps `D_j ⟶ Y` and every limit `L` of the system,
`Hⁿ_Λ(L) = colim_j Hⁿ_Λ(D_j)` for all `n`. Affine maps are the maps relatively representable with
respect to `uliftCoyoneda`, as in `TauCeti.AlgebraicGeometry.FunctorOfPoints.BaseChange.Basic`.

If cohomology is continuous over `Y`, it is continuous over every functor affine over `Y`, and the
definition applies to the base changes `Y_S` of a functor `Y` over a ring `R` along `R`-algebras
`S`, whose projections to `Y` are affine: `Hⁿ_Λ(Y_S) = colim_j Hⁿ_Λ(Y_{S_j})` for a filtered colimit
`S = colim_j S_j`. In particular the cohomology of `Y_T`, for an `S`-algebra `T`, is the colimit of
the cohomology of the `Y_{S[s]}` over the finite subsets `s` of `T`. It also applies to
intersections of filtered decreasing families of subfunctors with affine inclusions.

The main theorem is that cohomology is continuous over `Y` as soon as there is an affine map
`q : Hom(T, -) ⟶ Y` with dense image.

## Main definitions

* `TauCeti.TestRingCat.IsCohomologyContinuous Λ Y`: `Λ`-cohomology is continuous over `Y`.

## Main results

* `TauCeti.TestRingCat.IsCohomologyContinuous.of_relativelyRepresentable`: continuity over `Y`
  gives continuity over every functor affine over `Y`.
* `TauCeti.TestRingCat.IsCohomologyContinuous.nonempty_isColimit_baseChange`: base change of `Y`
  along a filtered colimit of `R`-algebras.
* `TauCeti.TestRingCat.IsCohomologyContinuous.nonempty_isColimit_adjoinFinset`: base change of `Y`
  to an algebra, as the colimit over its finitely generated subalgebras.
* `TauCeti.TestRingCat.IsCohomologyContinuous.nonempty_isColimit_antitone`: intersections of
  decreasing families of subfunctors.
* `TauCeti.TestRingCat.forall_isCohomContinuousUpTo_iff_isColimit_cohomologyFunctor`: the colimit
  statement for a cone, in terms of `CategoryTheory.IsCohomContinuousUpTo` at every level.
* `TauCeti.TestRingCat.IsCohomologyContinuous.of_hasDenseImage`: continuity over a functor with an
  affine map `Hom(T, -) ⟶ Y` with dense image.

## Implementation notes

The proof of the main theorem is by descent of continuity
(`CategoryTheory.IsCohomContinuousUpTo.of_cech`), by induction on the level. Pulling the system
`D_j` back along `q` gives `Hom(B_j, -)` for a system of rings `B_j`, and mapping all `B_j` and
`colim_j B_j` functorially to test rings `E(B_j)` through which their maps to test rings factor
gives covers `Hom(E(B_j), -) ⟶ D_j`. Along the source of these covers continuity is the case of a
filtered colimit of test rings, and their fibre powers are affine over `Y`.

A system over `Y` is a functor `D : Jᵒᵖ ⥤ (CommRingCat ⥤ Type)`, for `J` filtered, with a natural
transformation to the constant functor at `Y`. The index category `J` is small relative to the
rings. The colimit statements are read off on classes with
`TauCeti.AddCommGrpCat.nonempty_isColimit_iff`, or, for the cocones of the definition, with
`TauCeti.TestRingCat.nonempty_isColimit_cohomologyFunctor_mapCocone_iff`. In the main theorem `Λ`
lives in a universe containing `TestRingCat`, as in the results on dense subfunctors that it uses.

## Provenance

Adapted from `New.Variety.IsCohomContinuous`, `New.Variety.IsCohomContinuous.of_isRelAffine`,
`New.Variety.IsCohomContinuous.isFilteredColimit_adjoin`,
`New.Variety.IsCohomContinuous.isFilteredColimit_antitoneFamily` and
`New.Variety.IsCohomContinuous.of_hasCohomDenseImage` in
`src/Lib/Cohomology/Etale/FilteredLimits.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), restated with Mathlib's limits, colimits and relatively
representable morphisms.
-/

public section

universe t w u

open CategoryTheory Limits Opposite Abelian
open TauCeti.CategoryTheory.Limits

namespace TauCeti.TestRingCat

/-! ### Continuity over a functor on rings -/

section Continuous

variable (Λ : Type w) [AddCommGroup Λ] [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max w u})]

/-- `Λ`-cohomology is *continuous over* the functor on rings `Y` if for every small cofiltered
system of functors `D j`, with compatible affine maps `D j ⟶ Y`, and every limit cone `c` of it,
`Hⁿ_Λ(c.pt)` is the colimit of the `Hⁿ_Λ(D j)` for all `n`. -/
def IsCohomologyContinuous (Y : CommRingCat.{u} ⥤ Type (max w u)) : Prop :=
  ∀ ⦃J : Type u⦄ [SmallCategory J] [IsFiltered J] ⦃D : Jᵒᵖ ⥤ CommRingCat.{u} ⥤ Type (max w u)⦄
    (π : D ⟶ (Functor.const _).obj Y),
    (∀ j, uliftCoyoneda.{w}.relativelyRepresentable (π.app j)) →
    ∀ ⦃c : Cone D⦄, IsLimit c → ∀ n,
      Nonempty (IsColimit ((cohomologyFunctor.{t} Λ n).mapCocone (coconeRightOpOfCone c)))

/-- Unfolding `TauCeti.TestRingCat.IsCohomologyContinuous`. In terms of classes, the colimit
statement is `TauCeti.TestRingCat.nonempty_isColimit_cohomologyFunctor_mapCocone_iff`. -/
theorem isCohomologyContinuous_iff (Y : CommRingCat.{u} ⥤ Type (max w u)) :
    IsCohomologyContinuous.{t} Λ Y ↔
      ∀ ⦃J : Type u⦄ [SmallCategory J] [IsFiltered J]
        ⦃D : Jᵒᵖ ⥤ CommRingCat.{u} ⥤ Type (max w u)⦄ (π : D ⟶ (Functor.const _).obj Y),
        (∀ j, uliftCoyoneda.{w}.relativelyRepresentable (π.app j)) →
        ∀ ⦃c : Cone D⦄, IsLimit c → ∀ n,
          Nonempty (IsColimit ((cohomologyFunctor.{t} Λ n).mapCocone (coconeRightOpOfCone c))) :=
  Iff.rfl

variable {Λ} {X Y : CommRingCat.{u} ⥤ Type (max w u)}

/-- If `Λ`-cohomology is continuous over `Y` and `q : X ⟶ Y` is affine, then `Λ`-cohomology is
continuous over `X`. -/
theorem IsCohomologyContinuous.of_relativelyRepresentable (hY : IsCohomologyContinuous.{t} Λ Y)
    {q : X ⟶ Y} (hq : uliftCoyoneda.{w}.relativelyRepresentable q) :
    IsCohomologyContinuous.{t} Λ X := fun _ _ _ _ π hπ _ hc n ↦
  -- by definition, the components of the composed map of systems are the maps `π.app j ≫ q`
  hY (π ≫ (Functor.const _).map q) (fun j ↦ MorphismProperty.comp_mem _ _ _ (hπ j) hq) hc n

/-- Let `Λ`-cohomology be continuous over `Y`, a functor over `Hom(R, -)`. Then
`Hⁿ_Λ(Y_S) = colim_j Hⁿ_Λ(Y_{S_j})` for every filtered colimit `S = colim_j S_j` of `R`-algebras. -/
theorem IsCohomologyContinuous.nonempty_isColimit_baseChange
    (hY : IsCohomologyContinuous.{t} Λ Y) {R : CommRingCat.{u}}
    (s : Y ⟶ uliftCoyoneda.{w}.obj (op R)) {J : Type u} [SmallCategory J] [IsFiltered J]
    {L : J ⥤ Under R} {c : Cocone L} (hc : IsColimit c) (n : ℕ) :
    Nonempty (IsColimit (((Y.baseChange s).rightOp ⋙ cohomologyFunctor.{t} Λ n).mapCocone c)) := by
  have := IsFiltered.isConnected J
  -- by definition, `(L.op ⋙ Y.baseChange s).rightOp` is `L ⋙ (Y.baseChange s).rightOp`, and the
  -- cocone over it given by the limit cone `(Y.baseChange s).mapCone c.op` is the image of `c`
  exact hY (D := L.op ⋙ Y.baseChange s) { app j := Y.baseChangeFst s (op (L.obj j.unop)) }
    (fun _ ↦ Y.relativelyRepresentable_baseChangeFst s _)
    (isLimitOfPreserves (Y.baseChange s) hc.op) n

/-- Let `Λ`-cohomology be continuous over `Y`, a functor over `Hom(R, -)`, and let `a : R ⟶ S` be a
map of rings and `T` an `S`-algebra. Then `Hⁿ_Λ(Y_T)` is the colimit of the `Hⁿ_Λ(Y_{S[s]})` over
the finite subsets `s` of `T`, where `S[s]` is the `S`-subalgebra of `T` generated by `s`. -/
theorem IsCohomologyContinuous.nonempty_isColimit_adjoinFinset
    (hY : IsCohomologyContinuous.{t} Λ Y) {R : CommRingCat.{u}}
    (s : Y ⟶ uliftCoyoneda.{w}.obj (op R)) (S T : Type u) [CommRing S] [CommRing T] [Algebra S T]
    (a : R ⟶ .of S) (n : ℕ) :
    Nonempty (IsColimit (((Y.baseChange s).rightOp ⋙ cohomologyFunctor.{t} Λ n).mapCocone
      (CommRingCat.adjoinFinsetUnderCocone S T a))) :=
  hY.nonempty_isColimit_baseChange s (CommRingCat.isColimitAdjoinFinsetUnderCocone S T a) n

/-- Let `Λ`-cohomology be continuous over `Y`, and let `V` be a decreasing family of subfunctors of
`Y`. For a filtered system of indices `D j`, such that the inclusions of the `V (D j)` are affine,
with an upper bound `m` such that `V m` contains the intersection of the `V (D j)`, `Hⁿ_Λ(V m)` is
the colimit of the `Hⁿ_Λ(V (D j))`. -/
theorem IsCohomologyContinuous.nonempty_isColimit_antitone
    (hY : IsCohomologyContinuous.{t} Λ Y) {α : Type*} [Preorder α] {V : α → Subfunctor Y}
    (hV : Antitone V) {J : Type u} [SmallCategory J] [IsFiltered J] {D : J ⥤ α}
    (hVι : ∀ j, uliftCoyoneda.{w}.relativelyRepresentable (V (D.obj j)).ι) (m : Cocone D)
    (hm : ⨅ j, V (D.obj j) ≤ V m.pt) (n : ℕ) :
    Nonempty (IsColimit ((cohomologyFunctorOfAntitone.{t} Λ hV n).mapCocone m)) := by
  have := IsFiltered.isConnected J
  -- by definition, `cohomologyFunctorOfAntitone Λ hV n` is the composite of
  -- `hV.subfunctorDiagram.rightOp` and `cohomologyFunctor Λ n`, so its value on the cocone `m` is
  -- the cocone given by the limit cone `hV.subfunctorDiagram.mapCone m.op`; the maps to `Y` are the
  -- inclusions of the `V (D j)`
  exact hY (Functor.whiskerLeft D.op hV.subfunctorDiagramι)
    (fun j ↦ hVι j.unop) (hV.isLimitMapConeSubfunctorDiagram m hm) n

end Continuous

/-! ### Continuity at every level -/

section Levels

variable (Λ : Type w) [AddCommGroup Λ] [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max w u})]

/-- Continuity at every level along the restriction of a cone `c` to test rings says that
`Hⁿ_Λ(c.pt)` is the colimit of the `Hⁿ_Λ(D j)` for all `n`. -/
theorem forall_isCohomContinuousUpTo_iff_isColimit_cohomologyFunctor {J : Type t}
    [SmallCategory J] {D : Jᵒᵖ ⥤ CommRingCat.{u} ⥤ Type (max w u)} (c : Cone D) :
    (∀ r, IsCohomContinuousUpTo.{t} (locallyConstant Λ)
      (((Functor.whiskeringLeft _ _ _).obj CommRingCat.isTestRing.ι).mapCone c) r) ↔
    ∀ n, Nonempty (IsColimit
      ((cohomologyFunctor.{t} Λ n).mapCocone (coconeRightOpOfCone c))) := by
  simp only [isCohomContinuousUpTo_iff]
  -- `cohomologyFunctor Λ n` is by definition restriction to test rings, then `ℤ[-]`, then
  -- `(extFunctor n).flip.obj (locallyConstant Λ)`, and `extCocone` is the image of a cone under the
  -- last functor; so the cocone on the right is `extCocone` of the image of `c` under the first two
  exact forall_isExtContinuousUpTo_iff _

end Levels

/-! ### Covers of a system affine over `Y` -/

/-- The composites of `B j ⟶ E (B j)` and of `B j ⟶ colimit B ⟶ E (colimit B)` with a map
`E (colimit B) ⟶ A` agree. -/
private theorem app_comp_colimit_post {J : Type*} [Category* J] (B : J ⥤ CommRingCat.{u})
    {E : CommRingCat.{u} ⥤ TestRingCat.{u}} [HasColimit B] [HasColimit (B ⋙ E)]
    (θ : 𝟭 _ ⟶ E ⋙ CommRingCat.isTestRing.ι) (j : J) {A : TestRingCat.{u}}
    (ψ : E.obj (colimit B) ⟶ A) :
    θ.app (B.obj j) ≫ (colimit.ι (B ⋙ E) j).hom ≫ (colimit.post B E ≫ ψ).hom =
      colimit.ι B j ≫ θ.app (colimit B) ≫ ψ.hom := by
  -- the functor `E ⋙ CommRingCat.isTestRing.ι` maps `f` to `(E.map f).hom` by definition
  have h : θ.app (B.obj j) ≫ (E.map (colimit.ι B j)).hom = colimit.ι B j ≫ θ.app (colimit B) :=
    (θ.naturality (colimit.ι B j)).symm
  rw [← ObjectProperty.FullSubcategory.comp_hom, colimit.ι_post_assoc,
    ObjectProperty.FullSubcategory.comp_hom, reassoc_of% h]

/-- Let `q : Hom(T, -) ⟶ Y` be affine and `D` a filtered system of functors affine over `Y`, with
limit cone `c`. There are a filtered system `L` of test rings with colimit `k`, affine maps
`p j : Hom(L j, -) ⟶ D j` and a compatible map `φ : Hom(k, -) ⟶ c.pt` between the limits, whose
images contain all points over test rings that lie over the image of `q`. -/
private theorem exists_covers {Y : CommRingCat.{u} ⥤ Type (max w u)} {T : CommRingCat.{u}}
    {q : uliftCoyoneda.{w}.obj (op T) ⟶ Y} (hq : uliftCoyoneda.{w}.relativelyRepresentable q)
    {J : Type*} [Category* J] [IsFiltered J] [Small.{u} J] [HasColimitsOfShape J CommRingCat.{u}]
    [PreservesColimitsOfShape J (forget CommRingCat.{u})] [HasLimitsOfShape Jᵒᵖ (Type (max w u))]
    {D : Jᵒᵖ ⥤ CommRingCat.{u} ⥤ Type (max w u)} (π : D ⟶ (Functor.const _).obj Y)
    (hπ : ∀ j, uliftCoyoneda.{w}.relativelyRepresentable (π.app j)) {c : Cone D}
    (hc : IsLimit c) :
    ∃ (L : J ⥤ TestRingCat.{u}) (k : Cocone L)
      (_ : IsColimit (CommRingCat.isTestRing.ι.mapCocone k))
      (p : (L ⋙ CommRingCat.isTestRing.ι).op ⋙ uliftCoyoneda.{w} ⟶ D)
      (φ : uliftCoyoneda.{w}.obj (op k.pt.obj) ⟶ c.pt),
      (∀ j, φ ≫ c.π.app j =
        (uliftCoyoneda.{w}.mapCone (CommRingCat.isTestRing.ι.mapCocone k).op).π.app j ≫ p.app j) ∧
      (∀ j, uliftCoyoneda.{w}.relativelyRepresentable (p.app j)) ∧
      (∀ (j : Jᵒᵖ) (A : TestRingCat.{u}) (x : ULift.{w} (T ⟶ A.obj)) (d : (D.obj j).obj A.obj),
        q.app A.obj x = (π.app j).app A.obj d → ∃ z, (p.app j).app A.obj z = d) ∧
      ∀ (j : Jᵒᵖ) (A : TestRingCat.{u}) (x : ULift.{w} (T ⟶ A.obj)) (d : c.pt.obj A.obj),
        q.app A.obj x = (c.π.app j ≫ π.app j).app A.obj d → ∃ z, φ.app A.obj z = d := by
  obtain ⟨B', r, s, hs⟩ :=
    Functor.relativelyRepresentable.exists_isPullback_of_natTrans_const π hπ q
  -- by definition, `B'` is `B.op`, and `r` consists of the opposites of maps from `T` to the `B j`
  let B := B'.unop
  -- test rings through which all maps from the `B j` and from their colimit to test rings factor
  obtain ⟨E, θ, hθ⟩ := exists_natTrans_testRing_and_factors
    (Sum.elim B.obj fun _ : Unit ↦ colimit B)
  let p : ((B ⋙ E) ⋙ CommRingCat.isTestRing.ι).op ⋙ uliftCoyoneda.{w} ⟶ D :=
    Functor.whiskerRight (NatTrans.op (B.whiskerLeft θ)) uliftCoyoneda.{w} ≫ s
  let k : Cocone (B ⋙ E) := colimit.cocone (B ⋙ E)
  let cE := uliftCoyoneda.{w}.mapCone (CommRingCat.isTestRing.ι.mapCocone k).op
  -- by definition of `p` and `cE`, as `uliftCoyoneda` maps `f` to precomposition with `f`
  have hp_app (j : J) (A : CommRingCat.{u}) (f : (E.obj (B.obj j)).obj ⟶ A) :
      (p.app (op j)).app A ⟨f⟩ = (s.app (op j)).app A ⟨θ.app (B.obj j) ≫ f⟩ := rfl
  have hcE_app (j : J) (A : CommRingCat.{u}) (f : (colimit (B ⋙ E)).obj ⟶ A) :
      (cE.π.app (op j)).app A ⟨f⟩ = ⟨(colimit.ι (B ⋙ E) j).hom ≫ f⟩ := rfl
  let φ : cE.pt ⟶ c.pt := hc.lift ((Cone.postcompose p).obj cE)
  -- by definition, the legs of `(Cone.postcompose p).obj cE` are the maps `cE.π.app j ≫ p.app j`
  have hφ (j : Jᵒᵖ) : φ ≫ c.π.app j = cE.π.app j ≫ p.app j := hc.fac _ j
  refine ⟨B ⋙ E, k, isColimitOfPreserves _ (colimit.isColimit (B ⋙ E)), p, φ, hφ, fun j ↦ ?_,
    fun ⟨j⟩ A x d h ↦ ?_, fun j₀ A x d h ↦ ?_⟩
  · -- by definition, `p.app j` is the composite of `uliftCoyoneda.map (θ.app _).op` and `s.app j`
    exact MorphismProperty.comp_mem _ _ _ (Functor.relativelyRepresentable.map _ _)
      (MorphismProperty.of_isPullback (hs j) hq)
  · -- the values at `A` of the pull-back square `hs j` form a pull-back square
    obtain ⟨g, -, hg⟩ :=
      Types.exists_of_isPullback ((hs (op j)).map ((evaluation _ _).obj A.obj)) x d h
    obtain ⟨ψ, hψ⟩ : ∃ ψ : E.obj (B.obj j) ⟶ A, θ.app (B.obj j) ≫ ψ.hom = g.down :=
      hθ (.inl j) A g.down
    refine ⟨ULift.up ψ.hom, (hp_app j A.obj ψ.hom).trans ?_⟩
    rw [hψ]
    exact hg
  · have := IsFiltered.isConnected J
    -- the maps `c.pt ⟶ D j ⟶ Y` agree, the index category being connected
    have hd (j : Jᵒᵖ) : q.app A.obj x = (π.app j).app A.obj ((c.π.app j).app A.obj d) := by
      have hj : c.π.app j₀ ≫ π.app j₀ = c.π.app j ≫ π.app j :=
        nat_trans_from_is_connected (c.π ≫ π) j₀ j
      rw [h, hj, NatTrans.comp_app, types_comp_apply]
    obtain ⟨φ', hφ'⟩ := (colimit.isColimit B).exists_hom_app_eq_of_isPullback
      (ρ := NatTrans.unop r) (s := s) hs c x d hd
    obtain ⟨ψ, hψ⟩ : ∃ ψ : E.obj (colimit B) ⟶ A, θ.app (colimit B) ≫ ψ.hom = φ' :=
      hθ (.inr ()) A φ'
    refine ⟨ULift.up (colimit.post B E ≫ ψ).hom, Concrete.isLimit_ext _
      (isLimitOfPreserves ((evaluation _ _).obj A.obj) hc) _ _ fun ⟨j⟩ ↦ ?_⟩
    -- the legs of the image of `c` under evaluation at `A` are the maps `(c.π.app _).app A`
    change (c.π.app (op j)).app A.obj (φ.app A.obj _) = (c.π.app (op j)).app A.obj d
    rw [← types_comp_apply (φ.app A.obj), ← NatTrans.comp_app, hφ, NatTrans.comp_app,
      types_comp_apply, hcE_app, hp_app, app_comp_colimit_post, hψ]
    exact hφ' j

/-! ### Continuity over a functor with an affine dense cover -/

section Dense

variable (Λ : Type (max (u + 1) w)) [AddCommGroup Λ]
  [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max (u + 1) w})]

/-- If `q : T ⟶ Y` has dense image and the image of `p : E ⟶ D` contains all points of `D` over test
rings that lie over the image of `q`, then `p` is a cover on test rings. -/
private theorem isCoverFor_whiskerLeft_of_exists {T Y E D : CommRingCat.{u} ⥤ Type (max (u + 1) w)}
    {q : T ⟶ Y} (hq : HasDenseImage.{t} Λ q) (π : D ⟶ Y) (p : E ⟶ D)
    (h : ∀ (A : TestRingCat.{u}) (x : T.obj A.obj) (d : D.obj A.obj),
      q.app A.obj x = π.app A.obj d → ∃ z, p.app A.obj z = d) :
    IsCoverFor.{t} (locallyConstant Λ) (CommRingCat.isTestRing.ι.whiskerLeft p) :=
  (isCoverFor_iff _).2 (((hasDenseImage_iff Λ q).1 hq).of_preimage_le
    (CommRingCat.isTestRing.ι.whiskerLeft π) (by
      -- by definition, a point of the range is a value of the map, and the value at `A` of the
      -- restriction of a map to test rings is its value at `A.obj`
      rintro A d ⟨x, hx⟩
      exact h A x d hx)).isExtEquivFor

/-- The main theorem for each level `r`, and for index categories in the universe of the Ext
groups. -/
private theorem isCohomContinuousUpTo_of_hasDenseImage
    {Y : CommRingCat.{u} ⥤ Type (max (u + 1) w)} {T : CommRingCat.{u}}
    {q : uliftCoyoneda.{max (u + 1) w}.obj (op T) ⟶ Y}
    (hq : uliftCoyoneda.{max (u + 1) w}.relativelyRepresentable q)
    (hd : HasDenseImage.{t} Λ q) {J : Type t} [SmallCategory J] [IsFiltered J] [Small.{u} J]
    [HasColimitsOfShape J CommRingCat.{u}] [PreservesColimitsOfShape J (forget CommRingCat.{u})]
    [HasLimitsOfShape Jᵒᵖ (Type (max (u + 1) w))] (r : ℕ)
    {D : Jᵒᵖ ⥤ CommRingCat.{u} ⥤ Type (max (u + 1) w)} (π : D ⟶ (Functor.const _).obj Y)
    (hπ : ∀ j, uliftCoyoneda.{max (u + 1) w}.relativelyRepresentable (π.app j))
    {c : Cone D} (hc : IsLimit c) :
    IsCohomContinuousUpTo.{t} (locallyConstant Λ)
      (((Functor.whiskeringLeft _ _ _).obj CommRingCat.isTestRing.ι).mapCone c) r := by
  induction r generalizing D with
  | zero => exact isCohomContinuousUpTo_zero _
  | succ r ih =>
    obtain ⟨L, k, hk, p, φ, hφ, hp, hpD, hφc⟩ := exists_covers.{max (u + 1) w} hq π hπ hc
    let cE := uliftCoyoneda.{max (u + 1) w}.mapCone (CommRingCat.isTestRing.ι.mapCocone k).op
    have hcE : IsLimit cE := isLimitOfPreserves uliftCoyoneda.{max (u + 1) w} hk.op
    obtain ⟨j₀⟩ := IsFiltered.nonempty (C := J)
    -- by definition of `Arrow.leftFunc`, `Arrow.rightFunc` and `Arrow.leftToRight`, the sources of
    -- the arrows of `NatTrans.arrowSystemCone p φ hφ` form the cone `cE`, their targets the cone
    -- `c`, and the arrows are the `p.app j` and `φ`, also after restriction to test rings
    refine IsCohomContinuousUpTo.of_cech
      (((Functor.whiskeringLeft _ _ _).obj CommRingCat.isTestRing.ι).mapCone
        (NatTrans.arrowSystemCone (cE := cE) p φ hφ))
      (fun j ↦ isCoverFor_whiskerLeft_of_exists Λ hd (π.app j) (p.app j) (hpD j))
      (isCoverFor_whiskerLeft_of_exists Λ hd (c.π.app (op j₀) ≫ π.app (op j₀)) φ (hφc _))
      ((forall_isCohomContinuousUpTo_iff_isColimit_cohomologyFunctor Λ cE).2
        (nonempty_isColimit_cohomologyFunctor_uliftCoyoneda Λ hk) _)
      fun m ↦ ?_
    -- the fibre powers of the covers form a system affine over `Y`, and commute with the limit; by
    -- definition, taking fibre powers after restriction to test rings is restricting the system of
    -- fibre powers, as both are composites with `CommRingCat.isTestRing.ι`
    exact ih (D := NatTrans.arrowSystem p ⋙ (Functor.whiskeringRight _ _ _).obj
        (fiberPower Arrow.leftToRight (Fin (m + 2))))
      (Functor.whiskerLeft (NatTrans.arrowSystem p) ((Functor.whiskeringRight _ _ _).map
        (fiberPower.proj Arrow.leftToRight (0 : Fin (m + 2)) ≫ Arrow.leftToRight)) ≫ π)
      (fun j ↦ MorphismProperty.comp_mem _ _ _
        (MorphismProperty.whiskerLeft_fiberPower_proj_comp _ ((NatTrans.arrowSystem p).obj j)
          Arrow.leftToRight (hp j) _) (hπ j))
      (isLimitOfPreserves _ (NatTrans.isLimitArrowSystemCone p hcE hc φ hφ))

/-- If there is an affine map `q : Hom(T, -) ⟶ Y` with dense image, then `Λ`-cohomology is
continuous over `Y`. -/
theorem IsCohomologyContinuous.of_hasDenseImage
    {Y : CommRingCat.{u} ⥤ Type (max (u + 1) w)} {T : CommRingCat.{u}}
    {q : uliftCoyoneda.{max (u + 1) w}.obj (op T) ⟶ Y}
    (hq : uliftCoyoneda.{max (u + 1) w}.relativelyRepresentable q)
    (hd : HasDenseImage.{t} Λ q) : IsCohomologyContinuous.{t} Λ Y := by
  intro J _ _ D π hπ c hc n
  -- replace `J` by an equivalent category in the universe of the Ext groups
  have : Nonempty TestRingCat.{u} :=
    let ⟨E, _⟩ := exists_natTrans_testRing_and_factors fun _ : Empty ↦ T
    ⟨E.obj T⟩
  have := univLE_of_hasExt.{t, max (u + 1) w} TestRingCat.{u}
  have : Small.{t} J := Small.trans_univLE.{max (u + 1) w} J
  have : LocallySmall.{t} J := ⟨fun _ _ ↦ Small.trans_univLE.{max (u + 1) w} _⟩
  let K := ShrinkHoms (Shrink.{t} J)
  let e : J ≌ K := (Shrink.equivalence J).trans (ShrinkHoms.equivalence _)
  have : Small.{u} K := ⟨J, ⟨(equivShrink J).symm⟩⟩
  have : IsFiltered K := IsFiltered.of_equivalence e
  have : HasColimitsOfShape K CommRingCat.{u} := hasColimitsOfShape_of_equivalence e
  have : PreservesColimitsOfShape K (forget CommRingCat.{u}) :=
    preservesColimitsOfShape_of_equiv e _
  have : HasLimitsOfShape Kᵒᵖ (Type (max (u + 1) w)) := hasLimitsOfShape_of_equivalence e.op
  obtain ⟨h⟩ := (forall_isCohomContinuousUpTo_iff_isColimit_cohomologyFunctor Λ
      (c.whisker e.symm.op.functor)).1
    (fun r ↦ isCohomContinuousUpTo_of_hasDenseImage Λ hq hd r
      (Functor.whiskerLeft e.symm.op.functor π) (fun _ ↦ hπ _) (hc.whiskerEquivalence e.symm.op)) n
  -- by definition, the cocone given by the whiskered cone `c.whisker e.symm.op.functor` is the
  -- cocone given by `c`, whiskered with `e.symm.functor`
  exact ⟨IsColimit.ofWhiskerEquivalence e.symm h⟩

end Dense

end TauCeti.TestRingCat
