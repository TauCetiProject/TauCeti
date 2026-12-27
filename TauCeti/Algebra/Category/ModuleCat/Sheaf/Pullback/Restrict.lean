/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Module
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.FinitePresentationDescent

/-!
# Restriction of sheaves of modules to open subspaces

Let `j : Y ⟶ X` be an open embedding and `R` a sheaf of commutative rings on `X`. The restriction
of `R` to `Y` is `R'(V) = R(j(V))`, and a sheaf of `R`-modules `M` restricts to the sheaf of
`R'`-modules `V ↦ M(j(V))`. This functor is the pullback along the morphism of ringed spaces
`(Y, R') ⟶ (X, R)`. It is also a right adjoint, so this pullback is exact.

Restriction preserves modules of finite presentation, and a module is of finite presentation as
soon as its restrictions to the members of an open cover are. A module of finite type is locally a
quotient of a finite free one. These facts allow local questions about such modules to be treated on
open subspaces, which are again ringed spaces, rather than on slice sites.

## Main declarations

* `TauCeti.SheafOfModules.restrictFunctor`: restriction of sheaves of modules.
* `TauCeti.SheafOfModules.restrictFunctorIsoPullback`: restriction is the pullback along
  `TauCeti.SheafOfModules.toRestrict`.
* `TauCeti.SheafOfModules.overEquiv`, `TauCeti.SheafOfModules.overFunctorEquiv`: modules on the
  slice site of an open `U` are modules on the open subspace `U`, compatibly with restriction.
* `SheafOfModules.isFinitePresentation_of_restrictFunctor`: finite presentation is local.
* `SheafOfModules.exists_epi_free_restrictFunctor`: a module of finite type is locally a quotient of
  a finite free module.

The construction of the adjunction follows Mathlib's `AlgebraicGeometry.Scheme.Modules.restrict`,
which treats open immersions of schemes.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace TauCeti.SheafOfModules

open _root_.SheafOfModules

variable {X Y : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
  {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)

/-- The morphism from `R` to the direct image of its restriction along the open embedding `j`, given
over `V` by the restriction map `R(V) ⟶ R(j(j⁻¹ V))`. -/
def toRestrict : ringCatSheaf R ⟶ ((Opens.map j).sheafPushforwardContinuous
    RingCat.{u} (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj
      (ringCatSheaf ((hj.sheafPullback CommRingCat).obj R)) where
  hom :=
    { app V := (ringCatSheaf R).obj.map (hj.isOpenMap.adjunction.counit.app V.unop).op
      naturality V W f := by
        refine ((ringCatSheaf R).obj.map_comp _ _).symm.trans
          (Eq.trans ?_ ((ringCatSheaf R).obj.map_comp _ _))
        exact congrArg (ringCatSheaf R).obj.map (Subsingleton.elim _ _) }

@[simp]
lemma toRestrict_hom_app (V : (Opens X)ᵒᵖ) : (toRestrict R hj).hom.app V =
    (ringCatSheaf R).obj.map (hj.isOpenMap.adjunction.counit.app V.unop).op :=
  (rfl)

-- The body is exposed because the statement of `restrictFunctor_map_val_app` only typechecks when
-- the values of `restrictFunctor` on objects unfold.
/-- Restriction of sheaves of modules along an open embedding `j : Y ⟶ X`. The sections of the
restriction of `M` over `V` are the sections of `M` over `j(V)`. -/
@[expose] def restrictFunctor : SheafOfModules.{u} (ringCatSheaf R) ⥤
    SheafOfModules.{u} (ringCatSheaf ((hj.sheafPullback CommRingCat).obj R)) :=
  haveI := hj.functor_isContinuous
  pushforward (F := hj.functor) (𝟙 _)

@[simp]
lemma restrictFunctor_obj_val_presheaf (M : SheafOfModules.{u} (ringCatSheaf R)) :
    ((restrictFunctor R hj).obj M).val.presheaf = hj.functor.op ⋙ M.val.presheaf :=
  (rfl)

@[simp]
lemma restrictFunctor_map_val_app {M N : SheafOfModules.{u} (ringCatSheaf R)} (f : M ⟶ N)
    (V : (Opens Y)ᵒᵖ) :
    ((restrictFunctor R hj).map f).val.app V = f.val.app (hj.functor.op.obj V) :=
  (rfl)

/-- Restriction along an open embedding is left adjoint to the direct image. -/
def restrictAdjunction : restrictFunctor R hj ⊣ pushforward (toRestrict R hj) :=
  haveI := hj.functor_isContinuous
  pushforwardPushforwardAdj hj.isOpenMap.adjunction _ _
    (by ext : 3; rfl)
    (by
      ext V : 3
      refine ((ringCatSheaf R).obj.map_comp _ _).symm.trans
        (.trans ?_ ((ringCatSheaf R).obj.map_id _))
      exact congrArg (ringCatSheaf R).obj.map (Subsingleton.elim _ _))

/-- The unit of `restrictAdjunction` is the restriction map `M(V) ⟶ M(j(j⁻¹ V))`. -/
lemma restrictAdjunction_unit_app_val_app (M : SheafOfModules.{u} (ringCatSheaf R))
    (V : (Opens X)ᵒᵖ) (m : M.val.obj V) : ((restrictAdjunction R hj).unit.app M).val.app V m =
      M.val.map (hj.isOpenMap.adjunction.counit.app V.unop).op m :=
  (rfl)

/-- The counit of `restrictAdjunction` is the restriction map `N(j⁻¹(j(V))) ⟶ N(V)`. -/
lemma restrictAdjunction_counit_app_val_app
    (N : SheafOfModules.{u} (ringCatSheaf ((hj.sheafPullback CommRingCat).obj R)))
    (V : (Opens Y)ᵒᵖ) (n : N.val.obj (op ((Opens.map j).obj (hj.functor.obj V.unop)))) :
    ((restrictAdjunction R hj).counit.app N).val.app V n =
      N.val.map (hj.isOpenMap.adjunction.unit.app V.unop).op n :=
  (rfl)

/-- Restriction along an open embedding is the pullback of sheaves of modules. -/
def restrictFunctorIsoPullback : restrictFunctor R hj ≅ pullback (toRestrict R hj) :=
  (restrictAdjunction R hj).leftAdjointUniq (pullbackPushforwardAdjunction _)

/-- The isomorphism `restrictFunctorIsoPullback` is compatible with the adjunctions of restriction
and pullback with the direct image. -/
@[reassoc (attr := simp)]
lemma restrictAdjunction_unit_comp_restrictFunctorIsoPullback_hom
    (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (restrictAdjunction R hj).unit.app M ≫
        (pushforward (toRestrict R hj)).map ((restrictFunctorIsoPullback R hj).hom.app M) =
      (pullbackPushforwardAdjunction (toRestrict R hj)).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ _

instance isRightAdjoint_restrictFunctor : (restrictFunctor R hj).IsRightAdjoint :=
  haveI := hj.functor_isContinuous
  inferInstanceAs (pushforward (F := hj.functor) (𝟙 _)).IsRightAdjoint

/-- Pullback to an open subspace is exact. -/
instance preservesFiniteLimits_pullback_toRestrict :
    PreservesFiniteLimits (pullback (toRestrict R hj)) :=
  preservesFiniteLimits_of_natIso (restrictFunctorIsoPullback R hj)

-- The body is exposed because the statements of the lemmas on sections below only typecheck when
-- the values of `overEquiv` on objects unfold.
/-- Sheaves of modules on the slice site of an open `U` are equivalent to sheaves of modules on the
open subspace `U`, over the restriction of `R`. This is Mathlib's
`TopologicalSpace.Opens.sheafOfModulesEquivOver`. Its sheaf of rings `U.sheafRestrict.obj R` is by
definition the restriction of `R` along the inclusion of `U`: both have the sections `R(j(V))`. -/
@[expose] def overEquiv (U : Opens X) : SheafOfModules.{u} ((ringCatSheaf R).over U) ≌
    SheafOfModules.{u} (ringCatSheaf ((U.isOpenEmbedding.sheafPullback CommRingCat).obj R)) :=
  U.sheafOfModulesEquivOver (ringCatSheaf R)

/-- The equivalence `overEquiv` sends the structure sheaf to the structure sheaf. -/
def overEquivUnit (U : Opens X) : (overEquiv R U).functor.obj (unit _) ≅ unit _ :=
  U.sheafOfModulesEquivOverUnit (ringCatSheaf R)

@[simp]
lemma overEquivUnit_hom_val_app (U : Opens X) (V : (Opens U)ᵒᵖ)
    (r : ((overEquiv R U).functor.obj (unit _)).val.obj V) :
    (overEquivUnit R U).hom.val.app V r = r :=
  (rfl)

@[simp]
lemma overEquivUnit_inv_val_app (U : Opens X) (V : (Opens U)ᵒᵖ)
    (r : (unit (ringCatSheaf ((U.isOpenEmbedding.sheafPullback CommRingCat).obj R))).val.obj V) :
    (overEquivUnit R U).inv.val.app V r = r :=
  (rfl)

/-- Up to the equivalence `overEquiv`, restriction to the slice site of `U` is restriction to the
open subspace `U`. -/
def overFunctorEquiv (U : Opens X) :
    overFunctor (ringCatSheaf R) U ⋙ (overEquiv R U).functor ≅
      restrictFunctor R U.isOpenEmbedding :=
  -- both functors are by definition the pushforward along `V ↦ j(V)`
  Iso.refl _

@[simp]
lemma overFunctorEquiv_hom_app_val_app (U : Opens X) (M : SheafOfModules.{u} (ringCatSheaf R))
    (V : (Opens U)ᵒᵖ) (m : ((overEquiv R U).functor.obj (M.over U)).val.obj V) :
    ((overFunctorEquiv R U).hom.app M).val.app V m = m :=
  (rfl)

@[simp]
lemma overFunctorEquiv_inv_app_val_app (U : Opens X) (M : SheafOfModules.{u} (ringCatSheaf R))
    (V : (Opens U)ᵒᵖ) (m : ((restrictFunctor R U.isOpenEmbedding).obj M).val.obj V) :
    ((overFunctorEquiv R U).inv.app M).val.app V m = m :=
  (rfl)

/-- The restriction of a module of finite presentation is of finite presentation. -/
instance isFinitePresentation_restrictFunctor_obj (M : SheafOfModules.{u} (ringCatSheaf R))
    [M.IsFinitePresentation] : ((restrictFunctor R hj).obj M).IsFinitePresentation := by
  have := hj.functor_isContinuous
  have : hj.functor.IsLeftAdjoint := hj.isOpenMap.adjunction.isLeftAdjoint
  have : hj.functor.IsCocontinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
    (hj.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving _ _).2 (coverPreserving_opens_map j)
  have : Mono j := (TopCat.mono_iff_injective j).2 hj.injective
  have : PreservesLimitsOfShape WalkingCospan hj.functor := inferInstance
  have : hj.functor.PreservesOneHypercovers (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X) :=
    Functor.PreservesOneHypercovers.of_coverPreserving hj.isOpenMap.coverPreserving
  exact isFinitePresentation_pushforward_of_isLeftAdjoint hj.functor (𝟙 _) (Iso.refl _)

/-- A module whose restriction to the open subspace `U` is of finite presentation is of finite
presentation on the slice site of `U`. -/
lemma isFinitePresentation_over_of_restrictFunctor (U : Opens X)
    (M : SheafOfModules.{u} (ringCatSheaf R))
    [hM : ((restrictFunctor R U.isOpenEmbedding).obj M).IsFinitePresentation] :
    (M.over U).IsFinitePresentation := by
  let G := U.overEquivalence.functor
  have : G.PreservesOneHypercovers ((Opens.grothendieckTopology X).over U)
      (Opens.grothendieckTopology U) :=
    Functor.PreservesOneHypercovers.of_coverPreserving (.of_isContinuous G _ _)
  -- the inverse of `overEquiv` is by definition the pushforward along `G`
  have : ((overEquiv R U).inverse.obj
      ((restrictFunctor R U.isOpenEmbedding).obj M)).IsFinitePresentation :=
    isFinitePresentation_pushforward_of_isLeftAdjoint G
      (U.sheafRestrictSheafEquivOver.app (ringCatSheaf R)).inv
      (U.sheafOfModulesEquivOverInverseUnit (ringCatSheaf R)) (hφ := Iso.isIso_inv _)
      (M := (restrictFunctor R U.isOpenEmbedding).obj M) (hM := hM)
  exact (isFinitePresentation ((ringCatSheaf R).over U)).prop_of_iso
    ((overEquiv R U).inverse.mapIso ((overFunctorEquiv R U).app M).symm ≪≫
      ((overEquiv R U).unitIso.app (M.over U)).symm) this

variable {R} in
/-- A module is of finite presentation if every point has an open neighbourhood `U` such that the
restriction of the module to `U` is of finite presentation. -/
theorem _root_.SheafOfModules.isFinitePresentation_of_restrictFunctor
    (M : SheafOfModules.{u} (ringCatSheaf R))
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      ((restrictFunctor R U.isOpenEmbedding).obj M).IsFinitePresentation) :
    M.IsFinitePresentation := by
  choose U hxU hU using h
  have (x : X) := isFinitePresentation_over_of_restrictFunctor R (U x) M
  exact .of_coversTop M U ((Opens.coversTop_iff _ U).2 (.mk (top_le_iff.1 fun x _ ↦
    Opens.mem_iSup.2 ⟨x, hxU x⟩)))

variable {R} in
/-- A module of finite type is, on a neighbourhood of every point, a quotient of a finite free
module. -/
theorem _root_.SheafOfModules.exists_epi_free_restrictFunctor
    (M : SheafOfModules.{u} (ringCatSheaf R)) [M.IsFiniteType] (x : X) :
    ∃ (U : Opens X) (_ : x ∈ U) (I : Type u) (_ : Finite I)
      (p : free I ⟶ (restrictFunctor R U.isOpenEmbedding).obj M), Epi p := by
  obtain ⟨q, hq⟩ := IsFiniteType.exists_localGeneratorsData M
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff _ q.X).1 q.coversTop).exists_mem x
  let σ := (q.generators i).map (overEquiv R (q.X i)).functor (overEquivUnit R (q.X i)).symm
  have := hq.isFiniteType i
  have := σ.epi
  exact ⟨q.X i, hi, σ.I, inferInstance,
    σ.π ≫ ((overFunctorEquiv R (q.X i)).app M).hom, epi_comp _ _⟩

end TauCeti.SheafOfModules
