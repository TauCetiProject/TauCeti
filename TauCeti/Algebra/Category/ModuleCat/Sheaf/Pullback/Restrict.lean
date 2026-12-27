/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.Stalks
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Module
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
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
quotient of a finite free one. The restriction of a coherent sheaf of rings is coherent. These facts
allow local questions about coherent modules to be treated on open subspaces, which are again ringed
spaces, rather than on slice sites.

## Main declarations

* `TauCeti.SheafOfModules.restrictFunctor`: restriction of sheaves of modules.
* `TauCeti.SheafOfModules.restrictFunctorIsoPullback`: restriction is the pullback along
  `TauCeti.SheafOfModules.toRestrict`.
* `TauCeti.SheafOfModules.isFinitePresentation_of_restrictFunctor`: finite presentation is local.
* `TauCeti.SheafOfModules.exists_epi_free_restrictFunctor`: a module of finite type is locally a
  quotient of a finite free module.
* `TauCeti.SheafOfModules.isCoherentRing_sheafPullback`: restrictions of coherent sheaves of rings
  are coherent.

The construction of the adjunction follows Mathlib's `AlgebraicGeometry.Scheme.Modules.restrict`,
which treats open immersions of schemes.
-/

public section

noncomputable section

universe u v₁ v₂ u₁ u₂

open CategoryTheory Limits TopologicalSpace Opposite

namespace SheafOfModules

/-- The pushforward of a module of finite presentation along a left adjoint continuous functor, with
an isomorphism of structure sheaves, is of finite presentation. -/
theorem isFinitePresentation_pushforward_of_isLeftAdjoint {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D} {S : Sheaf K RingCat.{u}}
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{u}]
    (G : D ⥤ C) [G.IsContinuous K J] [G.IsCocontinuous K J]
    (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{u} K J).obj R)
    (η : (pushforward φ).obj (unit R) ≅ unit S) [G.IsLeftAdjoint] [hφ : IsIso φ]
    [hG : ∀ X, Functor.IsContinuous (Over.post (X := X) G) (K.over _) (J.over _)]
    [HasPullbacks C] [HasPullbacks D] {M : SheafOfModules.{u} R} [hM : M.IsFinitePresentation] :
    ((pushforward φ).obj M).IsFinitePresentation := by
  obtain ⟨P, _⟩ := IsFinitePresentation.exists_quasicoherentData M
  have h (X : D) (Y : C) (f : G.obj X ⟶ Y) : PreservesColimitsOfSize.{u, u} <|
      pushforward.{u} (R := R.over Y) (F := Over.post (X := X) G ⋙ Over.map f)
        (((Over.forget X).sheafPushforwardContinuous RingCat.{u} (K.over X) K).map φ) := by
    let G' := Over.post (X := X) G ⋙ Over.map f
    have : G'.IsContinuous (K.over X) (J.over Y) := Functor.isContinuous_comp _ _ _ (J.over _) _
    have : G'.IsCocontinuous (K.over X) (J.over Y) := isCocontinuous_comp _ _ _ (J.over _)
    let a : S.over X ⟶
        (G'.sheafPushforwardContinuous RingCat.{u} (K.over X) (J.over Y)).obj (R.over Y) :=
      ((Over.forget X).sheafPushforwardContinuous RingCat.{u} (K.over X) K).map φ
    have : IsIso a := Functor.map_isIso _ φ
    have : (pushforward.{u} a).IsLeftAdjoint := isLeftAdjoint_pushforward_of_isIso a
    infer_instance
  have : (P.pushforward G φ η h).IsFinitePresentation := ⟨fun i ↦ by
    apply +allowSynthFailures Presentation.isFinite_map⟩
  exact ⟨(P.pushforward G φ η h).shrink, inferInstance⟩

end SheafOfModules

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

lemma toRestrict_hom_app (V : (Opens X)ᵒᵖ) : (toRestrict R hj).hom.app V =
    (ringCatSheaf R).obj.map (hj.isOpenMap.adjunction.counit.app V.unop).op :=
  (rfl)

/-- Restriction of sheaves of modules along an open embedding `j : Y ⟶ X`. The sections of the
restriction of `M` over `V` are the sections of `M` over `j(V)`. -/
def restrictFunctor : SheafOfModules.{u} (ringCatSheaf R) ⥤
    SheafOfModules.{u} (ringCatSheaf ((hj.sheafPullback CommRingCat).obj R)) :=
  haveI := hj.functor_isContinuous
  pushforward (F := hj.functor) (𝟙 _)

lemma restrictFunctor_obj_val_presheaf (M : SheafOfModules.{u} (ringCatSheaf R)) :
    ((restrictFunctor R hj).obj M).val.presheaf = hj.functor.op ⋙ M.val.presheaf :=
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

/-- Restriction along an open embedding is the pullback of sheaves of modules. -/
def restrictFunctorIsoPullback : restrictFunctor R hj ≅ pullback (toRestrict R hj) :=
  (restrictAdjunction R hj).leftAdjointUniq (pullbackPushforwardAdjunction _)

instance isRightAdjoint_restrictFunctor : (restrictFunctor R hj).IsRightAdjoint :=
  haveI := hj.functor_isContinuous
  inferInstanceAs (pushforward (F := hj.functor) (𝟙 _)).IsRightAdjoint

/-- Pullback to an open subspace is exact. -/
instance preservesFiniteLimits_pullback_toRestrict :
    PreservesFiniteLimits (pullback (toRestrict R hj)) :=
  preservesFiniteLimits_of_natIso (restrictFunctorIsoPullback R hj)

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
  have hcont (V : Over U) : (Over.post (X := V) G).IsContinuous
      (((Opens.grothendieckTopology X).over U).over V)
      ((Opens.grothendieckTopology U).over (G.obj V)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((CoverPreserving.of_isContinuous G _ _).overPost V)
  let ψ := (U.sheafRestrictSheafEquivOver.app (ringCatSheaf R)).inv
  have hψ : IsIso ψ := by dsimp [ψ]; infer_instance
  have := isFinitePresentation_pushforward_of_isLeftAdjoint G ψ
    (U.sheafOfModulesEquivOverInverseUnit (ringCatSheaf R)) (hφ := hψ) (hG := hcont)
    (M := (restrictFunctor R U.isOpenEmbedding).obj M) (hM := hM)
  exact (isFinitePresentation ((ringCatSheaf R).over U)).prop_of_iso
    ((U.sheafOfModulesEquivOver (ringCatSheaf R)).unitIso.app (M.over U)).symm this

variable {R} in
/-- A module is of finite presentation if every point has an open neighbourhood `U` such that the
restriction of the module to `U` is of finite presentation. -/
theorem isFinitePresentation_of_restrictFunctor (M : SheafOfModules.{u} (ringCatSheaf R))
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
theorem exists_epi_free_restrictFunctor (M : SheafOfModules.{u} (ringCatSheaf R)) [M.IsFiniteType]
    (x : X) : ∃ (U : Opens X) (_ : x ∈ U) (I : Type u) (_ : Finite I)
      (p : free I ⟶ (restrictFunctor R U.isOpenEmbedding).obj M), Epi p := by
  obtain ⟨q, hq⟩ := IsFiniteType.exists_localGeneratorsData M
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff _ q.X).1 q.coversTop).exists_mem x
  let F := (q.X i).sheafOfModulesEquivOver (ringCatSheaf R)
  let σ := (q.generators i).map F.functor
    ((q.X i).sheafOfModulesEquivOverUnit (ringCatSheaf R)).symm
  have := hq.isFiniteType i
  have : Finite σ.I := inferInstance
  exact ⟨q.X i, hi, σ.I, this, σ.π, σ.epi⟩

/-- The restriction of a coherent sheaf of rings to an open subspace is coherent. -/
instance isCoherentRing_sheafPullback [R.IsCoherentRing] :
    ((hj.sheafPullback CommRingCat).obj R).IsCoherentRing where
  isFinitelySpannedNear_fin V n s y hy := by
    let R' := (hj.sheafPullback CommRingCat).obj R
    -- the stalks of the restriction are those of `R`, compatibly with germs
    let e (z : Y) : TopCat.Presheaf.stalk R'.obj z ≅ TopCat.Presheaf.stalk R.obj (j z) :=
      (AlgebraicGeometry.PresheafedSpace.mk X R.obj).restrictStalkIso hj z
    have he {W : Opens Y} {z : Y} (hz : z ∈ W) (r : R'.obj.obj (op W)) :
        (e z).hom (TopCat.Presheaf.germ R'.obj W z hz r) =
          TopCat.Presheaf.germ R.obj (hj.functor.obj W) (j z) ⟨z, hz, rfl⟩ r :=
      (AlgebraicGeometry.PresheafedSpace.mk X R.obj).restrictStalkIso_hom_eq_germ_apply hj W z hz r
    obtain ⟨W, hWV, hyW, m, r, hr⟩ := isFinitelySpannedNear_iff.1
      (isFinitelySpannedNear_germRelations (M := unit (ringCatSheaf R)) s
        (x := j y) (U := hj.functor.obj V) ⟨y, hy, rfl⟩)
    let W' : Opens Y := (Opens.map j).obj W
    let i : hj.functor.obj W' ⟶ W := hj.isOpenMap.adjunction.counit.app W
    have hWV' : W' ≤ V := fun z hz ↦ by
      obtain ⟨z', hz', h⟩ := hWV hz
      exact hj.injective h ▸ hz'
    refine .of_span hWV' hyW (fun k l ↦ R.obj.map i.op (r k l)) fun z hz ↦ ?_
    let f : (Fin n → ↑(TopCat.Presheaf.stalk R'.obj z)) →ₛₗ[(e z).hom.hom]
        (Fin n → ↑(TopCat.Presheaf.stalk R.obj (j z))) :=
      { toFun c l := (e z).hom (c l)
        map_add' c d := by ext; simp
        map_smul' a c := by ext; simp }
    have hbij : Function.Bijective (e z).hom := ConcreteCategory.bijective_of_isIso (e z).hom
    have hf : Function.Injective f := fun c d h ↦ funext fun l ↦ hbij.1 (congrFun h l)
    have : RingHomSurjective (e z).hom.hom := ⟨hbij.2⟩
    refine (Submodule.comap_map_eq_of_injective hf _).symm.trans ?_
    rw [Submodule.map_span, ← Set.range_comp]
    have h₁ : (f ∘ fun k l ↦ TopCat.Presheaf.germ R'.obj W' z hz (R.obj.map i.op (r k l))) =
        fun k l ↦ TopCat.Presheaf.germ R.obj W (j z) hz (r k l) := by
      funext k l
      exact (he hz _).trans (TopCat.Presheaf.germ_res_apply R.obj i (j z) _ (r k l))
    refine (congrArg (fun v ↦ (Submodule.span _ (Set.range v)).comap f) h₁).trans ?_
    rw [hr (j z) hz]
    ext c
    refine (SetLike.ext_iff.1 (germRelations_unit (R := R) s ⟨z, hWV' hz, rfl⟩) (f c)).trans
      (.trans ?_ (SetLike.ext_iff.1 (germRelations_unit (R := R') s (hWV' hz)) c).symm)
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← map_eq_zero_iff (e z).hom.hom hbij.1,
      Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [smul_eq_mul, smul_eq_mul, map_mul]
    exact congrArg _ (he _ _).symm

end TauCeti.SheafOfModules
