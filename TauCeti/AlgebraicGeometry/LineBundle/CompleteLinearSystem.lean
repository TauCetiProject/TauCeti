/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Hom.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap.ClassifyingMap
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Invertible

/-!
# The tautological evaluation of a complete linear system

For a morphism `f : X ⟶ S` and an invertible sheaf `L` on `X` with finite locally free
pushforward `E`, the projective bundle of `Eᵛ` carries its tautological quotient line.
Dualizing its tautological quotient gives a line in the pullback of `E`. On the
base-changed family this line evaluates in the pullback of `L`.
For a test family `qY : Y ⟶ T` with integral total space `Y`, the zero scheme of the
evaluation pulls back to an effective Cartier divisor if the section comparison is
nonzero on the selected tautological line. The evaluation over a classified quotient
recovers the morphism adjoint to its section map.

See [Stacks, Section 27.21](https://stacks.math.columbia.edu/tag/01OA) and
S. Kleiman, *The Picard scheme*, proof of Theorem 3.13 and Exercise 3.14.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open Scheme.Modules FiniteLocallyFreeSheaf ProjectiveBundles

universe u

variable {S X : Scheme.{u}} (E : FiniteLocallyFreeSheaf S)

local notation "Eᵛ" => ObjectProperty.FullSubcategory.obj (dual E)
local notation "π" => projectiveBundle.projection S Eᵛ
local notation "𝒯" => projectiveBundle.twistingSheaf S Eᵛ 1

variable (f : X ⟶ S) (L : InvertibleSheaf X) (e : E.obj ≅ (pushforward f).obj L.obj)

local notation "q" => pullback.snd f π
local notation "p" => pullback.fst f π
local notation "w₀" => IsPullback.toCommSq (IsPullback.of_hasPullback f π)

/-- On the base change of the family to the complete linear system, the universal
line evaluates in the pullback of the original line bundle. -/
def completeLinearSystemEvaluation :
    (Scheme.Modules.pullback q).obj (𝒯).dual.obj ⟶ (Scheme.Modules.pullback p).obj L.obj :=
  ((pullbackPushforwardAdjunction q).homEquiv _ _).symm
    (projectiveBundle.tautologicalLineInclusionOfDual E ≫ (Scheme.Modules.pullback π).map e.hom ≫
      (pushforwardBaseChange w₀).app L.obj)

/-- The evaluation is adjoint to `projectiveBundle.tautologicalLineInclusionOfDual` (which includes
the bidual identification), followed by the pullback of `e.hom` and the pushforward
base-change map. -/
@[simp↓]
theorem homEquiv_completeLinearSystemEvaluation :
    (pullbackPushforwardAdjunction q).homEquiv _ _ (completeLinearSystemEvaluation E f L e) =
      projectiveBundle.tautologicalLineInclusionOfDual E ≫
        (Scheme.Modules.pullback π).map e.hom ≫ (pushforwardBaseChange w₀).app L.obj :=
  Equiv.apply_symm_apply _ _

section ClassifyingMap

section

variable {T Y : Scheme.{u}} (b : T ⟶ S) (N : InvertibleSheaf T)

variable (a : ((QuasicoherentSheaf.pullback b).obj ((toQuasicoherent S).obj (dual E))).obj ⟶ N.obj)
  [Epi a]

local notation "Eqc" => Functor.obj (toQuasicoherent S) (dual E)
local notation "g" => projectiveBundle.classifyingMap b
  (Functor.obj (toQuasicoherent S) (dual E)) N a
local notation "G" => Scheme.Modules.pullback
  (projectiveBundle.classifyingMap b (Functor.obj (toQuasicoherent S) (dual E)) N a)
local notation "d" => projectiveBundle.classifyingMapDualSourceIso (dual E) b N a
local notation "t" => projectiveBundle.classifyingMapDualTwistIso (dual E) b N a

/-- Evaluation on the family over a classified line quotient is adjoint to the dual of that
quotient, followed by the bidual, section and direct-image base-change comparisons. -/
theorem homEquiv_pullback_completeLinearSystemEvaluation_classifyingMap
    {i : Y ⟶ Limits.pullback f π} {qY : Y ⟶ T} (w : CommSq i qY q g) :
    (t).inv ≫ (pullbackPushforwardAdjunction qY).homEquiv _ _
      ((Scheme.Modules.pullbackCompIsoOfCommSq w.flip).hom.app (𝒯).dual.obj ≫
        (Scheme.Modules.pullback i).map (completeLinearSystemEvaluation E f L e)) ≫
      (pushforward qY).map ((Scheme.Modules.pullbackComp i p).hom.app L.obj) =
    (pre (C := T.Modules)
        (eqToHom (QuasicoherentSheaf.pullback_obj_obj b Eqc).symm ≫ a)).app (𝟙_ T.Modules) ≫
      (d).inv ≫ (G).map ((Scheme.Modules.pullback π).map ((evalIso E).inv.hom ≫ e.hom)) ≫
      (Scheme.Modules.pullbackComp g π).hom.app ((pushforward f).obj L.obj) ≫
      (pushforwardBaseChange (w.horiz_comp w₀)).app L.obj := by
  have h := projectiveBundle.pullback_tautologicalLineInclusion_classifyingMap (dual E) b N a
  have h' := congrArg ((t).inv ≫ · ≫ (d).inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h'
  rw [w.flip.homEquiv_pullbackCompIsoOfCommSq_hom_app_comp_pullback_map,
    homEquiv_completeLinearSystemEvaluation, projectiveBundle.tautologicalLineInclusionOfDual_def,
    ← (w₀).pullback_map_pushforwardBaseChange_app_comp w L.obj]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h']

end

variable {T : Scheme.{u}} (b : T ⟶ S)

local notation "qT" => pullback.fst b f
local notation "pT" => pullback.snd b f
local notation "Lt" => Functor.obj (InvertibleSheaf.pullback pT) L
local notation "sectionsBC" => NatTrans.app (pushforwardBaseChange
  (IsPullback.toCommSq (IsPullback.flip (IsPullback.of_hasPullback b f)))) L.obj

/-- The classified quotient recovers the evaluation of its adjoint section, after the
canonical base-change isomorphisms of the source and target lines. -/
theorem pullback_map_completeLinearSystemEvaluation_classifyingMap_eq (N : InvertibleSheaf T)
    (l : N.obj ⟶ (Scheme.Modules.pullback b).obj E.obj)
    (ψ : (Scheme.Modules.pullback qT).obj N.obj ⟶ (Lt).obj)
    (hψ : (pullbackPushforwardAdjunction qT).homEquiv _ _ ψ =
      l ≫ (Scheme.Modules.pullback b).map e.hom ≫ sectionsBC)
    {M : InvertibleSheaf T}
    (r : ((QuasicoherentSheaf.pullback b).obj
      ((toQuasicoherent S).obj (dual E))).obj ⟶ M.obj) [Epi r]
    (h : N.obj ≅ (ihom M.obj).obj (𝟙_ T.Modules))
    (hquot : h.hom ≫ (pre (C := T.Modules) (eqToHom
      (QuasicoherentSheaf.pullback_obj_obj b ((toQuasicoherent S).obj (dual E))).symm ≫ r)).app
      (𝟙_ T.Modules) = l ≫ (Scheme.Modules.pullback b).map
        ((evalIso E).hom.hom ≫ eqToHom (dual_obj (dual E))) ≫
      b.pullbackInternalDualComparison (dual E).obj)
    {i : Limits.pullback b f ⟶ Limits.pullback f π} (hi : i ≫ p = pT)
    (hw : CommSq i qT q
      (projectiveBundle.classifyingMap b ((toQuasicoherent S).obj (dual E)) M r)) :
    let t := projectiveBundle.classifyingMapDualTwistIso (dual E) b M r
    let s := (Scheme.Modules.pullback qT).mapIso (h ≪≫ t.symm) ≪≫
      (Scheme.Modules.pullbackCompIsoOfCommSq hw.flip).app (InvertibleSheaf.dual 𝒯).obj
    let v := (Scheme.Modules.pullbackComp i p).app L.obj ≪≫
      (Scheme.Modules.pullbackCongr hi).app L.obj
    s.hom ≫ (Scheme.Modules.pullback i).map (completeLinearSystemEvaluation E f L e) ≫
      v.hom = ψ := by
  let g := projectiveBundle.classifyingMap b ((toQuasicoherent S).obj (dual E)) M r
  have hg : g ≫ π = b := projectiveBundle.classifyingMap_projection b _ _ r
  let t := projectiveBundle.classifyingMapDualTwistIso (dual E) b M r
  let Q := Scheme.Modules.pullback qT
  let J := Scheme.Modules.pullback i
  let β := completeLinearSystemEvaluation E f L e
  apply ((pullbackPushforwardAdjunction qT).homEquiv _ _).injective
  have hcomp := homEquiv_pullback_completeLinearSystemEvaluation_classifyingMap
    E f L e b M r hw
  have hbc := pushforwardBaseChange_congr (hw.horiz_comp w₀)
    (IsPullback.toCommSq (IsPullback.flip (IsPullback.of_hasPullback b f))) hg hi L.obj
  let c := (Scheme.Modules.pullbackCompIsoOfCommSq hw.flip).hom.app (InvertibleSheaf.dual 𝒯).obj
  let v₁ := (Scheme.Modules.pullbackComp i p).hom.app L.obj
  let v₂ := (Scheme.Modules.pullbackCongr hi).hom.app L.obj
  -- Expand the comparison isomorphisms before using adjunction naturality.
  change (pullbackPushforwardAdjunction qT).homEquiv _ _
      ((Q.map (h.hom ≫ t.inv) ≫ c) ≫ J.map β ≫ (v₁ ≫ v₂)) = _
  simp only [Category.assoc]
  rw [Adjunction.homEquiv_naturality_left]
  -- Expose the two target transports as one morphism for right naturality.
  rw [← Category.assoc c (J.map β) (v₁ ≫ v₂), Adjunction.homEquiv_naturality_right]
  simp only [Functor.map_comp, Category.assoc]
  -- Identify the adjunct of the pulled-back universal evaluation using its comparison square.
  have hc' := congrArg (h.hom ≫ · ≫ (pushforward qT).map v₂) hcomp
  simp only [Category.assoc] at hc'
  rw [hc', Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  -- Recover the given line from the dual quotient via biduality.
  rw [projectiveBundle.pre_app_comp_classifyingMapDualSourceIso_inv_comp_map_evalIso_inv_assoc
    E b M r h hquot]
  refine Eq.trans ?_ hψ.symm
  -- Move the sections isomorphism through the pullback transports, then identify the
  -- resulting base-change map with the one for the test family.
  have hnat := (Scheme.Modules.pullbackComp g π).hom.naturality e.hom
  dsimp only [Functor.comp_map] at hnat
  rw [reassoc_of% hnat, Iso.inv_hom_id_app_assoc]
  rw [← hbc]
  have hc := (Scheme.Modules.pullbackCongr hg).hom.naturality e.hom
  rw [reassoc_of% hc, Iso.inv_hom_id_app_assoc]

end ClassifyingMap

variable {T Y : Scheme.{u}} {g : T ⟶ projectiveBundle S (dual E).obj}
  {i : Y ⟶ Limits.pullback f (projectiveBundle.projection S (dual E).obj)} {qY : Y ⟶ T}

/-- The selected tautological line mapped to the sections on a test family. -/
def completeLinearSystemSectionMap (w : CommSq i qY q g) :
    (Scheme.Modules.pullback g).obj (𝒯).dual.obj ⟶
      (pushforward qY).obj
        ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback p).obj L.obj)) :=
  (Scheme.Modules.pullback g).map (projectiveBundle.tautologicalLineInclusionOfDual E) ≫
    (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback π).map e.hom) ≫
    (Scheme.Modules.pullback g).map ((pushforwardBaseChange w₀).app L.obj) ≫
    (pushforwardBaseChange w).app ((Scheme.Modules.pullback p).obj L.obj)

/-- The section map factors through the tautological inclusion, the direct-image
identification and the two base-change maps. -/
theorem completeLinearSystemSectionMap_def (w : CommSq i qY q g) :
    completeLinearSystemSectionMap E f L e w =
      (Scheme.Modules.pullback g).map (projectiveBundle.tautologicalLineInclusionOfDual E) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback π).map e.hom) ≫
        (Scheme.Modules.pullback g).map ((pushforwardBaseChange w₀).app L.obj) ≫
        (pushforwardBaseChange w).app ((Scheme.Modules.pullback p).obj L.obj) :=
  (rfl)

/-- The section map is the adjunct of the pulled-back evaluation. -/
theorem homEquiv_pullback_completeLinearSystemEvaluation_eq_sectionMap (w : CommSq i qY q g) :
    (pullbackPushforwardAdjunction qY).homEquiv _ _
      ((Scheme.Modules.pullbackCompIsoOfCommSq w.flip).hom.app (𝒯).dual.obj ≫
        (Scheme.Modules.pullback i).map (completeLinearSystemEvaluation E f L e)) =
      completeLinearSystemSectionMap E f L e w := by
  rw [w.flip.homEquiv_pullbackCompIsoOfCommSq_hom_app_comp_pullback_map,
    homEquiv_completeLinearSystemEvaluation]
  simp only [completeLinearSystemSectionMap_def, Functor.map_comp, Category.assoc]

/-- A monic comparison on the full bundle of sections is monic on the selected line. -/
theorem mono_completeLinearSystemSectionMap (w : CommSq i qY q g)
    [Mono ((pushforwardBaseChange (w.horiz_comp w₀)).app L.obj)] :
    Mono (completeLinearSystemSectionMap E f L e w) := by
  let G := Scheme.Modules.pullback g
  have hc : Mono (G.map ((pushforwardBaseChange w₀).app L.obj) ≫
      (pushforwardBaseChange w).app ((Scheme.Modules.pullback p).obj L.obj)) := by
    have h := mono_comp ((Scheme.Modules.pullbackComp g π).hom.app ((pushforward f).obj L.obj))
      ((pushforwardBaseChange (w.horiz_comp w₀)).app L.obj)
    exact mono_of_mono_fac
      ((Category.assoc _ _ _).trans ((w₀).pullback_map_pushforwardBaseChange_app_comp w L.obj))
  rw [completeLinearSystemSectionMap_def]
  exact mono_comp' (projectiveBundle.mono_pullback_map_tautologicalLineInclusionOfDual E g)
    (mono_comp' (IsIso.mono_of_iso _) hc)

local notation "evaluationSource" =>
  Functor.obj (InvertibleSheaf.pullback q) (InvertibleSheaf.dual 𝒯)
local notation "evaluationTarget" => Functor.obj (InvertibleSheaf.pullback p) L

/-- On a test family with integral total space `Y`, evaluation is injective when the
comparison is nonzero on the selected line. -/
theorem mono_pullback_map_completeLinearSystemEvaluation_of_sectionMap_ne_zero
    (w : CommSq i qY q g) [IsIntegral Y]
    (h : completeLinearSystemSectionMap E f L e w ≠ 0) :
    Mono ((Scheme.Modules.pullback i).map (completeLinearSystemEvaluation E f L e)) := by
  let N : InvertibleSheaf T := ⟨(Scheme.Modules.pullback g).obj (𝒯).dual.obj, inferInstance⟩
  let B : InvertibleSheaf Y :=
    ⟨(Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback p).obj L.obj), inferInstance⟩
  let c := (Scheme.Modules.pullbackCompIsoOfCommSq w.flip).hom.app (𝒯).dual.obj
  let a := (Scheme.Modules.pullback i).map (completeLinearSystemEvaluation E f L e)
  rw [← homEquiv_pullback_completeLinearSystemEvaluation_eq_sectionMap E f L e w] at h
  exact (mono_comp_iff_of_isIso c a).mp
    ((N.mono_iff_homEquiv_pullbackPushforwardAdjunction_ne_zero qY B (c ≫ a)).mpr h)

/-- Monicity of the selected section comparison implies injectivity of evaluation on an
integral total space `Y`. -/
theorem mono_pullback_map_completeLinearSystemEvaluation_of_mono_sectionMap
    (w : CommSq i qY q g) [IsIntegral Y]
    [Mono (completeLinearSystemSectionMap E f L e w)] :
    Mono ((Scheme.Modules.pullback i).map (completeLinearSystemEvaluation E f L e)) := by
  have : Nonempty T := IsIntegral.nonempty (X := Y) |>.map qY
  exact mono_pullback_map_completeLinearSystemEvaluation_of_sectionMap_ne_zero E f L e w
    (fun h ↦ Scheme.Modules.not_isZero_of_isInvertible _ (IsZero.of_mono_eq_zero _ h))

/-- Monicity of the full comparison suffices for injectivity of evaluation on an
integral total space `Y`. -/
theorem mono_pullback_map_completeLinearSystemEvaluation
    (w : CommSq i qY q g) [IsIntegral Y]
    [Mono ((pushforwardBaseChange (w.horiz_comp w₀)).app L.obj)] :
    Mono ((Scheme.Modules.pullback i).map (completeLinearSystemEvaluation E f L e)) := by
  have := mono_completeLinearSystemSectionMap E f L e w
  exact mono_pullback_map_completeLinearSystemEvaluation_of_mono_sectionMap E f L e w

/-- The zero ideal of the evaluation of the inverse tautological line. -/
def completeLinearSystemZeroIdealSheaf : (Limits.pullback f π).IdealSheafData :=
  (InvertibleSheaf.twistedToUnit evaluationSource evaluationTarget
    (completeLinearSystemEvaluation E f L e)).imageIdealSheaf

/-- The zero ideal is the image of the evaluation twisted by the dual of its target. -/
theorem completeLinearSystemZeroIdealSheaf_def :
    completeLinearSystemZeroIdealSheaf E f L e =
      (InvertibleSheaf.twistedToUnit evaluationSource evaluationTarget
        (completeLinearSystemEvaluation E f L e)).imageIdealSheaf := (rfl)

/-- The pullback of the zero ideal is the image ideal of the pulled-back evaluation twisted by
the dual of its target. -/
theorem comap_completeLinearSystemZeroIdealSheaf (i : Y ⟶ Limits.pullback f π) :
    (completeLinearSystemZeroIdealSheaf E f L e).comap i =
      (InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback i).obj evaluationSource)
        ((InvertibleSheaf.pullback i).obj evaluationTarget)
        ((Scheme.Modules.pullback i).map
          (completeLinearSystemEvaluation E f L e))).imageIdealSheaf :=
  InvertibleSheaf.comap_imageIdealSheaf_twistedToUnit evaluationSource i evaluationTarget
    (completeLinearSystemEvaluation E f L e)

/-- The universal zero scheme pulls back to an effective Cartier divisor on an integral
total space when the section comparison is nonzero on the selected line. -/
theorem isEffectiveCartier_comap_completeLinearSystemZeroIdealSheaf_of_sectionMap_ne_zero
    (w : CommSq i qY q g) [IsIntegral Y]
    (h : completeLinearSystemSectionMap E f L e w ≠ 0) :
    ((completeLinearSystemZeroIdealSheaf E f L e).comap i).IsEffectiveCartier :=
  InvertibleSheaf.isEffectiveCartier_comap_imageIdealSheaf_twistedToUnit
    evaluationSource i evaluationTarget (completeLinearSystemEvaluation E f L e)
    (ha := mono_pullback_map_completeLinearSystemEvaluation_of_sectionMap_ne_zero E f L e w h)

/-- The pulled-back zero scheme is effective Cartier when the selected section comparison
is monic on an integral total space. -/
theorem isEffectiveCartier_comap_completeLinearSystemZeroIdealSheaf_of_mono_sectionMap
    (w : CommSq i qY q g) [IsIntegral Y]
    [Mono (completeLinearSystemSectionMap E f L e w)] :
    ((completeLinearSystemZeroIdealSheaf E f L e).comap i).IsEffectiveCartier :=
  InvertibleSheaf.isEffectiveCartier_comap_imageIdealSheaf_twistedToUnit
    evaluationSource i evaluationTarget (completeLinearSystemEvaluation E f L e)
    (ha := mono_pullback_map_completeLinearSystemEvaluation_of_mono_sectionMap E f L e w)

/-- For a test family with integral total space `Y`, monicity of the full comparison makes the
pulled-back zero scheme effective Cartier. -/
theorem isEffectiveCartier_comap_completeLinearSystemZeroIdealSheaf
    (w : CommSq i qY q g) [IsIntegral Y]
    [Mono ((pushforwardBaseChange (w.horiz_comp w₀)).app L.obj)] :
    ((completeLinearSystemZeroIdealSheaf E f L e).comap i).IsEffectiveCartier := by
  have := mono_completeLinearSystemSectionMap E f L e w
  exact isEffectiveCartier_comap_completeLinearSystemZeroIdealSheaf_of_mono_sectionMap E f L e w

end TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

universe u
section

open FiniteLocallyFreeSheaf ProjectiveBundles

variable {S X : Scheme.{u}} (E : FiniteLocallyFreeSheaf S)
variable (f : X ⟶ S) (L : InvertibleSheaf X) (e : E.obj ≅ (pushforward f).obj L.obj)
variable (T : Over S)

local notation "π" => projectiveBundle.projection S (ObjectProperty.FullSubcategory.obj (dual E))
local notation "q" => pullback.fst T.hom f
local notation "p" => pullback.snd T.hom f
local notation "q₀" => pullback.snd f π
local notation "p₀" => pullback.fst f π
local notation "𝒯" =>
  projectiveBundle.twistingSheaf S (ObjectProperty.FullSubcategory.obj (dual E)) 1
local notation "B" => Functor.obj (InvertibleSheaf.pullback p) L
local notation "BC" => NatTrans.app (pushforwardBaseChange
  (IsPullback.toCommSq (IsPullback.flip (IsPullback.of_hasPullback T.hom f)))) L.obj

/-- The zero ideal of a section is the pullback of the universal zero ideal along the family
map of the quotient that classifies its adjoint line. -/
theorem comap_completeLinearSystemZeroIdealSheaf_classifyingMap_eq (N : InvertibleSheaf T.left)
    (l : N.obj ⟶ (Scheme.Modules.pullback T.hom).obj E.obj)
    (ψ : (Scheme.Modules.pullback q).obj N.obj ⟶ (B).obj)
    (hψ : (pullbackPushforwardAdjunction q).homEquiv _ _ ψ =
      l ≫ (Scheme.Modules.pullback T.hom).map e.hom ≫ BC)
    {M : InvertibleSheaf T.left}
    (r : ((QuasicoherentSheaf.pullback T.hom).obj
      ((toQuasicoherent S).obj (dual E))).obj ⟶ M.obj) [Epi r]
    (h : N.obj ≅ (ihom M.obj).obj (𝟙_ T.left.Modules))
    (hquot : h.hom ≫ (pre (C := T.left.Modules) (eqToHom
      (QuasicoherentSheaf.pullback_obj_obj T.hom ((toQuasicoherent S).obj (dual E))).symm ≫ r)).app
      (𝟙_ T.left.Modules) = l ≫ (Scheme.Modules.pullback T.hom).map
        ((evalIso E).hom.hom ≫ eqToHom (dual_obj (dual E))) ≫
      T.hom.pullbackInternalDualComparison (dual E).obj)
    {i : Limits.pullback T.hom f ⟶ Limits.pullback f π} (hi : i ≫ p₀ = p)
    (hw : CommSq i q q₀
      (projectiveBundle.classifyingMap T.hom ((toQuasicoherent S).obj (dual E)) M r)) :
    (completeLinearSystemZeroIdealSheaf E f L e).comap i =
      (InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback q).obj N) B ψ).imageIdealSheaf := by
  let t := projectiveBundle.classifyingMapDualTwistIso (dual E) T.hom M r
  let A' := (InvertibleSheaf.pullback i).obj ((InvertibleSheaf.pullback q₀).obj (𝒯).dual)
  let B' := (InvertibleSheaf.pullback i).obj ((InvertibleSheaf.pullback p₀).obj L)
  let s := (Scheme.Modules.pullback q).mapIso (h ≪≫ t.symm) ≪≫
    (Scheme.Modules.pullbackCompIsoOfCommSq hw.flip).app (𝒯).dual.obj
  let v := (Scheme.Modules.pullbackComp i p₀).app L.obj ≪≫
    (Scheme.Modules.pullbackCongr hi).app L.obj
  let z := (Scheme.Modules.pullback i).map (completeLinearSystemEvaluation E f L e)
  have hsection : s.hom ≫ z ≫ v.hom = ψ :=
    pullback_map_completeLinearSystemEvaluation_classifyingMap_eq
      E f L e T.hom N l ψ hψ r h hquot hi hw
  rw [comap_completeLinearSystemZeroIdealSheaf]
  exact (InvertibleSheaf.imageIdealSheaf_twistedToUnit_congr
    ((InvertibleSheaf.pullback q).obj N) B A' B' ψ z s v.symm
    (v.comp_inv_eq.mpr (hsection.symm.trans (Category.assoc _ _ _).symm))).symm

end

end TauCeti.AlgebraicGeometry
