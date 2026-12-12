/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Hom.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying

/-!
# The tautological evaluation of a complete linear system

For a morphism `f : X ⟶ S` and an invertible sheaf `L` on `X` with finite locally free
pushforward `E`, the projective bundle of `Eᵛ` carries its tautological quotient line.
Dualizing its tautological quotient gives a line in the pullback of `E`. On the
base-changed family this line evaluates in the pullback of `L`.
For a test family `qY : Y ⟶ T` with integral total space `Y`, the zero scheme of the
evaluation pulls back to an effective Cartier divisor if the section comparison is
monic on the selected tautological line.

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

/-- The dual tautological quotient in a complete linear system, with the bidual of the
bundle of sections identified with the original bundle. -/
def completeLinearSystemTautologicalLineInclusion :
    (𝒯).dual.obj ⟶ (Scheme.Modules.pullback π).obj E.obj :=
  projectiveBundle.tautologicalLineInclusion (dual E) ≫
    (Scheme.Modules.pullback π).map (evalIso E).inv.hom

/-- The complete linear system inclusion is the projective-bundle inclusion followed by
the pullback of the bidual comparison. -/
theorem completeLinearSystemTautologicalLineInclusion_def :
    completeLinearSystemTautologicalLineInclusion E =
      projectiveBundle.tautologicalLineInclusion (dual E) ≫
        (Scheme.Modules.pullback π).map (evalIso E).inv.hom :=
  (rfl)

variable (f : X ⟶ S) (L : InvertibleSheaf X) (e : E.obj ≅ (pushforward f).obj L.obj)

local notation "q" => pullback.snd f π
local notation "p" => pullback.fst f π
local notation "w₀" => IsPullback.toCommSq (IsPullback.of_hasPullback f π)

/-- On the base change of the family to the complete linear system, the universal
line evaluates in the pullback of the original line bundle. -/
def completeLinearSystemEvaluation :
    (Scheme.Modules.pullback q).obj (𝒯).dual.obj ⟶ (Scheme.Modules.pullback p).obj L.obj :=
  ((pullbackPushforwardAdjunction q).homEquiv _ _).symm
    (completeLinearSystemTautologicalLineInclusion E ≫ (Scheme.Modules.pullback π).map e.hom ≫
      (pushforwardBaseChange w₀).app L.obj)

/-- The evaluation is adjoint to `completeLinearSystemTautologicalLineInclusion` (which includes
the bidual identification), followed by the pullback of `e.hom` and the pushforward
base-change map. -/
@[simp↓]
theorem homEquiv_completeLinearSystemEvaluation :
    (pullbackPushforwardAdjunction q).homEquiv _ _ (completeLinearSystemEvaluation E f L e) =
      completeLinearSystemTautologicalLineInclusion E ≫
        (Scheme.Modules.pullback π).map e.hom ≫ (pushforwardBaseChange w₀).app L.obj :=
  Equiv.apply_symm_apply _ _

section ClassifyingMap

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
      ((pullbackCompIsoOfCommSq w.flip).hom.app (𝒯).dual.obj ≫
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
    homEquiv_completeLinearSystemEvaluation, completeLinearSystemTautologicalLineInclusion_def,
    ← pullback_map_pushforwardBaseChange_app_comp w₀ w L.obj]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h']

end ClassifyingMap

variable {T Y : Scheme.{u}} {g : T ⟶ projectiveBundle S (dual E).obj}
  {i : Y ⟶ Limits.pullback f (projectiveBundle.projection S (dual E).obj)} {qY : Y ⟶ T}

/-- The selected tautological line mapped to the sections on a test family. -/
def completeLinearSystemSectionMap (w : CommSq i qY q g) :
    (Scheme.Modules.pullback g).obj (𝒯).dual.obj ⟶
      (pushforward qY).obj
        ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback p).obj L.obj)) :=
  (Scheme.Modules.pullback g).map (completeLinearSystemTautologicalLineInclusion E) ≫
    (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback π).map e.hom) ≫
    (Scheme.Modules.pullback g).map ((pushforwardBaseChange w₀).app L.obj) ≫
    (pushforwardBaseChange w).app ((Scheme.Modules.pullback p).obj L.obj)

/-- The section map factors through the tautological inclusion, the direct-image
identification and the two base-change maps. -/
theorem completeLinearSystemSectionMap_def (w : CommSq i qY q g) :
    completeLinearSystemSectionMap E f L e w =
      (Scheme.Modules.pullback g).map (completeLinearSystemTautologicalLineInclusion E) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback π).map e.hom) ≫
        (Scheme.Modules.pullback g).map ((pushforwardBaseChange w₀).app L.obj) ≫
        (pushforwardBaseChange w).app ((Scheme.Modules.pullback p).obj L.obj) :=
  (rfl)

/-- The section map is the adjunct of the pulled-back evaluation. -/
theorem homEquiv_pullback_completeLinearSystemEvaluation_eq_sectionMap (w : CommSq i qY q g) :
    (pullbackPushforwardAdjunction qY).homEquiv _ _
      ((pullbackCompIsoOfCommSq w.flip).hom.app (𝒯).dual.obj ≫
        (Scheme.Modules.pullback i).map (completeLinearSystemEvaluation E f L e)) =
      completeLinearSystemSectionMap E f L e w := by
  rw [w.flip.homEquiv_pullbackCompIsoOfCommSq_hom_app_comp_pullback_map,
    homEquiv_completeLinearSystemEvaluation]
  simp only [completeLinearSystemSectionMap_def, Functor.map_comp, Category.assoc]

/-- The adjunct is monic when the comparison is monic on the selected line. -/
theorem mono_homEquiv_pullback_completeLinearSystemEvaluation_of_mono_sectionMap
    (w : CommSq i qY q g) [Mono (completeLinearSystemSectionMap E f L e w)] :
    Mono ((pullbackPushforwardAdjunction qY).homEquiv _ _
      ((pullbackCompIsoOfCommSq w.flip).hom.app (𝒯).dual.obj ≫
        (Scheme.Modules.pullback i).map (completeLinearSystemEvaluation E f L e))) := by
  rw [homEquiv_pullback_completeLinearSystemEvaluation_eq_sectionMap E f L e w]
  infer_instance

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
      ((Category.assoc _ _ _).trans (pullback_map_pushforwardBaseChange_app_comp w₀ w L.obj))
  have := projectiveBundle.mono_pullback_map_tautologicalLineInclusion (dual E) g
  rw [completeLinearSystemSectionMap_def, completeLinearSystemTautologicalLineInclusion_def,
    G.map_comp]
  exact mono_comp' (mono_comp' inferInstance (IsIso.mono_of_iso _))
    (mono_comp' (IsIso.mono_of_iso _) hc)

/-- If the base-change map for the composite square is monic, the adjunct of the pulled-back
evaluation embeds the inverse tautological line into the sheaf of sections. -/
theorem mono_homEquiv_pullback_completeLinearSystemEvaluation
    (w : CommSq i qY q g)
    [Mono ((pushforwardBaseChange (w.horiz_comp w₀)).app L.obj)] :
    Mono ((pullbackPushforwardAdjunction qY).homEquiv _ _
      ((pullbackCompIsoOfCommSq w.flip).hom.app (𝒯).dual.obj ≫
        (Scheme.Modules.pullback i).map (completeLinearSystemEvaluation E f L e))) := by
  have := mono_completeLinearSystemSectionMap E f L e w
  exact mono_homEquiv_pullback_completeLinearSystemEvaluation_of_mono_sectionMap E f L e w

local notation "evaluationSource" =>
  Functor.obj (InvertibleSheaf.pullback q) (InvertibleSheaf.dual 𝒯)
local notation "evaluationTarget" => Functor.obj (InvertibleSheaf.pullback p) L

/-- On a test family with integral total space `Y`, evaluation is injective when the
comparison is monic on the selected line. -/
theorem mono_pullback_map_completeLinearSystemEvaluation_of_mono_sectionMap
    (w : CommSq i qY q g) [IsIntegral Y]
    [Mono (completeLinearSystemSectionMap E f L e w)] :
    Mono ((Scheme.Modules.pullback i).map (completeLinearSystemEvaluation E f L e)) := by
  let N := (InvertibleSheaf.pullback g).obj (𝒯).dual
  let B := (InvertibleSheaf.pullback i).obj evaluationTarget
  let eN := eqToIso (InvertibleSheaf.pullback_obj_obj g (𝒯).dual)
  let eB := eqToIso ((InvertibleSheaf.pullback_obj_obj i evaluationTarget).trans
    (congrArg (Scheme.Modules.pullback i).obj (InvertibleSheaf.pullback_obj_obj p L)))
  let c := (pullbackCompIsoOfCommSq w.flip).hom.app (𝒯).dual.obj
  let a := (Scheme.Modules.pullback i).map (completeLinearSystemEvaluation E f L e)
  let m := (Scheme.Modules.pullback qY).map eN.hom
  let a' : (Scheme.Modules.pullback qY).obj N.obj ⟶ B.obj :=
    (Scheme.Modules.pullback qY).map eN.hom ≫ ((c ≫ a) ≫ eB.inv)
  let adj := pullbackPushforwardAdjunction qY
  have := mono_homEquiv_pullback_completeLinearSystemEvaluation_of_mono_sectionMap E f L e w
  have hadj : Mono (adj.homEquiv _ _ a') := by
    dsimp only [a']
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
    infer_instance
  have hmono := N.mono_of_mono_homEquiv_pullbackPushforwardAdjunction qY B a'
  have : Mono ((c ≫ a) ≫ eB.inv) := (mono_comp_iff_of_isIso m _).mp hmono
  have : Mono (c ≫ a) := mono_of_mono _ eB.inv
  exact (mono_comp_iff_of_isIso c a).mp inferInstance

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

/-- The universal zero scheme pulls back to an effective Cartier divisor on an integral
total space when the section comparison is monic on the selected line. -/
theorem isEffectiveCartier_comap_completeLinearSystemZeroIdealSheaf_of_mono_sectionMap
    (w : CommSq i qY q g) [IsIntegral Y]
    [Mono (completeLinearSystemSectionMap E f L e w)] :
    ((completeLinearSystemZeroIdealSheaf E f L e).comap i).IsEffectiveCartier := by
  exact InvertibleSheaf.isEffectiveCartier_comap_imageIdealSheaf_twistedToUnit
    evaluationSource i evaluationTarget (completeLinearSystemEvaluation E f L e)
    (ha := mono_pullback_map_completeLinearSystemEvaluation_of_mono_sectionMap E f L e w)

/-- Monicity of the full comparison makes the pulled-back zero scheme effective Cartier. -/
theorem isEffectiveCartier_comap_completeLinearSystemZeroIdealSheaf
    (w : CommSq i qY q g) [IsIntegral Y]
    [Mono ((pushforwardBaseChange (w.horiz_comp w₀)).app L.obj)] :
    ((completeLinearSystemZeroIdealSheaf E f L e).comap i).IsEffectiveCartier := by
  have := mono_completeLinearSystemSectionMap E f L e w
  exact isEffectiveCartier_comap_completeLinearSystemZeroIdealSheaf_of_mono_sectionMap E f L e w

end TauCeti.AlgebraicGeometry
