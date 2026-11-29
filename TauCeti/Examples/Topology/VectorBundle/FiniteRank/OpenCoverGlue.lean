/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.OpenCoverGlue
public import Mathlib.Analysis.Complex.Basic

/-!
# A complex line glued over two proper open sets

Glue trivial complex lines over the real open sets `(-∞, 1)` and `(-1, ∞)`.
On their overlap the clutching map is multiplication by `x + i`. Read the actual
mixed chart transition at two different points and verify the overlap equation
for the actual restriction isomorphisms.
-/

public section

noncomputable section

open CategoryTheory Set TopologicalSpace
open TauCeti.FiniteRankBundleCore

namespace TauCeti.Examples.FiniteRankOpenCoverGlue

/-- The left open set. -/
abbrev U : Opens ℝ := ⟨Iio 1, isOpen_Iio⟩
/-- The right open set. -/
abbrev V : Opens ℝ := ⟨Ioi (-1), isOpen_Ioi⟩

/-- A nonconstant complex gauge on the proper open overlap. -/
def gauge (x : ↥(U ⊓ V)) : ℂ := (x.val : ℂ) + Complex.I

theorem gauge_ne_zero (x : ↥(U ⊓ V)) : gauge x ≠ 0 := by
  intro h
  have hc := congrArg Complex.im h
  simp [gauge] at hc

theorem gauge_continuous : Continuous gauge :=
  (Complex.continuous_ofReal.comp continuous_subtypeVal).add continuous_const

/-- The overlap bundle morphism given by the gauge. -/
def gaugeHom : trivial ℂ (↥(U ⊓ V)) 1 ⟶ trivial ℂ (↥(U ⊓ V)) 1 :=
  smulTrivial gauge gauge_continuous

/-- The gauge defines a bundle isomorphism because it is nowhere zero. -/
def gaugeIso : trivial ℂ (↥(U ⊓ V)) 1 ≅ trivial ℂ (↥(U ⊓ V)) 1 := by
  letI : IsIso gaugeHom := (TauCeti.FiniteRankBundleCore.isIso_iff_bijective _).2 (fun x ↦ by
    change Function.Bijective (⇑((smulTrivial (n := 1) gauge gauge_continuous).fiberMap x))
    rw [fiberMap_smulTrivial]
    exact (LinearEquiv.smulOfNeZero ℂ (Fin 1 → ℂ) (gauge x) (gauge_ne_zero x)).bijective)
  exact asIso gaugeHom

theorem gaugeIso_apply (x : ↥(U ⊓ V)) (v : Fin 1 → ℂ) :
    gaugeIso.hom.fiberMap x v = gauge x • v := by
  change (smulTrivial (n := 1) gauge gauge_continuous).fiberMap x v = _
  rw [fiberMap_smulTrivial]
  rfl

/-- Glue the two trivial cores on the proper half-lines via the nonconstant isomorphism. -/
abbrev data : OpenCoverData ℂ ℝ where
  left := U
  right := V
  covers := by
    ext x
    change (x < 1 ∨ -1 < x) ↔ x ∈ (univ : Set ℝ)
    simp only [mem_univ, iff_true]
    by_cases hx : x < 1
    · exact Or.inl hx
    · exact Or.inr (lt_of_lt_of_le (by norm_num) (le_of_not_gt hx))
  leftCore := trivial ℂ U 1
  rightCore := trivial ℂ V 1
  rank_eq := rfl
  overlapIso := gaugeIso

/-- The centre of the selected left chart in the overlap. -/
def leftCentre : U := ⟨0, by norm_num [U]⟩
/-- The centre of the selected right chart, outside the left open set. -/
def rightCentre : V := ⟨2, by norm_num [V]⟩

/-- The transition between actual selected charts centred at 0 and 2, evaluated at an
arbitrary point of the overlap, is exactly multiplication by x+i. -/
theorem actual_crossTransition (x : ↥(U ⊓ V)) (v : Fin 1 → ℂ) :
    data.glue.core.coordChange leftCentre.val rightCentre.val x.val v = gauge x • v := by
  have hnot : rightCentre.val ∉ data.left := by norm_num [rightCentre, data, U]
  have hl : coverOverlapInl data.left data.right x ∈ data.leftCore.core.baseSet leftCentre := by
    trivial
  have hr : coverOverlapInr data.left data.right x ∈ data.rightCore.core.baseSet rightCentre := by
    trivial
  have ht := data.glue_coordChange_left_right leftCentre rightCentre hnot x hl hr v
  refine ht.trans ?_
  change data.rightModel (gaugeIso.hom.fiberMap x v) = _
  have hg := congrArg data.rightModel (gaugeIso_apply x v)
  refine hg.trans ?_
  ext k
  exact (data.rightModel_apply (gauge x • v) k).trans
    (congrArg (gauge x • v : Fin 1 → ℂ) (Subsingleton.elim _ _))

/-- The first point of the overlap used in the comparison. -/
def overlapZero : ↥(U ⊓ V) := ⟨0, by constructor <;> norm_num [U, V]⟩
/-- The second point of the overlap used in the comparison. -/
def overlapHalf : ↥(U ⊓ V) := ⟨1/2, by constructor <;> norm_num [U, V]⟩

/-- The unique coordinate of the glued line. -/
def lineIndex : Fin data.glue.rank := ⟨0, by change 0 < 1; decide⟩

/-- A fixed nonzero fibre vector has distinct readings at two points of the overlap. -/
theorem actual_crossTransition_nonconstant :
    data.glue.core.coordChange 0 2 overlapZero.val (fun _ ↦ 1) lineIndex ≠
      data.glue.core.coordChange 0 2 overlapHalf.val (fun _ ↦ 1) lineIndex := by
  have read (x : ↥(U ⊓ V)) : data.glue.core.coordChange 0 2 x.val (fun _ ↦ 1) lineIndex =
      gauge x := by
    have h := congrFun (actual_crossTransition x (fun _ ↦ 1)) lineIndex
    refine h.trans ?_
    change gauge x * 1 = gauge x
    exact mul_one _
  rw [read, read]
  intro h
  have hre := congrArg Complex.re h
  norm_num [gauge, overlapZero, overlapHalf] at hre

/-- The actual isomorphisms on both complete opens satisfy the pullback compatibility law. -/
theorem importer_compatibility :
    pullbackMap data.restrictRightIso.hom (coverOverlapInr U V) =
      pullbackMap data.restrictLeftIso.hom (coverOverlapInl U V) ≫ gaugeIso.hom :=
  data.pullbackMap_restrictIso_overlap

end TauCeti.Examples.FiniteRankOpenCoverGlue
