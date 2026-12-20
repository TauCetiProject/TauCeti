/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamifiedSourceForms
import TauCeti.LinearAlgebra.End.CyclicNorm
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.ModularForms.ThetaLift.RamifiedCodimension
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FiniteDimensional
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RowLevel.Scalar

/-!
# Ramifying operators on source forms

At each place dividing the selected level factor, subtracting the translate by the chosen
scaling imposes one cyclic norm condition. The translations commute, so these differences
can be applied in any order. Their product over all the places has image exactly the
ramified source forms. This lets one construct ramified generators from generators of the
whole source space.

Each condition costs at most a fraction `1 / (N - 1)` of the source dimension. The resulting
bound for the product over any subset of places gives the dimension comparison needed to
charge an index bound in terms of the dimension of the ramified space.

The image and codimension statements are those of `New.Data.ramifiedSourceForms_eq_range`,
`New.Data.finrank_ker_ramifyingOp_le` and `New.Data.le_finrank_ramifiedSourceForms` in
`New/UpperBound/Size/ShortColumns.lean`, and the factor of two is used in
`New/Reduction/ShortAndEnough.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src).
-/

public section
noncomputable section

open Finset Module NumberField TauCeti.DualWeylModule
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
  [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

local notation "E" => P.hostField (22 * D.e)

open finiteAdelicUnitaryGroup

section RowLevel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)

/-- The return period of the chosen scalar is independent of the rank and the marked row:
the scalar has to satisfy the same two principal congruences at every row level. -/
theorem integralScalar_scalingGenerator_pow_mem_rowUnitaryLevel_iff
    (w : D.levelPrimePlaces) (n : ℕ) :
    (integralScalar E ι (D.scalingGenerator w)) ^ n ∈
      rowUnitaryLevel E (Ideal.span {D.auxiliaryLevelFactor}) (Ideal.span {D.πN}) i ↔
      D.N - 1 ∣ n := by
  let : Nonempty ι := ⟨i⟩
  let : Nonempty (Fin (3 ^ D.e' + 1 - 2 ^ D.e)) := ⟨D.sourceRow⟩
  rw [← D.integralScalar_scalingGenerator_pow_mem_sourceLevel_iff w n, D.sourceLevel_def]
  simp only [← map_pow, integralScalar_mem_rowUnitaryLevel_iff,
    integralScalar_mem_principalUnitaryLevel_iff]

/-- At every row level in the chain, the cyclic sum at a single place vanishes precisely
on differences of a form and its translate by the chosen scaling, at that same level. -/
theorem sum_scalingGenerator_pow_eq_zero_iff_exists_eq_sub (w : D.levelPrimePlaces)
    {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W) :
    let K := rowUnitaryLevel E (Ideal.span {D.auxiliaryLevelFactor}) (Ideal.span {D.πN}) i
    let z : Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E ι)) :=
      ⟨integralScalar E ι (D.scalingGenerator w), Subgroup.center_le_centralizer _
        (Subgroup.mem_center_iff.mpr fun g ↦ (commute_integralScalar _ g).symm.eq)⟩
    let F := V.algebraicModularFormsOfLevel ρ K 1
    let _ : AddCommGroup ↥F := F.addCommGroup
    let T : Module.End ℂ F := V.algebraicModularFormsOfLevelCentralizerAction ρ 1 z
    ∀ φ : F, (∑ k ∈ range (D.N - 1), T ^ k) φ = 0 ↔
      ∃ ψ : F, φ = ψ - T ψ := by
  intro K z F _ T φ
  have hz : z.val ^ (D.N - 1) ∈ K :=
    (D.integralScalar_scalingGenerator_pow_mem_rowUnitaryLevel_iff i w _).mpr dvd_rfl
  have hT : T ^ (D.N - 1) = 1 := by
    simpa only [MonoidHom.one_apply, one_smul] using
      V.algebraicModularFormsOfLevelCentralizerAction_pow_eq_smul ρ 1 z hz
  have hn : IsUnit ((D.N - 1 : ℕ) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt D.prime_N.one_lt).ne')
  have hrange := Module.End.range_one_sub_eq_ker_geom_sum (M := ↥F) T hn hT
  rw [← LinearMap.mem_ker, ← hrange, LinearMap.mem_range]
  simp only [LinearMap.sub_apply, one_apply_eq_self, eq_comm]

end RowLevel

/-- The chosen scaling translations commute on source forms. -/
theorem commute_scalingAction (v w : D.levelPrimePlaces) :
    Commute (D.scalingAction v) (D.scalingAction w) := by
  have h : Commute (D.sourceScaling v) (D.sourceScaling w) := by
    rw [commute_iff_eq]
    apply Subtype.ext
    simp only [Subgroup.coe_mul, coe_sourceScaling]
    exact (commute_integralScalar _ _).eq
  rw [scalingAction_def, scalingAction_def]
  exact h.map _

/-- The ramifying operator for a set of level places, the product of the differences
between the identity and the chosen scaling translations. -/
def ramifyingOperator (s : Finset D.levelPrimePlaces) : Module.End ℂ D.sourceForms :=
  s.noncommProd (fun w ↦ 1 - D.scalingAction w) <| Set.pairwise_of_forall _ _ fun v w ↦
    (Commute.one_right _).sub_right ((Commute.one_left _).sub_left (D.commute_scalingAction v w))

/-- The product formula over a finite set of places, independent of an ordering. -/
theorem ramifyingOperator_def (s : Finset D.levelPrimePlaces) :
    D.ramifyingOperator s = s.noncommProd (fun w ↦ 1 - D.scalingAction w)
      (Set.pairwise_of_forall _ _ fun v w ↦ (Commute.one_right _).sub_right
        ((Commute.one_left _).sub_left (D.commute_scalingAction v w))) :=
  (rfl)

/-- The operator can be computed by multiplying the differences in any enumeration of
the places without repetitions. -/
theorem ramifyingOperator_toFinset [DecidableEq D.levelPrimePlaces]
    (l : List D.levelPrimePlaces) (hl : l.Nodup) :
    D.ramifyingOperator l.toFinset = (l.map fun w ↦ 1 - D.scalingAction w).prod := by
  rw [ramifyingOperator_def, noncommProd_toFinset _ _ _ hl]

@[simp]
theorem ramifyingOperator_empty : D.ramifyingOperator ∅ = 1 := by
  rw [ramifyingOperator_def, noncommProd_empty]

@[simp]
theorem ramifyingOperator_singleton (w : D.levelPrimePlaces) :
    D.ramifyingOperator {w} = 1 - D.scalingAction w := by
  rw [ramifyingOperator_def, noncommProd_singleton]

/-- Adjoining a new place applies one further translation difference. -/
@[simp]
theorem ramifyingOperator_insert [DecidableEq D.levelPrimePlaces]
    {s : Finset D.levelPrimePlaces} {w : D.levelPrimePlaces} (hw : w ∉ s) :
    D.ramifyingOperator (insert w s) = (1 - D.scalingAction w) * D.ramifyingOperator s := by
  rw [ramifyingOperator_def, noncommProd_insert_of_notMem _ _ _ _ hw,
    ramifyingOperator_def]

/-- The image of the product is cut out by the cyclic norm conditions at the
selected places. -/
theorem range_ramifyingOperator (s : Finset D.levelPrimePlaces) :
    (D.ramifyingOperator s).range =
      ⨅ w ∈ s, LinearMap.ker (∑ i ∈ range (D.N - 1), D.scalingAction w ^ i) := by
  have hn : IsUnit ((D.N - 1 : ℕ) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt D.prime_N.one_lt).ne')
  classical
  have hprod := D.ramifyingOperator_toFinset s.toList s.nodup_toList
  rw [toList_toFinset] at hprod
  rw [hprod, List.range_map_prod_one_sub_eq_iInf_ker_geom_sum _ _ (fun _ ↦ D.N - 1)
    (List.pairwise_of_forall (D.commute_scalingAction)) (fun _ _ ↦ hn)
    (fun w _ ↦ D.scalingAction_pow_eq_one w)]
  simp only [mem_toList]

/-- A single product of translation differences produces all ramified source forms. -/
theorem ramifiedSourceForms_eq_range :
    D.ramifiedSourceForms = (D.ramifyingOperator univ).range := by
  simp only [range_ramifyingOperator, mem_univ, iInf_true, ramifiedSourceForms_def]

/-- The image loses at most one share of size `1 / (N - 1)` for each place. -/
theorem le_finrank_range_ramifyingOperator (s : Finset D.levelPrimePlaces) :
    (1 - (#s : ℝ) / (D.N - 1)) * finrank ℂ D.sourceForms ≤
      (finrank ℂ (D.ramifyingOperator s).range : ℝ) := by
  have hfix (w : s) :
      (D.N - 1) * finrank ℂ (D.scalingAction w.val).fixedSubmodule ≤ finrank ℂ D.sourceForms := by
    rw [← Module.End.eigenspace_one_eq_fixedSubmodule, ← Module.End.ker_one_sub_eq_eigenspace_one,
      D.finrank_ker_one_sub_scalingAction]
  rw [D.range_ramifyingOperator, iInf_subtype']
  exact OneSidedBound.le_finrank_ramifiedSourceForms (fun w : s ↦ D.scalingAction w.val)
    D.prime_N.one_lt.le (Fintype.card_coe s).le (fun w ↦ D.scalingAction_pow_eq_one w.val) hfix

/-- The kernel of the ramifying operator has dimension at most the sum of the dimensions
of the individual fixed spaces. -/
theorem finrank_ker_ramifyingOperator_le (s : Finset D.levelPrimePlaces) :
    (finrank ℂ (D.ramifyingOperator s).ker : ℝ) ≤
      #s / ((D.N : ℝ) - 1) * finrank ℂ D.sourceForms := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (D.ramifyingOperator s).finrank_range_add_finrank_ker
  rw [Nat.cast_add] at h
  linarith only [h, D.le_finrank_range_ramifyingOperator s]

/-- Ramified source forms retain at least the fraction `1 - f / (N - 1)` of the source
dimension, where `f` is the number of infinite places of the host. -/
theorem le_finrank_ramifiedSourceForms :
    (1 - (Fintype.card (InfinitePlace E) : ℝ) / (D.N - 1)) * finrank ℂ D.sourceForms ≤
      (finrank ℂ D.ramifiedSourceForms : ℝ) := by
  rw [D.ramifiedSourceForms_eq_range]
  simpa only [card_univ, Fintype.card_coe, D.card_levelPrimePlaces] using
    D.le_finrank_range_ramifyingOperator univ

/-- The source dimension is at most twice the ramified dimension. This converts a cost per
source dimension to a cost per ramified dimension in the index bound. -/
theorem finrank_sourceForms_le_two_mul_finrank_ramifiedSourceForms :
    finrank ℂ D.sourceForms ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
  have hb : (2 : ℝ) ≤ D.b := by
    obtain ⟨hx, hx₁⟩ := D.x_le_x₁_and_x₁_le_b
    exact_mod_cast (by decide : 2 ≤ 3 ^ 8).trans (D.three_pow_eight_le_cutoff.trans (hx.trans hx₁))
  have hf := D.f_div_level_sub_one_le.trans
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (hb.trans (le_self_pow₀ (by linarith) (by decide : 8 ≠ 0))))
  have h := mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) (finrank ℂ D.sourceForms))
  suffices (finrank ℂ D.sourceForms : ℝ) ≤ 2 * finrank ℂ D.ramifiedSourceForms by
    exact_mod_cast this
  linarith only [h, D.le_finrank_ramifiedSourceForms]

end TauCeti.OneSidedBound.AdmissibleData
