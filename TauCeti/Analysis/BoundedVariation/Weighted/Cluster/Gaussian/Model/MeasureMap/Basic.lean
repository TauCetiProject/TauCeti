/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.CellMeasure
import TauCeti.Analysis.BoundedVariation.Weighted.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# The measure map of the canonical Gaussian model clusters

On the tangent space `simplexTangent (Fin q)` of the probability simplex, with its standard
Gaussian measure `γ`, the **measure map** `Ψ(x) = γ(x + Ω^m)` (`TauCeti.modelMeasureMap`) sends
an apex `x` to the vector of Gaussian measures of the translated model cells
`x + Ω^m_i = {z | (z - x)_i > (z - x)_j for all j ≠ i}` (`TauCeti.translatedModelCell`).

This file proves the elementary half of Milman–Neeman's Lemma 2.1:

* every coordinate of `Ψ(x)` is positive, since each cell is a nonempty open set and `γ` has full
  support (`TauCeti.modelMeasureMap_pos`), and for `0 < q` the coordinates add up to `1`, since
  the cells cover the space up to a null set (`TauCeti.sum_modelMeasureMap`): `Ψ` takes values
  in the open simplex. At the apex `0` all coordinates are `1/q`
  (`TauCeti.modelMeasureMap_zero_apply`);
* `Ψ` is injective (`TauCeti.modelMeasureMap_injective`). Given `y ≠ x`, take `i` maximizing the
  coordinate `(y - x)_i`. Then `y + Ω^m_i ⊆ x + Ω^m_i`
  (`TauCeti.translatedModelCell_subset_of_forall_le`), and the difference contains a nonempty open
  set, so `Ψ_i(y) < Ψ_i(x)` (`TauCeti.modelMeasureMap_lt_of_forall_le`). The argument covers ties,
  where the maximal coordinate of `y − x` is attained more than once.

For `2 ≤ q` the map is a diffeomorphism onto the open simplex, with derivative `−L_{A^m(x)}/√2` at
`x`: see `TauCeti.hasFDerivAt_modelMeasureMap`, `TauCeti.range_modelMeasureMap` and
`TauCeti.contDiffOn_invFun_modelMeasureMap`.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), Lemma 2.1.
-/

public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

/-- The **measure map** `Ψ(x) = γ(x + Ω^m)` of the canonical model clusters: the vector of
standard Gaussian measures of the model cells with apex `x`. -/
def modelMeasureMap (q : ℕ) (x : simplexTangent (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i => (stdGaussian (simplexTangent (Fin q)) (translatedModelCell x i)).toReal

/-- The coordinates of the measure map. -/
@[simp]
theorem modelMeasureMap_apply (q : ℕ) (x : simplexTangent (Fin q)) (i : Fin q) :
    modelMeasureMap q x i =
      (stdGaussian (simplexTangent (Fin q)) (translatedModelCell x i)).toReal :=
  (rfl)

/-- **The measure map takes positive values.** -/
theorem modelMeasureMap_pos {q : ℕ} (x : simplexTangent (Fin q)) (i : Fin q) :
    0 < modelMeasureMap q x i := by
  rw [modelMeasureMap_apply]
  exact ENNReal.toReal_pos ((isOpen_translatedModelCell x i).measure_ne_zero _
    (nonempty_translatedModelCell x i)) (measure_ne_top _ _)

/-- **The coordinates of the measure map add up to `1`.** For `2 ≤ q` the model cells with apex
`x` form a Gaussian cluster, so their standard Gaussian measures add up to `1`; for `q = 1` the
only cell is the whole space. -/
theorem sum_modelMeasureMap {q : ℕ} (hq : 0 < q) (x : simplexTangent (Fin q)) :
    ∑ i, modelMeasureMap q x i = 1 := by
  obtain rfl | hq := (Nat.one_le_iff_ne_zero.2 hq.ne').eq_or_lt
  · have huniv : translatedModelCell x 0 = univ :=
      eq_univ_of_forall fun z => mem_translatedModelCell.2 <| mem_modelCell.2 fun j hj =>
        (hj (Subsingleton.elim j 0)).elim
    rw [Fin.sum_univ_one, modelMeasureMap_apply, huniv, measure_univ, ENNReal.toReal_one]
  have h := (modelCluster hq x).sum_weightedMeasure_cell
  simp only [modelCluster_cell, weightedMeasure_def, withDensity_exp_neg_gaussianWeight,
    measure_univ] at h
  simp only [modelMeasureMap_apply]
  rw [← ENNReal.toReal_sum fun i _ => measure_ne_top _ _, h, ENNReal.toReal_one]

/-- **The symmetric point**: `Ψ(0) = (1/q, …, 1/q)`. -/
theorem modelMeasureMap_zero_apply {q : ℕ} (i : Fin q) : modelMeasureMap q 0 i = 1 / q := by
  obtain rfl | hq := (Nat.one_le_iff_ne_zero.2 i.pos.ne').eq_or_lt
  · simpa [Subsingleton.elim i 0, -modelMeasureMap_apply] using sum_modelMeasureMap one_pos 0
  rw [modelMeasureMap_apply, translatedModelCell_zero, ← withDensity_exp_neg_gaussianWeight,
    ← weightedMeasure_def, weightedMeasure_modelCell hq]
  simp

/-- **The measure map decreases strictly in the maximal direction.** If `y ≠ x` and the `i`-th
coordinate of `y - x` is maximal, then `Ψ_i(y) < Ψ_i(x)`: the cell `y + Ω^m_i` lies in
`x + Ω^m_i`, and the difference contains the nonempty open set of points of `x + Ω^m_i` whose
`j`-th coordinate relative to `y` exceeds the `i`-th, for a label `j` with
`(y - x)_j < (y - x)_i`. -/
theorem modelMeasureMap_lt_of_forall_le {q : ℕ} {x y : simplexTangent (Fin q)} (hxy : y ≠ x)
    {i : Fin q} (hi : ∀ j, (y - x).val j ≤ (y - x).val i) :
    modelMeasureMap q y i < modelMeasureMap q x i := by
  set γ := stdGaussian (simplexTangent (Fin q))
  set d := y - x
  obtain ⟨j, hj⟩ := simplexTangent.exists_val_lt_of_ne_zero (sub_ne_zero.2 hxy) hi
  have hji : j ≠ i := fun h => (h ▸ hj).false
  -- The open set `U` of points of `x + Ω^m_i` lying beyond the tie of `i` and `j` relative to `y`.
  set U : Set (simplexTangent (Fin q)) :=
    translatedModelCell x i ∩ {z | (z - y).val i < (z - y).val j}
  have hUo : IsOpen U :=
    (isOpen_translatedModelCell x i).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (Fin.pos_iff_nonempty.2 ⟨i⟩)
  set c := d.val i - d.val j
  have hc : 0 < c := sub_pos.2 hj
  have hUne : U.Nonempty := by
    refine ⟨x + (c / (2 * q)) • modelCellRay i, ?_, ?_⟩
    · rw [mem_translatedModelCell, add_sub_cancel_left]
      refine mem_modelCell.2 fun k hk => ?_
      simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, modelCellRay_apply, hk,
        ite_false, ite_true]
      nlinarith [div_pos hc (by positivity : (0 : ℝ) < 2 * q)]
    · simp only [mem_ofPred_eq, Submodule.coe_sub, Submodule.coe_add, PiLp.sub_apply,
        PiLp.add_apply, SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, modelCellRay_apply,
        hji, ite_false, ite_true]
      have hdi : d.val i = y.val i - x.val i := by simp [d]
      have hdj : d.val j = y.val j - x.val j := by simp [d]
      have h2 : c / (2 * q) * q = c / 2 := by field_simp
      nlinarith
  -- `y + Ω^m_i` and `U` are disjoint subsets of `x + Ω^m_i`.
  have hdisj : Disjoint (translatedModelCell y i) U := by
    refine disjoint_left.2 fun z hz hU => ?_
    have h := (mem_modelCell.1 (mem_translatedModelCell.1 hz)) j hji
    exact (lt_asymm h hU.2).elim
  have hsub : translatedModelCell y i ∪ U ⊆ translatedModelCell x i :=
    union_subset (translatedModelCell_subset_of_forall_le hi) inter_subset_left
  have hle : γ (translatedModelCell y i) + γ U ≤ γ (translatedModelCell x i) := by
    rw [← measure_union hdisj hUo.measurableSet]
    exact measure_mono hsub
  have hlt : γ (translatedModelCell y i) < γ (translatedModelCell x i) :=
    (ENNReal.lt_add_right (measure_ne_top _ _)
      (hUo.measure_ne_zero γ hUne)).trans_le hle
  rw [modelMeasureMap_apply, modelMeasureMap_apply]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 hlt

/-- **The measure map is injective.** Given `y ≠ x`, a label `i` maximizing `(y - x)_i` gives
`Ψ_i(y) < Ψ_i(x)` (`TauCeti.modelMeasureMap_lt_of_forall_le`). -/
theorem modelMeasureMap_injective (q : ℕ) : Function.Injective (modelMeasureMap q) := by
  intro x y hxy
  by_contra hne
  rcases isEmpty_or_nonempty (Fin q) with hq | hq
  · exact hne (Subtype.ext (PiLp.ext fun k => (IsEmpty.false k).elim))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k => (y - x).val k)
    Finset.univ_nonempty
  have h := modelMeasureMap_lt_of_forall_le (Ne.symm hne) (i := i) fun j => hi j (Finset.mem_univ j)
  rw [hxy] at h
  exact h.false

end TauCeti
