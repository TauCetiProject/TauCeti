/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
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
  support (`TauCeti.modelMeasureMap_pos`), and for `2 ≤ q` the coordinates add up to `1`, since
  the cells form a cluster (`TauCeti.sum_modelMeasureMap`): `Ψ` takes values in the open simplex;
* `Ψ` is injective (`TauCeti.injective_modelMeasureMap`). Given `y ≠ x`, take `i` maximizing the
  coordinate `(y - x)_i`. Then `y + Ω^m_i ⊆ x + Ω^m_i`
  (`TauCeti.translatedModelCell_subset_of_forall_le`), and the difference contains a nonempty open
  set, so `Ψ_i(y) < Ψ_i(x)` (`TauCeti.modelMeasureMap_lt_of_isMaxOn`). The argument covers ties,
  where the maximal coordinate of `y − x` is attained more than once.

Smoothness, the derivative `−L_{A^m(x)}/√2` and the image of `Ψ` are not proved here.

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
theorem modelMeasureMap_apply (q : ℕ) (x : simplexTangent (Fin q)) (i : Fin q) :
    modelMeasureMap q x i =
      (stdGaussian (simplexTangent (Fin q)) (translatedModelCell x i)).toReal :=
  (rfl)

/-- A nonempty open subset of `simplexTangent (Fin q)` has positive standard Gaussian measure. -/
private theorem stdGaussian_pos_of_isOpen {q : ℕ} {U : Set (simplexTangent (Fin q))}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < stdGaussian (simplexTangent (Fin q)) U := by
  obtain ⟨z, hz⟩ := hne
  have hsupp : z ∈ (stdGaussian (simplexTangent (Fin q))).support := by
    rw [Probability.support_stdGaussian]
    exact mem_univ z
  exact (Measure.mem_support_iff_forall z).1 hsupp U (hU.mem_nhds hz)

/-- The model cell with apex `x` contains `x` plus the cell ray: it is nonempty. -/
theorem nonempty_translatedModelCell {q : ℕ} (x : simplexTangent (Fin q)) (i : Fin q) :
    (translatedModelCell x i).Nonempty :=
  ⟨x + modelCellRay i, by simpa only [mem_translatedModelCell, add_sub_cancel_left] using
    modelCellRay_mem_modelCell i⟩

/-- **The measure map takes positive values.** -/
theorem modelMeasureMap_pos {q : ℕ} (x : simplexTangent (Fin q)) (i : Fin q) :
    0 < modelMeasureMap q x i := by
  rw [modelMeasureMap_apply]
  exact ENNReal.toReal_pos (stdGaussian_pos_of_isOpen (isOpen_translatedModelCell x i)
    (nonempty_translatedModelCell x i)).ne' (measure_ne_top _ _)

/-- **The coordinates of the measure map add up to `1`.** For `2 ≤ q` the model cells with apex
`x` form a Gaussian cluster, so their standard Gaussian measures add up to `1`. -/
theorem sum_modelMeasureMap {q : ℕ} (hq : 2 ≤ q) (x : simplexTangent (Fin q)) :
    ∑ i, modelMeasureMap q x i = 1 := by
  have h := (modelCluster hq x).sum_weightedMeasure_cell
  simp only [modelCluster_cell, weightedMeasure_def, withDensity_exp_neg_gaussianWeight,
    measure_univ] at h
  simp only [modelMeasureMap_apply]
  rw [← ENNReal.toReal_sum fun i _ => measure_ne_top _ _, h, ENNReal.toReal_one]

/-- **Monotonicity of the model cells in the apex.** If the `i`-th coordinate of `y - x` is
maximal, then the model cell `y + Ω^m_i` lies in `x + Ω^m_i`. -/
theorem translatedModelCell_subset_of_forall_le {q : ℕ} {x y : simplexTangent (Fin q)} {i : Fin q}
    (hi : ∀ j, (y - x).val j ≤ (y - x).val i) :
    translatedModelCell y i ⊆ translatedModelCell x i := by
  intro z hz
  rw [mem_translatedModelCell, mem_modelCell] at hz ⊢
  intro j hj
  have h := hz j hj
  have hij := hi j
  simp only [Submodule.coe_sub, PiLp.sub_apply] at h hij ⊢
  linarith

/-- If `y ≠ x`, some coordinate of `y - x` lies strictly below its maximal coordinate: a nonzero
tangent vector of the simplex has coordinates summing to zero, so they are not all equal. -/
theorem exists_val_sub_lt_of_ne {q : ℕ} {x y : simplexTangent (Fin q)} (hxy : y ≠ x) {i : Fin q}
    (hi : ∀ j, (y - x).val j ≤ (y - x).val i) : ∃ j, (y - x).val j < (y - x).val i := by
  set d := y - x
  by_contra! h
  have hc : ∀ k, d.val k = d.val i := fun k => le_antisymm (hi k) (h k)
  have hsum := mem_simplexTangent.1 d.property
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos_iff_nonempty.2 ⟨i⟩).ne'
  have hdi : d.val i = 0 := (mul_eq_zero.1 hsum).resolve_left hq
  refine hxy (sub_eq_zero.1 (Subtype.ext (PiLp.ext fun k => ?_)))
  have hk := hc k
  rw [hdi] at hk
  simpa [d] using hk

/-- **The measure map decreases strictly in the maximal direction.** If `y ≠ x` and the `i`-th
coordinate of `y - x` is maximal, then `Ψ_i(y) < Ψ_i(x)`: the cell `y + Ω^m_i` lies in
`x + Ω^m_i`, and the difference contains the nonempty open set of points of `x + Ω^m_i` whose
`j`-th coordinate relative to `y` exceeds the `i`-th, for a label `j` with
`(y - x)_j < (y - x)_i`. -/
theorem modelMeasureMap_lt_of_isMaxOn {q : ℕ} {x y : simplexTangent (Fin q)} (hxy : y ≠ x)
    {i : Fin q} (hi : ∀ j, (y - x).val j ≤ (y - x).val i) :
    modelMeasureMap q y i < modelMeasureMap q x i := by
  set γ := stdGaussian (simplexTangent (Fin q))
  set d := y - x
  obtain ⟨j, hj⟩ := exists_val_sub_lt_of_ne hxy hi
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
      (stdGaussian_pos_of_isOpen hUo hUne).ne').trans_le hle
  rw [modelMeasureMap_apply, modelMeasureMap_apply]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 hlt

/-- **The measure map is injective.** Given `y ≠ x`, a label `i` maximizing `(y - x)_i` gives
`Ψ_i(y) < Ψ_i(x)` (`TauCeti.modelMeasureMap_lt_of_isMaxOn`). -/
theorem injective_modelMeasureMap (q : ℕ) : Function.Injective (modelMeasureMap q) := by
  intro x y hxy
  by_contra hne
  rcases isEmpty_or_nonempty (Fin q) with hq | hq
  · exact hne (Subtype.ext (PiLp.ext fun k => (IsEmpty.false k).elim))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k => (y - x).val k)
    Finset.univ_nonempty
  have h := modelMeasureMap_lt_of_isMaxOn (Ne.symm hne) (i := i) fun j => hi j (Finset.mem_univ j)
  rw [hxy] at h
  exact h.false

end TauCeti
