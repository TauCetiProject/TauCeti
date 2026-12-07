/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# Gaussian tail bound for the canonical model cells

On the tangent space `simplexTangent (Fin q)` of the probability simplex, `2 ≤ q`, every point `z`
of the model cell `x + Ω^m_i` with apex `x` has `z_i > x_i`: the coordinates of `z - x` sum to zero
and the `i`-th is the strictly largest (`TauCeti.translatedModelCell_subset_setOf_val_lt`). The
coordinate `z_i` is a multiple of the inner product of `z` with the unit vector along the cell
ray `q e_i - (1, …, 1)` (`TauCeti.inner_modelCellUnitRay`, `TauCeti.norm_modelCellUnitRay`), so
under the standard Gaussian `γ` it is a centred Gaussian of variance `(q - 1)/q`. Hence

`γ(x + Ω^m_i) ≤ 1 − Φ(√(q/(q−1)) x_i)`

(`TauCeti.measureReal_stdGaussian_translatedModelCell_le`), and the Gaussian measure of the cell
tends to `0` when its apex coordinate `x_i` tends to `∞`
(`TauCeti.tendsto_measureReal_stdGaussian_translatedModelCell`). This is the properness estimate
in Milman–Neeman's Lemma 2.1 for the measure map `Ψ(x) = γ(x + Ω^m)`: a sequence of apexes whose
maximal coordinate is unbounded has a cell measure tending to `0` along a subsequence.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), Lemma 2.1.
-/

public section

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology

namespace TauCeti

/-- For `2 ≤ q`, the coefficient `√(q/(q−1))` of the cell tail bound is positive. -/
private theorem sqrt_div_sub_one_pos {q : ℕ} (hq : 2 ≤ q) : 0 < Real.sqrt (q / (q - 1)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  exact Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))

/-- **Gaussian tail bound for a model cell.** For `2 ≤ q`, the standard Gaussian measure of the
model cell `x + Ω^m_i` is at most `1 − Φ(√(q/(q−1)) x_i)`. -/
theorem measureReal_stdGaussian_translatedModelCell_le {q : ℕ} (hq : 2 ≤ q)
    (x : simplexTangent (Fin q)) (i : Fin q) :
    (stdGaussian (simplexTangent (Fin q))).real (translatedModelCell x i) ≤
      1 - cdf (gaussianReal 0 1) (Real.sqrt (q / (q - 1)) * x.val i) := by
  set s := Real.sqrt (q / (q - 1)) * x.val i
  have hsub : translatedModelCell x i ⊆ {z | ⟪z, modelCellUnitRay i⟫ ≤ s}ᶜ := by
    intro z hz
    have h := translatedModelCell_subset_setOf_val_lt hq x i hz
    simp only [mem_ofPred_eq] at h
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, inner_modelCellUnitRay, s]
    exact mul_lt_mul_of_pos_left h (sqrt_div_sub_one_pos hq)
  set γ := stdGaussian (simplexTangent (Fin q))
  calc γ.real (translatedModelCell x i) ≤ γ.real {z | ⟪z, modelCellUnitRay i⟫ ≤ s}ᶜ :=
      measureReal_mono hsub
    _ = 1 - cdf (gaussianReal 0 1) s := by
      rw [measureReal_compl (measurableSet_le (by fun_prop) measurable_const), probReal_univ,
        Probability.measureReal_stdGaussian_setOf_inner_le (norm_modelCellUnitRay hq i)]

/-- **Cells with a far apex have small measure.** For `2 ≤ q`, if the `i`-th coordinate of the
apexes `x_k` tends to `∞`, the standard Gaussian measure of the model cells `x_k + Ω^m_i` tends to
`0`. -/
theorem tendsto_measureReal_stdGaussian_translatedModelCell {q : ℕ} (hq : 2 ≤ q) {ι : Type*}
    {l : Filter ι} {x : ι → simplexTangent (Fin q)} (i : Fin q)
    (hx : Tendsto (fun k => (x k).val i) l atTop) :
    Tendsto (fun k => (stdGaussian (simplexTangent (Fin q))).real (translatedModelCell (x k) i))
      l (𝓝 0) := by
  have hcdf : Tendsto (fun k => 1 - cdf (gaussianReal 0 1) (Real.sqrt (q / (q - 1)) * (x k).val i))
      l (𝓝 0) := by
    have h := (tendsto_cdf_atTop (gaussianReal 0 1)).comp
      (hx.const_mul_atTop (sqrt_div_sub_one_pos hq))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcdf
    (fun k => measureReal_nonneg) fun k => measureReal_stdGaussian_translatedModelCell_le hq _ i

end TauCeti
