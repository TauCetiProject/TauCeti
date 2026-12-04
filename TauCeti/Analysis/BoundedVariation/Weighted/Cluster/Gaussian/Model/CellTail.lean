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
coordinate `z_i` is a multiple of the inner product of `z` with the cell ray
`q e_i - (1, …, 1)` (`TauCeti.inner_modelCellRay`, `TauCeti.norm_modelCellRay`), so under the
standard Gaussian `γ` it is a centred Gaussian of variance `(q - 1)/q`. Hence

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

/-- The inner product with the cell ray `q e_i - (1, …, 1)` is `q` times the `i`-th coordinate on
the tangent space of the simplex. -/
theorem inner_modelCellRay {q : ℕ} (z : simplexTangent (Fin q)) (i : Fin q) :
    ⟪z, modelCellRay i⟫ = q * z.val i := by
  have hsum := mem_simplexTangent.1 z.property
  rw [Submodule.coe_inner, PiLp.inner_apply]
  simp only [modelCellRay_apply, RCLike.inner_apply, conj_trivial, sub_mul, ite_mul, zero_mul,
    one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linear_combination -hsum

/-- The cell ray `q e_i - (1, …, 1)` has squared norm `q (q - 1)`. -/
theorem norm_modelCellRay_sq {q : ℕ} (i : Fin q) :
    ‖modelCellRay i‖ ^ 2 = q * (q - 1) := by
  rw [← real_inner_self_eq_norm_sq, inner_modelCellRay, modelCellRay_apply]
  simp

/-- For `2 ≤ q`, every point of the model cell `x + Ω^m_i` has `i`-th coordinate larger than
that of the apex. -/
theorem translatedModelCell_subset_setOf_val_lt {q : ℕ} (hq : 2 ≤ q) (x : simplexTangent (Fin q))
    (i : Fin q) : translatedModelCell x i ⊆ {z | x.val i < z.val i} := by
  intro z hz
  have h := mem_modelCell.1 (mem_translatedModelCell.1 hz)
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.2 hq
  obtain ⟨j, hj⟩ := exists_ne i
  -- The coordinates of `z - x` sum to zero and the `i`-th is the strictly largest.
  have hsum := mem_simplexTangent.1 (z - x).property
  have hlt : ∑ k, (z - x).val k < ∑ _k : Fin q, (z - x).val i :=
    Finset.sum_lt_sum (fun k _ => by
      rcases eq_or_ne k i with rfl | hk
      · exact le_rfl
      · exact (h k hk).le) ⟨j, Finset.mem_univ j, h j hj⟩
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hpos : 0 < (z - x).val i := pos_of_mul_pos_right hlt (Nat.cast_nonneg q)
  simp only [mem_ofPred_eq]
  simp only [Submodule.coe_sub, PiLp.sub_apply] at hpos
  linarith

/-- **Gaussian tail bound for a model cell.** For `2 ≤ q`, the standard Gaussian measure of the
model cell `x + Ω^m_i` is at most `1 − Φ(√(q/(q−1)) x_i)`. -/
theorem measureReal_stdGaussian_translatedModelCell_le {q : ℕ} (hq : 2 ≤ q)
    (x : simplexTangent (Fin q)) (i : Fin q) :
    (stdGaussian (simplexTangent (Fin q))).real (translatedModelCell x i) ≤
      1 - cdf (gaussianReal 0 1) (Real.sqrt (q / (q - 1)) * x.val i) := by
  set γ := stdGaussian (simplexTangent (Fin q))
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  set c := Real.sqrt (q * (q - 1))
  have hc : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  -- The unit vector `u` along the cell ray, with `⟪z, u⟫ = √(q/(q−1)) z_i`.
  set u : simplexTangent (Fin q) := c⁻¹ • modelCellRay i
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc, ← Real.sqrt_sq (norm_nonneg _),
      norm_modelCellRay_sq, inv_mul_cancel₀ hc.ne']
  have hratio : c⁻¹ * q = Real.sqrt (q / (q - 1)) := by
    have hq0 : (0 : ℝ) ≤ q := by linarith
    have _ : 0 < Real.sqrt (q - 1) := Real.sqrt_pos.2 (by linarith)
    have _ : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
    rw [Real.sqrt_div' _ (by linarith : (0 : ℝ) ≤ q - 1),
      show c = Real.sqrt q * Real.sqrt (q - 1) from Real.sqrt_mul hq0 _]
    field_simp
    rw [Real.sq_sqrt hq0]
  have hinner (z : simplexTangent (Fin q)) : ⟪z, u⟫ = Real.sqrt (q / (q - 1)) * z.val i := by
    have h : ⟪z, u⟫ = c⁻¹ * ⟪z, modelCellRay i⟫ := by
      rw [Submodule.coe_inner, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right]
    rw [h, inner_modelCellRay, ← mul_assoc, hratio]
  set s := Real.sqrt (q / (q - 1)) * x.val i
  have hsub : translatedModelCell x i ⊆ {z | ⟪z, u⟫ ≤ s}ᶜ := by
    intro z hz
    have h := translatedModelCell_subset_setOf_val_lt hq x i hz
    simp only [mem_ofPred_eq] at h
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, hinner, s]
    exact mul_lt_mul_of_pos_left h (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith)))
  calc γ.real (translatedModelCell x i) ≤ γ.real {z | ⟪z, u⟫ ≤ s}ᶜ := measureReal_mono hsub
    _ = 1 - cdf (gaussianReal 0 1) s := by
      rw [measureReal_compl (measurableSet_le (by fun_prop) measurable_const), probReal_univ,
        Probability.measureReal_stdGaussian_setOf_inner_le hu]

/-- **Cells with a far apex have small measure.** For `2 ≤ q`, if the `i`-th coordinate of the
apexes `x_k` tends to `∞`, the standard Gaussian measure of the model cells `x_k + Ω^m_i` tends to
`0`. -/
theorem tendsto_measureReal_stdGaussian_translatedModelCell {q : ℕ} (hq : 2 ≤ q) {ι : Type*}
    {l : Filter ι} {x : ι → simplexTangent (Fin q)} (i : Fin q)
    (hx : Tendsto (fun k => (x k).val i) l atTop) :
    Tendsto (fun k => (stdGaussian (simplexTangent (Fin q))).real (translatedModelCell (x k) i))
      l (𝓝 0) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hpos : 0 < Real.sqrt (q / (q - 1)) := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  have hcdf : Tendsto (fun k => 1 - cdf (gaussianReal 0 1) (Real.sqrt (q / (q - 1)) * (x k).val i))
      l (𝓝 0) := by
    have h := (tendsto_cdf_atTop (gaussianReal 0 1)).comp (hx.const_mul_atTop hpos)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcdf
    (fun k => measureReal_nonneg) fun k => measureReal_stdGaussian_translatedModelCell_le hq _ i

end TauCeti
