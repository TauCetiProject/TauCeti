/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Scheffé's lemma

Let `f i` be nonnegative integrable functions converging almost everywhere to an integrable
function `g`. Pointwise convergence alone does not give convergence in `L¹`: mass may escape to
infinity or concentrate on small sets. Scheffé's lemma says that this is the only obstruction:
if moreover the integrals converge, `∫ f i → ∫ g`, then `∫ ‖f i - g‖ → 0`
(`MeasureTheory.tendsto_integral_norm_sub_of_tendsto_integral`).

The proof writes `‖x - y‖ = (x - y) + 2 max (y - x) 0`. The integral of the first term tends to
zero by assumption. The second term tends to zero pointwise and, since `f i ≥ 0`, it is dominated
by `‖g‖`, so its integral tends to zero by dominated convergence.

Scheffé's lemma gives a form of dominated convergence in which the dominating functions move
(`MeasureTheory.tendsto_integral_norm_of_norm_le_of_tendsto_integral`): along a countably
generated filter, if eventually the `f i` are almost everywhere strongly measurable, the `g i`
are integrable and `‖f i‖ ≤ g i` almost everywhere, if `f i → 0` and `g i → G` almost everywhere
for an integrable `G`, and if `∫ g i → ∫ G`, then `∫ ‖f i‖ → 0`. Indeed
`‖f i‖ ≤ min ‖f i‖ (max G 0) + ‖g i - G‖`; the first term is dominated by `‖G‖` and the second
tends to zero in `L¹` by Scheffé's lemma.

For the counting measure, Scheffé's lemma is a statement about series
(`TauCeti.tendsto_tsum_norm_sub_of_tendsto_tsum`): for probability distributions on a discrete
space, pointwise convergence of the masses implies convergence in total variation. The same proof,
with dominated convergence for series, gives it along every filter, countably generated or not.

## References

* H. Scheffé, *A useful convergence theorem for probability distributions*, Ann. Math. Statist.
  **18** (1947), 434–438.
-/

public section

open Filter Topology

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Scheffé's lemma.** If nonnegative integrable functions `f i` converge almost everywhere to an
integrable function `g` and their integrals converge to the integral of `g`, then `f i` converges
to `g` in `L¹`: `∫ ‖f i - g‖ → 0`. -/
theorem tendsto_integral_norm_sub_of_tendsto_integral {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → α → ℝ} {g : α → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hg : Integrable g μ) (hf₀ : ∀ i, 0 ≤ᵐ[μ] f i)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun i ↦ f i a) l (𝓝 (g a)))
    (hint : Tendsto (fun i ↦ ∫ a, f i a ∂μ) l (𝓝 (∫ a, g a ∂μ))) :
    Tendsto (fun i ↦ ∫ a, ‖f i a - g a‖ ∂μ) l (𝓝 0) := by
  -- The negative part `max (g - f i) 0` of `f i - g` is dominated by `‖g‖`, as `f i ≥ 0`, and
  -- tends to zero almost everywhere.
  have hpos (i : ι) : Integrable (fun a ↦ max (g a - f i a) 0) μ := (hg.sub (hf i)).pos_part
  have hneg : Tendsto (fun i ↦ ∫ a, max (g a - f i a) 0 ∂μ) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (fun a ↦ ‖g a‖)
      (Eventually.of_forall fun i ↦ (hpos i).aestronglyMeasurable)
      (Eventually.of_forall fun i ↦ (hf₀ i).mono fun a (ha : 0 ≤ f i a) ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
        exact max_le (by linarith [le_abs_self (g a)]) (abs_nonneg _))
      hg.norm (hlim.mono fun a ha ↦ by
        simpa using (tendsto_const_nhds.sub ha).max (tendsto_const_nhds (x := (0 : ℝ))))
    simpa using h
  -- `‖f i - g‖ = (f i - g) + 2 max (g - f i) 0`.
  have hsplit (i : ι) : ∫ a, ‖f i a - g a‖ ∂μ =
      (∫ a, f i a ∂μ - ∫ a, g a ∂μ) + 2 * ∫ a, max (g a - f i a) 0 ∂μ := by
    have hsub : Integrable (fun a ↦ f i a - g a) μ := (hf i).sub hg
    rw [← integral_sub (hf i) hg, ← integral_const_mul, ← integral_add hsub ((hpos i).const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    simp only [Real.norm_eq_abs]
    rcases le_total (f i a) (g a) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
  simp_rw [hsplit]
  simpa using (hint.sub_const (∫ a, g a ∂μ)).add (hneg.const_mul 2)

/-- Dominated convergence with moving bounds, with the hypotheses at every index. -/
private theorem tendsto_integral_norm_of_norm_le_of_tendsto_integral_of_forall {E ι : Type*}
    [NormedAddCommGroup E] {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → E}
    {g : ι → α → ℝ} {G : α → ℝ} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : ∀ i, Integrable (g i) μ) (hG : Integrable G μ) (hfg : ∀ i, ∀ᵐ a ∂μ, ‖f i a‖ ≤ g i a)
    (hf_lim : ∀ᵐ a ∂μ, Tendsto (fun i ↦ f i a) l (𝓝 0))
    (hg_lim : ∀ᵐ a ∂μ, Tendsto (fun i ↦ g i a) l (𝓝 (G a)))
    (hint : Tendsto (fun i ↦ ∫ a, g i a ∂μ) l (𝓝 (∫ a, G a ∂μ))) :
    Tendsto (fun i ↦ ∫ a, ‖f i a‖ ∂μ) l (𝓝 0) := by
  -- The truncations `min ‖f i‖ (max G 0)` are dominated by `‖G‖` and tend to zero.
  have hbound (i : ι) (a : α) : ‖min ‖f i a‖ (max (G a) 0)‖ ≤ ‖G a‖ := by
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (le_max_right _ _))]
    exact (min_le_right _ _).trans (max_le (Real.le_norm_self _) (norm_nonneg _))
  have hmin (i : ι) : Integrable (fun a ↦ min ‖f i a‖ (max (G a) 0)) μ :=
    hG.norm.mono' ((hf i).norm.inf (hG.aestronglyMeasurable.sup aestronglyMeasurable_const))
      (.of_forall (hbound i))
  have hmin_lim : Tendsto (fun i ↦ ∫ a, min ‖f i a‖ (max (G a) 0) ∂μ) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (fun a ↦ ‖G a‖)
      (.of_forall fun i ↦ (hmin i).aestronglyMeasurable)
      (.of_forall fun i ↦ .of_forall (hbound i))
      hG.norm (hf_lim.mono fun a ha ↦ by
        simpa using ha.norm.min (tendsto_const_nhds (x := max (G a) 0)))
    simpa using h
  have hsch := tendsto_integral_norm_sub_of_tendsto_integral hg hG
    (fun i ↦ (hfg i).mono fun a ha ↦ (norm_nonneg _).trans ha) hg_lim hint
  refine squeeze_zero (fun i ↦ integral_nonneg fun a ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa only [add_zero] using hmin_lim.add hsch)
  have hsub : Integrable (fun a ↦ ‖g i a - G a‖) μ := ((hg i).sub hG).norm
  refine (integral_mono_ae ((hg i).mono' (hf i) (hfg i)).norm ((hmin i).add hsub)
    ((hfg i).mono fun a ha ↦ ?_)).trans_eq (integral_add (hmin i) hsub)
  -- If `‖f i‖ > max G 0`, then `‖f i‖ ≤ g i ≤ G + ‖g i - G‖`.
  simp only [Pi.add_apply]
  rcases le_total ‖f i a‖ (max (G a) 0) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [min_eq_right h, Real.norm_eq_abs]
    linarith [le_abs_self (g i a - G a), le_max_left (G a) 0]

/-- **Dominated convergence with moving bounds.** Let `l` be a countably generated filter. Let
`f i`, `g i` be functions such that eventually along `l` the `f i` are almost everywhere strongly
measurable, the `g i` are integrable and `‖f i‖ ≤ g i` almost everywhere. If `f i → 0` almost
everywhere, `g i` converges almost everywhere to an integrable function `G`, and `∫ g i → ∫ G`,
then `∫ ‖f i‖ → 0`. -/
theorem tendsto_integral_norm_of_norm_le_of_tendsto_integral {E ι : Type*}
    [NormedAddCommGroup E] {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → E}
    {g : ι → α → ℝ} {G : α → ℝ} (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hg : ∀ᶠ i in l, Integrable (g i) μ) (hG : Integrable G μ)
    (hfg : ∀ᶠ i in l, ∀ᵐ a ∂μ, ‖f i a‖ ≤ g i a)
    (hf_lim : ∀ᵐ a ∂μ, Tendsto (fun i ↦ f i a) l (𝓝 0))
    (hg_lim : ∀ᵐ a ∂μ, Tendsto (fun i ↦ g i a) l (𝓝 (G a)))
    (hint : Tendsto (fun i ↦ ∫ a, g i a ∂μ) l (𝓝 (∫ a, G a ∂μ))) :
    Tendsto (fun i ↦ ∫ a, ‖f i a‖ ∂μ) l (𝓝 0) := by
  -- Restrict the index to the set `s ∈ l` on which the hypotheses hold.
  let s := {i | AEStronglyMeasurable (f i) μ ∧ Integrable (g i) μ ∧ ∀ᵐ a ∂μ, ‖f i a‖ ≤ g i a}
  have hs : Set.range ((↑) : s → ι) ∈ l := by
    rw [Subtype.range_coe]
    exact hf.and (hg.and hfg)
  rw [← map_comap_of_mem hs, tendsto_map'_iff]
  exact tendsto_integral_norm_of_norm_le_of_tendsto_integral_of_forall
    (fun i ↦ i.property.1) (fun i ↦ i.property.2.1) hG (fun i ↦ i.property.2.2)
    (hf_lim.mono fun a ha ↦ ha.comp tendsto_comap)
    (hg_lim.mono fun a ha ↦ ha.comp tendsto_comap) (hint.comp tendsto_comap)

end MeasureTheory

namespace TauCeti

/-- **Scheffé's lemma for series.** If nonnegative summable families `f i` converge pointwise to a
summable family `g` and their sums converge to the sum of `g`, then `∑' a, ‖f i a - g a‖ → 0`. -/
theorem tendsto_tsum_norm_sub_of_tendsto_tsum {α ι : Type*} {l : Filter ι}
    {f : ι → α → ℝ} {g : α → ℝ} (hf : ∀ i, Summable (f i)) (hg : Summable g)
    (hf₀ : ∀ i a, 0 ≤ f i a) (hlim : ∀ a, Tendsto (fun i ↦ f i a) l (𝓝 (g a)))
    (hsum : Tendsto (fun i ↦ ∑' a, f i a) l (𝓝 (∑' a, g a))) :
    Tendsto (fun i ↦ ∑' a, ‖f i a - g a‖) l (𝓝 0) := by
  -- The negative part `max (g - f i) 0` of `f i - g` is dominated by `‖g‖` and tends to zero.
  have hbound (i : ι) (a : α) : ‖max (g a - f i a) 0‖ ≤ ‖g a‖ := by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (hf₀ i a)).trans (Real.le_norm_self _)) (norm_nonneg _)
  have hneg : Tendsto (fun i ↦ ∑' a, max (g a - f i a) 0) l (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hg.norm
      (fun a ↦ (tendsto_const_nhds.sub (hlim a)).max (tendsto_const_nhds (x := (0 : ℝ))))
      (.of_forall hbound)
  -- `‖f i - g‖ = (f i - g) + 2 max (g - f i) 0`.
  have hsplit (i : ι) : ∑' a, ‖f i a - g a‖ =
      (∑' a, f i a - ∑' a, g a) + 2 * ∑' a, max (g a - f i a) 0 := by
    rw [← (hf i).tsum_sub hg, ← tsum_mul_left,
      ← ((hf i).sub hg).tsum_add ((hg.norm.of_norm_bounded (hbound i)).mul_left 2)]
    refine tsum_congr fun a ↦ ?_
    rw [Real.norm_eq_abs]
    grind
  simp_rw [hsplit]
  simpa using (hsum.sub_const (∑' a, g a)).add (hneg.const_mul 2)

end TauCeti
