/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.UniformIntegrable
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.StronglyMeasurable.CountablyValued

/-!
# Common simple approximation of compatible pairs of functions

Let `i₀ : X → Z` and `i₁ : Y → Z` be maps preserving zero, for instance the embeddings of the two
spaces of a compatible couple of Banach spaces into a common ambient space. Let `f₀ ∈ L^{p₀}(X)`
with `1 ≤ p₀ < ∞`, and let `f₁ : α → Y` be almost everywhere strongly measurable with
`i₀ ∘ f₀ = i₁ ∘ f₁` almost everywhere, so that the pair `(f₀, f₁)` takes its values in the
intersection of the fibres. This file approximates `f₀` and `f₁` by the *same* simple functions
with values in that intersection:

`MeasureTheory.MemLp.exists_compatible_simpleFunc_tendsto_eLpNorm_sub` gives simple functions
`uₙ : α → X` and `vₙ : α → Y` with `i₀ ∘ uₙ = i₁ ∘ vₙ` everywhere and supports of finite measure,
such that `uₙ → f₀` in `L^{p₀}` while `‖vₙ - f₁‖_{p₁} ≤ ‖f₁‖_{p₁} + 1/n` for every `1 ≤ p₁ ≤ ∞`.

At an infinite exponent `p₁` the second error need not tend to zero, since simple functions are not
dense in Banach-valued `L∞`. Its boundedness is what interpolation needs: an error that tends to
zero in the first endpoint norm and stays bounded in the second tends to zero in every norm
dominated by a geometric mean `‖g‖_{p₀}^{1-θ} ‖g‖_{p₁}^θ` of the two, `0 < θ < 1`, such as the
`L^{p_θ}` norm by Hölder's inequality. This is the density step for identifying the interpolation
spaces of a couple of Bochner spaces `L^{p₀}(X₀)` and `L^{p₁}(X₁)` with Bochner spaces of
interpolated fibres.

## Implementation notes

The approximants live on the sets `{‖f₀‖ ≥ 1/n}`, which have finite measure by Chebyshev's
inequality. On each of them the pair `(f₀, f₁)` is approximated uniformly outside a small set by a
simple function with values in the set `{(x, y) | i₀ x = i₁ y}`
(`MeasureTheory.AEStronglyMeasurable.exists_simpleFunc_measure_inter_dist_ge_lt`), which is then
cut down to the set where the uniform bound holds. Absolute continuity of the `L^{p₀}` norm of
`f₀` makes the discarded part small in `L^{p₀}`, and there the error in the second coordinate is
just `‖f₁‖`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Section 2.2 (interpolation of Bochner spaces).
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {α X Y Z F₀ F₁ : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [Zero Z]
  [FunLike F₀ X Z] [ZeroHomClass F₀ X Z] [FunLike F₁ Y Z] [ZeroHomClass F₁ Y Z]
  {i₀ : F₀} {i₁ : F₁}

/-- One approximation step on a set `B` of finite measure: compatible simple functions `u` and
`v`, vanishing outside a measurable `C ⊆ B` with `μ (B \ C) < δ`, are `ε`-close to `g₀` and `g₁`
on `C`. -/
private lemma exists_compatible_simpleFunc_step {g₀ : α → X} {g₁ : α → Y}
    (hg₀ : StronglyMeasurable g₀) (hg₁ : StronglyMeasurable g₁)
    (hc : ∀ᵐ x ∂μ, i₀ (g₀ x) = i₁ (g₁ x)) {B : Set α} (hB : MeasurableSet B) (hμB : μ B ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (C : Set α) (u : SimpleFunc α X) (v : SimpleFunc α Y), MeasurableSet C ∧ C ⊆ B ∧
      μ (B \ C) < δ ∧ (∀ x, i₀ (u x) = i₁ (v x)) ∧
      (∀ x ∈ C, ‖u x - g₀ x‖ < ε ∧ ‖v x - g₁ x‖ < ε) ∧ ∀ x ∉ C, u x = 0 ∧ v x = 0 := by
  set G : α → X × Y := fun x ↦ (g₀ x, g₁ x)
  have hG : StronglyMeasurable G := hg₀.prodMk hg₁
  -- Approximate the pair by a simple function with values in the fibre intersection.
  obtain ⟨φ, hφK, -, hφ⟩ := hG.aestronglyMeasurable.exists_simpleFunc_measure_inter_dist_ge_lt
    (K := {z : X × Y | i₀ z.1 = i₁ z.2}) hc hμB hε hδ
  set C := B ∩ {x | dist (G x) (φ x) < ε}
  have hC : MeasurableSet C := hB.inter <|
    measurableSet_lt (hG.dist φ.stronglyMeasurable).measurable measurable_const
  have hψ (x : α) : φ.restrict C x = C.indicator φ x := SimpleFunc.restrict_apply φ hC x
  have hBC : μ (B \ C) ≤ μ (B ∩ {x | ε ≤ dist (G x) (φ x)}) :=
    measure_mono fun x ⟨hxB, hxC⟩ ↦
      ⟨hxB, (le_of_not_gt fun h ↦ hxC ⟨hxB, h⟩ : ε ≤ dist (G x) (φ x))⟩
  refine ⟨C, (φ.restrict C).map Prod.fst, (φ.restrict C).map Prod.snd, hC, inter_subset_left,
    hBC.trans_lt hφ, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [SimpleFunc.map_apply, hψ]
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      rcases hφK ⟨x, rfl⟩ with h | h
      · simp [h]
      · exact h
    · simp [indicator_of_notMem hx]
  · simp only [SimpleFunc.map_apply, hψ, indicator_of_mem hx, ← dist_eq_norm]
    have h : dist (φ x) (G x) < ε := dist_comm (G x) (φ x) ▸ hx.2
    rw [Prod.dist_eq] at h
    exact ⟨(le_max_left _ _).trans_lt h, (le_max_right _ _).trans_lt h⟩
  · simp [hψ, indicator_of_notMem hx]

/-- The `Lᵖ` error of a function `w` vanishing outside `C ⊆ B` and `ε`-close to `g` on `C` is at
most the norm `ε μ(B)^{1/p}` of the uniform error plus the norm of `g` outside `C`. -/
private lemma eLpNorm_sub_le_of_forall_mem {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {w g : α → E} {B C : Set α} (hB : MeasurableSet B) (hC : MeasurableSet C) (hCB : C ⊆ B)
    (hw : AEStronglyMeasurable w μ) (hg : AEStronglyMeasurable g μ) (hp : 1 ≤ p) {ε : ℝ≥0}
    (hclose : ∀ x ∈ C, ‖w x - g x‖ < ε) (hoff : ∀ x ∉ C, w x = 0) :
    eLpNorm (w - g) p μ ≤ ε * μ B ^ (1 / p.toReal) + eLpNorm (Cᶜ.indicator g) p μ := by
  have hdec : w - g = C.indicator (w - g) - Cᶜ.indicator g := by
    ext x
    by_cases hx : x ∈ C
    · simp [hx]
    · simp [hx, hoff x hx]
  have hunif : eLpNorm (C.indicator (w - g)) p μ ≤ eLpNorm (B.indicator fun _ ↦ (ε : ℝ)) p μ := by
    refine eLpNorm_mono_eNorm ((hw.sub hg).indicator hC) fun x ↦ ?_
    by_cases hx : x ∈ C
    · simpa [hx, hCB hx, ← NNReal.coe_le_coe] using (hclose x hx).le
    · simp [hx]
  rw [hdec]
  refine (eLpNorm_sub_le hp).trans (add_le_add_left (hunif.trans ?_) _)
  simpa using eLpNorm_indicator_const_le (ε : ℝ) p hB.nullMeasurableSet

variable {p₀ p₁ : ℝ≥0∞}

/-- The approximation at level `n`: compatible simple functions vanishing outside the set
`{‖g₀‖ ≥ 1/n}`, whose errors are at most the `L^{p₀}` norm of `g₀` outside that set plus `2/n`,
respectively the `L^{p₁}` norm of `g₁` plus `1/n`. -/
private lemma exists_compatible_simpleFunc_level {g₀ : α → X} {g₁ : α → Y}
    (hg₀ : StronglyMeasurable g₀) (hg₁ : StronglyMeasurable g₁) (hg₀p : MemLp g₀ p₀ μ)
    (hp₀ : 1 ≤ p₀) (hp₀' : p₀ ≠ ∞) (hp₁ : 1 ≤ p₁) (hc : ∀ᵐ x ∂μ, i₀ (g₀ x) = i₁ (g₁ x))
    (n : ℕ) :
    ∃ (u : SimpleFunc α X) (v : SimpleFunc α Y), (∀ x, i₀ (u x) = i₁ (v x)) ∧
      μ (support u) < ∞ ∧ μ (support v) < ∞ ∧
      eLpNorm (⇑u - g₀) p₀ μ ≤
        eLpNorm ({x | (n : ℝ≥0∞)⁻¹ ≤ ‖g₀ x‖ₑ}ᶜ.indicator g₀) p₀ μ + 2 * (n : ℝ≥0∞)⁻¹ ∧
      eLpNorm (⇑v - g₁) p₁ μ ≤ eLpNorm g₁ p₁ μ + (n : ℝ≥0∞)⁻¹ := by
  -- The set `B = {‖g₀‖ ≥ 1/n}` has finite measure by Chebyshev's inequality.
  set B : Set α := {x | (n : ℝ≥0∞)⁻¹ ≤ ‖g₀ x‖ₑ}
  have hB : MeasurableSet B := measurableSet_le measurable_const hg₀.eNorm
  have hμB : μ B ≠ ∞ :=
    (hg₀p.meas_ge_lt_top'_eNorm (zero_lt_one.trans_le hp₀).ne' hp₀' (by simp) (by simp)).ne
  have hn : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)
  -- The tolerance `ε` keeps the uniform error on `B` below `1/n` in both norms, and sets of
  -- measure at most `δ` carry `L^{p₀}` mass of `g₀` at most `1/n`.
  have hM : μ B ^ (1 / p₀.toReal) + μ B ^ (1 / p₁.toReal) ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) hμB,
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hμB⟩
  obtain ⟨ε, hε0, hεM⟩ := ENNReal.exists_nnreal_pos_mul_lt hM hn
  obtain ⟨δ, hδ0, hδ⟩ := hg₀p.eLpNorm_indicator_le hp₀ hp₀' (pos_iff_ne_zero.2 hn)
  obtain ⟨C, u, v, hC, hCB, hμC, huv, hgood, hbad⟩ :=
    exists_compatible_simpleFunc_step hg₀ hg₁ hc hB hμB (NNReal.coe_pos.2 hε0) hδ0.ne'
  have hsupp {s : Set α} (hs : ∀ x ∉ C, x ∉ s) : μ s < ∞ :=
    (measure_mono fun x hx ↦ hCB (not_not.1 fun h ↦ hs x h hx)).trans_lt hμB.lt_top
  -- Outside `C` the first error is `g₀`, which splits into its parts off `B` and on `B \ C`.
  have hsplit : eLpNorm (Cᶜ.indicator g₀) p₀ μ ≤ eLpNorm (Bᶜ.indicator g₀) p₀ μ + (n : ℝ≥0∞)⁻¹ := by
    have hCc : Cᶜ = Bᶜ ∪ (B \ C) := by
      ext x
      by_cases hx : x ∈ B
      · simp [hx]
      · have hxC : x ∉ C := fun h ↦ hx (hCB h)
        simp [hx, hxC]
    rw [hCc, indicator_union_of_disjoint (disjoint_compl_left.mono_right sdiff_subset)]
    exact (eLpNorm_add_le hp₀).trans
      (add_le_add_right (hδ _ (hB.diff hC).nullMeasurableSet hμC.le) _)
  refine ⟨u, v, huv, hsupp fun x hx ↦ notMem_support.2 (hbad x hx).1,
    hsupp fun x hx ↦ notMem_support.2 (hbad x hx).2, ?_, ?_⟩
  · refine (eLpNorm_sub_le_of_forall_mem hB hC hCB u.aestronglyMeasurable hg₀.aestronglyMeasurable
      hp₀ (fun x hx ↦ (hgood x hx).1) fun x hx ↦ (hbad x hx).1).trans
      ((add_le_add (le_trans (by gcongr; exact le_self_add) hεM.le) hsplit).trans_eq ?_)
    ring
  · rw [add_comm]
    exact (eLpNorm_sub_le_of_forall_mem hB hC hCB v.aestronglyMeasurable hg₁.aestronglyMeasurable
      hp₁ (fun x hx ↦ (hgood x hx).2) fun x hx ↦ (hbad x hx).2).trans
      (add_le_add (le_trans (by gcongr; exact le_add_self) hεM.le)
        (eLpNorm_indicator_le _ hC.compl.nullMeasurableSet))

variable {f₀ : α → X} {f₁ : α → Y}

/-- **Common simple approximation of a compatible pair.** Let `i₀ : X → Z` and `i₁ : Y → Z`
preserve zero, let `f₀ ∈ L^{p₀}` with `1 ≤ p₀ < ∞`, and let `f₁` be almost everywhere strongly
measurable with `i₀ ∘ f₀ = i₁ ∘ f₁` almost everywhere. Then there are simple functions `uₙ`
and `vₙ` with `i₀ ∘ uₙ = i₁ ∘ vₙ` everywhere and supports of finite measure, such that
`uₙ → f₀` in `L^{p₀}` and `‖vₙ - f₁‖_{p₁} ≤ ‖f₁‖_{p₁} + 1/n` for any `1 ≤ p₁ ≤ ∞`. -/
theorem MemLp.exists_compatible_simpleFunc_tendsto_eLpNorm_sub (hf₀ : MemLp f₀ p₀ μ)
    (hp₀ : 1 ≤ p₀) (hp₀' : p₀ ≠ ∞) (hp₁ : 1 ≤ p₁) (hf₁ : AEStronglyMeasurable f₁ μ)
    (hc : ∀ᵐ x ∂μ, i₀ (f₀ x) = i₁ (f₁ x)) :
    ∃ (u : ℕ → SimpleFunc α X) (v : ℕ → SimpleFunc α Y), (∀ n x, i₀ (u n x) = i₁ (v n x)) ∧
      (∀ n, μ (support (u n)) < ∞ ∧ μ (support (v n)) < ∞) ∧
      Tendsto (fun n ↦ eLpNorm (⇑(u n) - f₀) p₀ μ) atTop (𝓝 0) ∧
      ∀ n, eLpNorm (⇑(v n) - f₁) p₁ μ ≤ eLpNorm f₁ p₁ μ + (n : ℝ≥0∞)⁻¹ := by
  -- Strongly measurable representatives `g₀` and `g₁`.
  set g₀ := hf₀.aestronglyMeasurable.mk f₀
  set g₁ := hf₁.mk f₁
  have hg₀ : StronglyMeasurable g₀ := hf₀.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg₀ : f₀ =ᵐ[μ] g₀ := hf₀.aestronglyMeasurable.ae_eq_mk
  have hfg₁ : f₁ =ᵐ[μ] g₁ := hf₁.ae_eq_mk
  have hg₀p : MemLp g₀ p₀ μ := hf₀.ae_eq hfg₀
  have hcg : ∀ᵐ x ∂μ, i₀ (g₀ x) = i₁ (g₁ x) := by
    filter_upwards [hc, hfg₀, hfg₁] with x hx h₀ h₁
    rwa [← h₀, ← h₁]
  choose u v huv hu hv hu₀ hv₁ using exists_compatible_simpleFunc_level hg₀
    hf₁.stronglyMeasurable_mk hg₀p hp₀ hp₀' hp₁ hcg
  refine ⟨u, v, huv, fun n ↦ ⟨hu n, hv n⟩, ?_, fun n ↦ ?_⟩
  · -- The part of `g₀` where `‖g₀‖ < 1/n` tends to zero in `L^{p₀}` by dominated convergence.
    have hoff : Tendsto (fun n : ℕ ↦
        eLpNorm ({x | (n : ℝ≥0∞)⁻¹ ≤ ‖g₀ x‖ₑ}ᶜ.indicator g₀) p₀ μ) atTop (𝓝 0) := by
      have := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (l := atTop) hp₀'
        (f := fun n : ℕ ↦ {x | (n : ℝ≥0∞)⁻¹ ≤ ‖g₀ x‖ₑ}ᶜ.indicator g₀) (g := 0)
        (.of_forall fun n ↦ hg₀.aestronglyMeasurable.indicator
          (measurableSet_le measurable_const hg₀.eNorm).compl) hg₀p (C := 1)
        (.of_forall fun n ↦ .of_forall fun x ↦ by simpa using eNorm_indicator_le_eNorm_self _ _)
        (.of_forall fun x ↦ ?_)
      · simpa using this
      by_cases hx : g₀ x = 0
      · simp [hx]
      obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt (eNorm_ne_zero.2 hx)
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      have hxB : (n : ℝ≥0∞)⁻¹ ≤ ‖g₀ x‖ₑ :=
        le_trans (ENNReal.inv_le_inv' (by exact_mod_cast hn)) hN.le
      simp [hxB]
    have hlim : Tendsto (fun n : ℕ ↦ eLpNorm ({x | (n : ℝ≥0∞)⁻¹ ≤ ‖g₀ x‖ₑ}ᶜ.indicator g₀) p₀ μ +
        2 * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      simpa using hoff.add (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
        (.inr ENNReal.ofNat_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ ?_
    rw [eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub hfg₀)]
    exact hu₀ n
  · rw [eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub hfg₁), eLpNorm_congr_ae hfg₁]
    exact hv₁ n

end MeasureTheory
