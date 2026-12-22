/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Weak-* limits of bounded sequences in `L∞`

A sequence of real functions `uₖ` with values in a fixed interval `[a, b]` need not have an almost
everywhere convergent subsequence (think of `sin (k x)` on `[0, 2π]`), but it has a weak-*
convergent one. This file records that compactness in the form used to pass zero-order
coefficients of differential equations to a limit.

* **Weak-* limits keep interval bounds** (`MeasureTheory.ae_mem_Icc_of_tendsto_setIntegral`): if
  `∫ₛ uᵢ → ∫ₛ v` on every set of finite measure and eventually `uᵢ ∈ [a, b]` almost everywhere,
  then `v ∈ [a, b]` almost everywhere.
* **Weak-* times strong convergence**
  (`MeasureTheory.tendsto_integral_mul_of_tendsto_integral_mul_of_tendsto_eLpNorm`): if
  `|uᵢ| ≤ C` eventually, `∫ uᵢ g → ∫ v g` and `gᵢ → g` in `L¹`, then `∫ uᵢ gᵢ → ∫ v g`.
* **Compactness** (`MeasureTheory.exists_subseq_tendsto_integral_mul_of_ae_mem_Icc`): on a
  separable σ-finite measure space, a sequence of functions with values almost everywhere in
  `[a, b]` has a subsequence `u ∘ φ` and a limit `v` with values almost everywhere in `[a, b]`
  such that `∫ u (φ k) gₖ → ∫ v g` whenever `gₖ → g` in `L¹`.

The compactness is the sequential Banach–Alaoglu theorem in `L∞ = (L¹)⋆`
(`MeasureTheory.Lp.exists_strictMono_tendsto_integral_mul_of_eLpNorm_le`).

For a differential operator `L u = tr (A ∘ D²u) + c u` the zero-order coefficients `cₖ` of a
sequence of problems are only bounded, so they are passed to the limit in this weak-* sense, while
the solutions `uₖ` converge strongly in `Lᵖ` by a compact embedding. Testing against `ψ ∈ Lᵖ'`,
`cₖ uₖ ψ` then converges to `c u ψ` in the sense of integrals, because `uₖ ψ → u ψ` in `L¹`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Corollary 3.30 and Proposition 3.13 (iv).
-/

public section

open Filter Topology Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- **Weak-* limits keep interval bounds.** If `∫ₛ uᵢ → ∫ₛ v` on every set `s` of finite measure
and eventually the functions `uᵢ` are almost everywhere in `[a, b]`, then so is `v`. -/
theorem ae_mem_Icc_of_tendsto_setIntegral [SigmaFinite μ] {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → α → ℝ} {v : α → ℝ} {a b : ℝ}
    (hu : ∀ᶠ i in l, AEStronglyMeasurable (u i) μ ∧ ∀ᵐ x ∂μ, u i x ∈ Icc a b)
    (hv : ∀ s, MeasurableSet s → μ s < ∞ → IntegrableOn v s μ)
    (hlim : ∀ s, MeasurableSet s → μ s < ∞ →
      Tendsto (fun i => ∫ x in s, u i x ∂μ) l (𝓝 (∫ x in s, v x ∂μ))) :
    ∀ᵐ x ∂μ, v x ∈ Icc a b := by
  -- On a set of finite measure, the bounds pass from `∫ₛ uᵢ` to its limit `∫ₛ v`.
  have hbound (s : Set α) (hs : MeasurableSet s) (hμs : μ s < ∞) :
      μ.real s * a ≤ ∫ x in s, v x ∂μ ∧ ∫ x in s, v x ∂μ ≤ μ.real s * b := by
    have hev : ∀ᶠ i in l,
        μ.real s * a ≤ ∫ x in s, u i x ∂μ ∧ ∫ x in s, u i x ∂μ ≤ μ.real s * b := by
      filter_upwards [hu] with i ⟨hmeas, hi⟩
      have hint : IntegrableOn (u i) s μ :=
        Measure.integrableOn_of_bounded (M := max |a| |b|) hμs.ne hmeas
          (ae_restrict_of_ae (hi.mono fun x hx => abs_le_max_abs_abs hx.1 hx.2))
      refine ⟨?_, ?_⟩
      · rw [← smul_eq_mul, ← setIntegral_const]
        exact setIntegral_mono_ae_restrict (integrableOn_const hμs.ne) hint
          (ae_restrict_of_ae (hi.mono fun x hx => hx.1))
      · rw [← smul_eq_mul, ← setIntegral_const]
        exact setIntegral_mono_ae_restrict hint (integrableOn_const hμs.ne)
          (ae_restrict_of_ae (hi.mono fun x hx => hx.2))
    exact ⟨ge_of_tendsto (hlim s hs hμs) (hev.mono fun _ h => h.1),
      le_of_tendsto (hlim s hs hμs) (hev.mono fun _ h => h.2)⟩
  have ha : 0 ≤ᵐ[μ] fun x => v x - a :=
    ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun s hs hμs => (hv s hs hμs).sub (integrableOn_const hμs.ne)) fun s hs hμs => by
        rw [integral_sub (hv s hs hμs) (integrableOn_const hμs.ne), setIntegral_const,
          smul_eq_mul, sub_nonneg]
        exact (hbound s hs hμs).1
  have hb : 0 ≤ᵐ[μ] fun x => b - v x :=
    ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun s hs hμs => (integrableOn_const hμs.ne).sub (hv s hs hμs)) fun s hs hμs => by
        rw [integral_sub (integrableOn_const hμs.ne) (hv s hs hμs), setIntegral_const,
          smul_eq_mul, sub_nonneg]
        exact (hbound s hs hμs).2
  filter_upwards [ha, hb] with x hxa hxb
  exact ⟨sub_nonneg.1 hxa, sub_nonneg.1 hxb⟩

/-- **Weak-* times strong convergence.** If the functions `uᵢ` are eventually bounded by `C`
almost everywhere and `∫ uᵢ g → ∫ v g` for one integrable `g`, then `∫ uᵢ gᵢ → ∫ v g` for every
family `gᵢ → g` in `L¹`. For a fixed multiplier this is
`MeasureTheory.tendsto_integral_mul_of_tendsto_eLpNorm`. -/
theorem tendsto_integral_mul_of_tendsto_integral_mul_of_tendsto_eLpNorm {ι : Type*}
    {l : Filter ι} {u : ι → α → ℝ} {v : α → ℝ} {C : ℝ}
    (hu : ∀ᶠ i in l, AEStronglyMeasurable (u i) μ ∧ ∀ᵐ x ∂μ, |u i x| ≤ C)
    {g : ι → α → ℝ} {g₀ : α → ℝ} (hg₀ : Integrable g₀ μ)
    (hlim : Tendsto (fun i => ∫ x, u i x * g₀ x ∂μ) l (𝓝 (∫ x, v x * g₀ x ∂μ)))
    (hg : Tendsto (fun i => eLpNorm (g i - g₀) 1 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, u i x * g i x ∂μ) l (𝓝 (∫ x, v x * g₀ x ∂μ)) := by
  -- Eventually `gᵢ - g` is integrable, since its `L¹` norm is finite.
  have hint : ∀ᶠ i in l, Integrable (g i - g₀) μ :=
    (hg.eventually (gt_mem_nhds zero_lt_one)).mono fun i hi =>
      memLp_one_iff_integrable.1
        ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (hi.trans ENNReal.one_lt_top))
  -- The error `∫ uᵢ (gᵢ - g)` is at most `C ‖gᵢ - g‖₁`.
  have herr : Tendsto (fun i => ∫ x, u i x * (g i - g₀) x ∂μ) l (𝓝 0) := by
    have hC : Tendsto (fun i => C * (eLpNorm (g i - g₀) 1 μ).toReal) l (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hg).const_mul C
    refine squeeze_zero_norm' ?_ hC
    filter_upwards [hu, hint] with i hui hgi
    calc ‖∫ x, u i x * (g i - g₀) x ∂μ‖ ≤ ∫ x, C * ‖(g i - g₀) x‖ ∂μ :=
          norm_integral_le_of_norm_le (hgi.norm.const_mul C) (hui.2.mono fun x hx => by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      _ = C * (eLpNorm (g i - g₀) 1 μ).toReal := by
          rw [integral_const_mul, integral_norm_eq_lintegral_eNorm hgi.aestronglyMeasurable,
            eLpNorm_one_eq_lintegral_eNorm hgi.aestronglyMeasurable]
  have hsum := hlim.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hu, hint] with i hui hgi
  have hb : ∀ᵐ x ∂μ, ‖u i x‖ ≤ C := hui.2.mono fun x hx => by rwa [Real.norm_eq_abs]
  rw [← integral_add (hg₀.bdd_mul hui.1 hb) (hgi.bdd_mul hui.1 hb)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply]
  ring

/-- **Weak-* compactness of bounded sequences.** On a separable σ-finite measure space, let the
functions `uₖ` take values almost everywhere in `[a, b]`. There are a subsequence `u ∘ φ` and a
function `v` with values almost everywhere in `[a, b]` such that `∫ u (φ k) gₖ → ∫ v g` for every
sequence `gₖ → g` in `L¹`. In particular `∫ u (φ k) g → ∫ v g` for every integrable `g`. -/
theorem exists_subseq_tendsto_integral_mul_of_ae_mem_Icc [SigmaFinite μ] [IsSeparable μ]
    {u : ℕ → α → ℝ} (hu : ∀ k, AEStronglyMeasurable (u k) μ) {a b : ℝ}
    (hab : ∀ k, ∀ᵐ x ∂μ, u k x ∈ Icc a b) :
    ∃ v : α → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ AEStronglyMeasurable v μ ∧
      (∀ᵐ x ∂μ, v x ∈ Icc a b) ∧ ∀ (g : ℕ → α → ℝ) (g₀ : α → ℝ), Integrable g₀ μ →
        Tendsto (fun k => eLpNorm (g k - g₀) 1 μ) atTop (𝓝 0) →
        Tendsto (fun k => ∫ x, u (φ k) x * g k x ∂μ) atTop (𝓝 (∫ x, v x * g₀ x ∂μ)) := by
  set C : ℝ := max |a| |b|
  have habs (k : ℕ) : ∀ᵐ x ∂μ, |u k x| ≤ C :=
    (hab k).mono fun x hx => abs_le_max_abs_abs hx.1 hx.2
  have hnorm (k : ℕ) : eLpNorm (u k) ∞ μ ≤ C.toNNReal := by
    rw [eLpNorm_exponent_top (hu k), ENNReal.ofNNReal_toNNReal]
    exact eLpNormEssSup_le_of_ae_bound ((habs k).mono fun x hx => by rwa [Real.norm_eq_abs])
  obtain ⟨H, -, φ, hφ, hH⟩ :=
    Lp.exists_strictMono_tendsto_integral_mul_of_eLpNorm_le (p := ∞) (q := 1) ENNReal.one_ne_top
      C.toNNReal hnorm
  -- Weak-* convergence against integrable functions, not only against classes in `L¹`.
  have hweak (g : α → ℝ) (hg : Integrable g μ) :
      Tendsto (fun k => ∫ x, u (φ k) x * g x ∂μ) atTop (𝓝 (∫ x, H x * g x ∂μ)) := by
    have hcongr (w : α → ℝ) : ∫ x, w x * (hg.toL1 g : α → ℝ) x ∂μ = ∫ x, w x * g x ∂μ :=
      integral_congr_ae ((Integrable.coeFn_toL1 hg).mono fun x hx => by simp only [hx])
    simpa only [hcongr] using hH (hg.toL1 g)
  refine ⟨H, φ, hφ, Lp.aestronglyMeasurable H, ?_, fun g g₀ hg₀ hg =>
    tendsto_integral_mul_of_tendsto_integral_mul_of_tendsto_eLpNorm
      (Eventually.of_forall fun k => ⟨hu _, habs _⟩) hg₀ (hweak g₀ hg₀) hg⟩
  -- Testing against indicators of sets of finite measure keeps the interval bounds.
  refine ae_mem_Icc_of_tendsto_setIntegral (l := atTop) (u := fun k => u (φ k))
    (Eventually.of_forall fun k => ⟨hu _, hab _⟩)
    (fun s _ hμs => by
      have : Fact (μ s < ∞) := ⟨hμs⟩
      exact ((Lp.memLp H).restrict s).integrable le_top) fun s hs hμs => ?_
  have hind : Integrable (s.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_indicator_iff hs).2 (integrableOn_const hμs.ne)
  have hset (w : α → ℝ) : ∫ x, w x * s.indicator (fun _ => (1 : ℝ)) x ∂μ = ∫ x in s, w x ∂μ := by
    rw [← integral_indicator hs]
    congr 1
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  simpa only [hset] using hweak _ hind

end MeasureTheory
