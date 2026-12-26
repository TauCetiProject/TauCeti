/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Lower semicontinuity and local mean bounds for Lebesgue integrals

This file records three general results combining lower semicontinuity with extended-real Lebesgue
integration:

* `TauCeti.lowerSemicontinuousAt_lintegral`: a parameter-dependent Fatou lemma showing that
  `x ↦ ∫⁻ p, F x p ∂ρ` is lower semicontinuous at `x₀` whenever `𝓝 x₀` is countably generated,
  each `F x` is a.e. measurable, and `F · p` is a.e. lower semicontinuous at `x₀`.
* `TauCeti.lintegral_le_liminf_of_forall_le_liminf`: Fatou's lemma along an arbitrary filter, for
  extended-real functions `F i` that depend on functions `f i` converging in `L¹`.
* `LowerSemicontinuousAt.le_of_setLIntegral_le`: if `ν` is finite on some neighborhood of `b` and
  positive on nonempty open sets, and a function `A` lower semicontinuous at `b` satisfies
  `∫⁻ t in S, A t ∂ν ≤ C * ν S` for all sufficiently small open neighborhoods `S` of `b`,
  then `A b ≤ C`.
* `LowerSemicontinuousAt.lintegral_mul_eq_top`: if the weight `W` has infinite integral over every
  neighborhood of `b`, and `A` is lower semicontinuous at `b` with `A b ≠ 0`, then
  `∫⁻ t, W t * A t ∂ν = ∞`.

## References

* L. Alpöge, Lean formalization of the Riemann hypothesis for Dirichlet `L`-functions,
  `New.lowerSemicontinuousAt_lintegral` and `New.le_of_setLIntegral_le` in
  `src/Lib/General/Measure/FibreMeasure.lean`,
  <https://github.com/leanprover-community/riemann-hypothesis/tree/dba5aded4bf7>.
-/

public section

open MeasureTheory Measure Filter Topology Set ENNReal

namespace TauCeti

/-- Fatou's lemma with a parameter: if `𝓝 x₀` is countably generated, `F x` is a.e. measurable for
every `x`, and `F · p` is lower semicontinuous at `x₀` for almost every `p`, then
`x ↦ ∫⁻ p, F x p ∂ρ` is lower semicontinuous at `x₀`. -/
theorem lowerSemicontinuousAt_lintegral {X P : Type*} [TopologicalSpace X] [MeasurableSpace P]
    {ρ : Measure P} {F : X → P → ℝ≥0∞} {x₀ : X} [IsCountablyGenerated (𝓝 x₀)]
    (h_meas : ∀ x : X, AEMeasurable (F x) ρ)
    (h_lsc : ∀ᵐ p : P ∂ρ, LowerSemicontinuousAt (F · p) x₀) :
    LowerSemicontinuousAt (fun x : X ↦ ∫⁻ p : P, F x p ∂ρ) x₀ := by
  rw [lowerSemicontinuousAt_iff_le_liminf]
  calc
    ∫⁻ p, F x₀ p ∂ρ ≤ ∫⁻ p, liminf (F · p) (𝓝 x₀) ∂ρ :=
      lintegral_mono_ae (h_lsc.mono fun _ ↦ lowerSemicontinuousAt_iff_le_liminf.1)
    _ ≤ liminf (fun x ↦ ∫⁻ p, F x p ∂ρ) (𝓝 x₀) := lintegral_liminf_le' h_meas

/-- **Fatou's lemma along an arbitrary filter, under `L¹` convergence.** Let `∫⁻ ‖f i - g‖ₑ → 0`
along a filter `l`, where eventually all `f i` are a.e. strongly measurable, and let the `F i` be
a.e. measurable. If, along every filter `l'` with these two properties, `G ≤ liminf F i` holds
almost everywhere, then `∫⁻ G ≤ liminf ∫⁻ F i` along `l`. The filter `l` need not be countably
generated; typically `F i = T (f i)` and `G = T g` for an operator `T` that is lower semicontinuous
under `L¹` convergence. -/
theorem lintegral_le_liminf_of_forall_le_liminf {ι X Y : Type*} [MeasurableSpace X]
    {μ : Measure X} [SeminormedAddCommGroup Y] {l : Filter ι} {f : ι → X → Y} {g : X → Y}
    {F : ι → X → ℝ≥0∞} {G : X → ℝ≥0∞} (hF : ∀ i, AEMeasurable (F i) μ)
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hfg : Tendsto (fun i ↦ ∫⁻ x, ‖f i x - g x‖ₑ ∂μ) l (𝓝 0))
    (hle : ∀ l' : Filter ι, (∀ᶠ i in l', AEStronglyMeasurable (f i) μ) →
      Tendsto (fun i ↦ ∫⁻ x, ‖f i x - g x‖ₑ ∂μ) l' (𝓝 0) →
        ∀ᵐ x ∂μ, G x ≤ liminf (F · x) l') :
    ∫⁻ x, G x ∂μ ≤ liminf (fun i ↦ ∫⁻ x, F i x ∂μ) l := by
  -- Fatou's lemma needs a countably generated filter: pass from `l` to the larger filter `l'`.
  let l' := Filter.comap (fun i ↦ ∫⁻ x, ‖f i x - g x‖ₑ ∂μ) (𝓝 0) ⊓
    𝓟 {i | AEStronglyMeasurable (f i) μ}
  have hl : l ≤ l' := le_inf hfg.le_comap (Filter.le_principal_iff.2 hf)
  calc ∫⁻ x, G x ∂μ
      ≤ ∫⁻ x, liminf (F · x) l' ∂μ :=
        lintegral_mono_ae (hle l' (Filter.mem_inf_of_right (Filter.mem_principal_self _))
          (Filter.tendsto_comap.mono_left inf_le_left))
    _ ≤ liminf (fun i ↦ ∫⁻ x, F i x ∂μ) l' := lintegral_liminf_le' hF
    _ ≤ liminf (fun i ↦ ∫⁻ x, F i x ∂μ) l := liminf_le_liminf_of_le hl

/-- Let `ν` be finite on some neighborhood of `b` and positive on nonempty open sets.
A function that is lower semicontinuous at `b`, and whose mean for `ν` over every open set
contained in some fixed neighborhood of `b` is at most `C`, is at most `C` at `b`. -/
theorem _root_.LowerSemicontinuousAt.le_of_setLIntegral_le {B : Type*} [TopologicalSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B] {ν : Measure B} [ν.IsOpenPosMeasure]
    {A : B → ℝ≥0∞} {b : B} {C : ℝ≥0∞} (hA : LowerSemicontinuousAt A b)
    (hν : ν.FiniteAtFilter (𝓝 b))
    (h_mean : ∀ᶠ S : Set B in (𝓝 b).smallSets, IsOpen S → ∫⁻ t : B in S, A t ∂ν ≤ C * ν S) :
    A b ≤ C := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  obtain ⟨S, ⟨hb, hS_open⟩, hS_mean, hS_lt, hS_fin⟩ : ∃ S : Set B, (b ∈ S ∧ IsOpen S) ∧
      (IsOpen S → ∫⁻ t in S, A t ∂ν ≤ C * ν S) ∧ S ⊆ {t | c < A t} ∧ ν S < ∞ :=
    (h_mean.and ((eventually_smallSets_subset.2 (hA c hc)).and
      hν.eventually)).exists_mem_basis_of_smallSets (nhds_basis_opens b)
  refine (ENNReal.mul_le_mul_iff_left (hS_open.measure_ne_zero ν ⟨b, hb⟩) hS_fin.ne).1 ?_
  calc
    c * ν S = ∫⁻ _ in S, c ∂ν := (setLIntegral_const S c).symm
    _ ≤ ∫⁻ t in S, A t ∂ν := setLIntegral_mono' hS_open.measurableSet fun t ht ↦ (hS_lt ht).le
    _ ≤ C * ν S := hS_mean hS_open

/-- If the weight `W` has infinite integral over every neighborhood of `b`, its integral against a
function that is lower semicontinuous and nonzero at `b` is infinite. For an integral over a set
`S`, apply this to the restriction of the measure to `S`. -/
theorem _root_.LowerSemicontinuousAt.lintegral_mul_eq_top {B : Type*} [TopologicalSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B] {ν : Measure B} {W A : B → ℝ≥0∞} {b : B}
    (hA : LowerSemicontinuousAt A b) (hb : A b ≠ 0)
    (hW : ∀ S ∈ 𝓝 b, ∫⁻ t in S, W t ∂ν = ∞) : ∫⁻ t, W t * A t ∂ν = ∞ := by
  obtain ⟨c, hc₀, hc⟩ := exists_between (pos_iff_ne_zero.2 hb)
  obtain ⟨S, hS, hS_open, hbS⟩ := mem_nhds_iff.1 (hA c hc)
  rw [eq_top_iff]
  calc ∞ = (∫⁻ t in S, W t ∂ν) * c := by
        rw [hW S (hS_open.mem_nhds hbS), ENNReal.top_mul hc₀.ne']
    _ = ∫⁻ t in S, W t * c ∂ν := (lintegral_mul_const' _ _ hc.ne_top).symm
    _ ≤ ∫⁻ t in S, W t * A t ∂ν := setLIntegral_mono' hS_open.measurableSet fun t ht ↦ by
        gcongr
        exact (hS ht).le
    _ ≤ ∫⁻ t, W t * A t ∂ν := setLIntegral_le_lintegral _ _

end TauCeti
