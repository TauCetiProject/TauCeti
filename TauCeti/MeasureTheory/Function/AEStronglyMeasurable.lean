/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Order.Filter.IndicatorFunction
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Topology.MetricSpace.MetricSeparated

/-!
# Almost everywhere strong measurability

This file provides lemmas for establishing `AEStronglyMeasurable` with respect to infima of
antitone sequences of σ-algebras, as needed for tail σ-algebras and reverse martingales.
Precomposition lemmas cover maps with absolutely continuous pushforwards and measurable families
of translations, and star-scalar-product lemmas show that replacing a scalar multiplier `f` by
`star ∘ f` preserves a.e. strong measurability of `f • u` without any measurability hypothesis on
`f`.
## Main results

- `aestronglyMeasurable_of_tendsto_ae'`: an a.e. pointwise limit of `AEStronglyMeasurable[m]`
  functions is `AEStronglyMeasurable[m]`, for an arbitrary measurable space `m` on `α`, unrelated to
  the measure's ambient σ-algebra `m₀` (Mathlib's `aestronglyMeasurable_of_tendsto_ae` covers only
  the `m = m₀` case).
- `aestronglyMeasurable_iInf_of_antitone`: if a function is `AEStronglyMeasurable` with respect to
  each σ-algebra in an antitone sequence, then it is `AEStronglyMeasurable` with respect to their
  infimum.
- `aestronglyMeasurable_iInf_of_tendsto_ae_antitone`: an a.e. limit of a sequence adapted to an
  antitone family `𝔽` is `AEStronglyMeasurable[⨅ n, 𝔽 n]`.
- `MeasureTheory.AEStronglyMeasurable.congr_inseparable`: a function almost everywhere pointwise
  inseparable from an `AEStronglyMeasurable[m]` function is `AEStronglyMeasurable[m]`, the
  `Inseparable` analogue of `AEStronglyMeasurable.congr` for codomains that are not T₀.
- `MeasureTheory.AEStronglyMeasurable.indicator'`: extending an `AEStronglyMeasurable[m]`
  function by zero outside an `m`-measurable set, for an arbitrary measurable space `m`.
- `Finset.aestronglyMeasurable_prod'` and `Finset.aestronglyMeasurable_sum'`: finite products and
  sums of `AEStronglyMeasurable[m]` functions are `AEStronglyMeasurable[m]`, for an arbitrary
  measurable space `m`, if the operation of the codomain is continuous (Mathlib's
  `Finset.aestronglyMeasurable_prod` covers only the `m = m₀` case).
- `MeasureTheory.aestronglyMeasurable_of_forall_restrict`: on a σ-finite measure space, a function
  that is a.e. strongly measurable on every measurable set of finite measure is a.e. strongly
  measurable.
- `MeasureTheory.AEStronglyMeasurable.comp_aemeasurable_of_map_absolutelyContinuous`: if
  `μ.map f ≪ ν`, precomposition with an a.e.-measurable `f` preserves almost-everywhere strong
  measurability.
- `MeasureTheory.AEStronglyMeasurable.of_restrict_of_ae_compl_eq`: a function that is a.e.
  strongly measurable for `μ.restrict s` and agrees almost everywhere off `s` with an a.e.
  strongly measurable function is a.e. strongly measurable for `μ`, even if `s` is not measurable.
- `MeasureTheory.AEStronglyMeasurable.comp_prod_sub`: a measurable family of translations
  preserves a.e. strong measurability for the product measure.
- `MeasureTheory.aestronglyMeasurable_uncurry_sum_indicator`: a function of two variables that is
  piecewise in the first variable on a finite measurable family, with a.e. strongly measurable
  slices, is a.e. strongly measurable for the product measure.
- `TauCeti.aestronglyMeasurable_finsetSum_snd_smul_fst`: a finite sum of scalar products, with
  a.e. strongly measurable scalars on the second factor and vectors on the first, is a.e. strongly
  measurable for the product of arbitrary measures.
- `TauCeti.aestronglyMeasurable_uncurry_of_countable`: a countable family of a.e. strongly
  measurable functions is jointly a.e. strongly measurable for the product of arbitrary measures.
- `MeasureTheory.AEStronglyMeasurable.exists_stronglyMeasurable_ae_eq_norm_le`: an a.e. strongly
  measurable function with `‖f‖ ≤ C` almost everywhere agrees almost everywhere with a strongly
  measurable function bounded everywhere by `max C 0`.
- `MeasureTheory.AEStronglyMeasurable.exists_eq_sum_four_mul_nonneg`: an a.e. strongly measurable
  complex function `f` is a combination, with coefficients of absolute value `1`, of four
  nonnegative a.e. strongly measurable functions bounded by `‖f‖`.
- `MeasureTheory.AEStronglyMeasurable.comap_self`: an a.e. strongly measurable function is a.e.
  strongly measurable for the σ-algebra it generates.
- `MeasureTheory.AEStronglyMeasurable.of_smul_restrict_norm_ne_zero`: over a seminormed ring `𝕜`
  acting on a seminormed module `E` with `‖c • x‖ = ‖c‖ * ‖x‖`, if `t ↦ f t • u t` and `u` are
  a.e. strongly measurable, then `f` is a.e. strongly measurable on `{t | ‖u t‖ ≠ 0}`, with no
  measurability hypothesis on `f`.
- `MeasureTheory.aestronglyMeasurable_star_smul_of_aestronglyMeasurable` and
  `MeasureTheory.aestronglyMeasurable_star_smul_iff`: over a seminormed ring `𝕜` with a
  continuous star involution and a seminormed `𝕜`-module `E` with `‖c • x‖ = ‖c‖ * ‖x‖` (for
  instance a normed space over a normed field, or a quaternionic module), for an a.e. strongly
  measurable `u : α → E`, `t ↦ star (f t) • u t` is a.e. strongly measurable if and only if
  `t ↦ f t • u t` is, with no measurability hypothesis on `f`.
- `MeasureTheory.AEStronglyMeasurable.of_id_mul`: a real function `f` is a.e. strongly
  measurable whenever `x ↦ x * f x` is, including for measures with an atom at zero.
- `MeasureTheory.exists_isClosed_isSeparable_submodule_ae_mem`: a countable family of a.e.
  strongly measurable functions takes values almost everywhere in a common closed separable
  submodule.
- `TauCeti.exists_separable_submodule_measurable_retraction`: such a submodule admits a
  measurable retraction that preserves the family almost everywhere.
- `TauCeti.not_aestronglyMeasurable_restrict_of_pairwise_le_dist`: under a null-singleton measure, a
  map sending a set of nonzero measure to pairwise `ε`-separated points (`ε > 0`) is not a.e.
  strongly measurable on that set.

The antitone σ-algebra results hold for a codomain in any second-countable conditionally complete
linear order with the order topology (`ℝ` qualifies); no σ-algebra on the codomain is needed, since
a.e. strong measurability is topological. The witness σ-algebras `m N` need not be related to the
measure's ambient σ-algebra `m₀`.

Adapted from `cameronfreer/exchangeability` (`Probability/SigmaAlgebraHelpers.lean`, pin
`e0532e59ceff23edab44dda9ab0655debbc9cc22`); the two a.e.-limit lemmas
(`aestronglyMeasurable_of_tendsto_ae'`, `aestronglyMeasurable_iInf_of_tendsto_ae_antitone`) are
adapted from the same source. These general-`m` / antitone statements have no Mathlib equivalent.
Written Mathlib-shaped for eventual upstreaming.
-/

public section

noncomputable section

open MeasureTheory Filter

open scoped Topology

namespace TauCeti

namespace MeasureTheory

variable {β : Type*} [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
  [SecondCountableTopology β]

/-- `AEStronglyMeasurable` for the infimum of an antitone sequence of σ-algebras.

If `f` is `AEStronglyMeasurable` with respect to each σ-algebra in an antitone (decreasing)
sequence, then `f` is `AEStronglyMeasurable` with respect to their infimum. -/
-- The common representative is built as the `liminf` of the per-σ-algebra witnesses.
lemma aestronglyMeasurable_iInf_of_antitone
    {α : Type*} {m₀ : MeasurableSpace α} {μ : @MeasureTheory.Measure α m₀}
    {m : ℕ → MeasurableSpace α} (h_anti : Antitone m) (f : α → β)
    (hf : ∀ N, @MeasureTheory.AEStronglyMeasurable α β _ (m N) m₀ f μ) :
    @MeasureTheory.AEStronglyMeasurable α β _ (⨅ N, m N) m₀ f μ := by
  borelize β
  -- Step 1: Extract strongly measurable representatives for each N
  let g : ℕ → α → β := fun N => (hf N).mk f
  have hg_sm : ∀ N, @MeasureTheory.StronglyMeasurable α β _ (m N) (g N) :=
    fun N => (hf N).stronglyMeasurable_mk
  have hg_meas : ∀ N, @Measurable α β (m N) _ (g N) :=
    fun N => (hg_sm N).measurable
  have hg_ae : ∀ N, f =ᵐ[μ] g N := fun N => (hf N).ae_eq_mk
  -- Step 2: Define h as the liminf of the g N
  let h : α → β := fun x => Filter.liminf (fun N => g N x) Filter.atTop
  -- Step 3: Show h is Measurable[⨅ N, m N], i.e. for each N, h is Measurable[m N]
  have h_meas_each : ∀ N, @Measurable α β (m N) _ h := by
    intro N
    -- liminf (g n) = liminf (g (n + N)) by Filter.liminf_nat_add, and for n ≥ 0,
    -- g (n + N) is Measurable[m (n + N)] ≤ Measurable[m N] by antitonicity
    have h_shift : h = fun x => Filter.liminf (fun n => g (n + N) x) Filter.atTop := by
      funext x
      exact (Filter.liminf_nat_add (fun n => g n x) N).symm
    rw [h_shift]
    have hg_meas_shifted : ∀ n, @Measurable α β (m N) _ (g (n + N)) :=
      fun n => (hg_meas (n + N)).mono (h_anti (Nat.le_add_left N n)) le_rfl
    have : MeasurableSpace α := m N
    exact Measurable.liminf hg_meas_shifted
  -- Conclude Measurable[⨅ N, m N] h
  have h_meas : @Measurable α β (⨅ N, m N) _ h := by
    intro s hs
    rw [MeasurableSpace.measurableSet_iInf]
    exact fun N => h_meas_each N hs
  -- Step 4: Show f =ᵐ h; on the set where f = g N for all N we have h = f
  have h_ae_eq : f =ᵐ[μ] h := by
    have h_all_eq : ∀ᵐ x ∂μ, ∀ N, f x = g N x := MeasureTheory.ae_all_iff.mpr hg_ae
    filter_upwards [h_all_eq] with x hx
    simp [h, fun N => (hx N).symm, Filter.liminf_const]
  -- Step 5: Convert Measurable to StronglyMeasurable
  have h_sm : @MeasureTheory.StronglyMeasurable α β _ (⨅ N, m N) h := by
    have : MeasurableSpace α := ⨅ N, m N
    exact h_meas.stronglyMeasurable
  -- Step 6: Conclude AEStronglyMeasurable
  exact ⟨h, h_sm, h_ae_eq⟩

/-- A.e. pointwise limit of `AEStronglyMeasurable[m]` functions is `AEStronglyMeasurable[m]`, for an
arbitrary measurable space `m` on `α` (no assumed relation to the measure's ambient σ-algebra `m₀`).
Mathlib's `aestronglyMeasurable_of_tendsto_ae` covers only the `m = m₀` case. -/
-- The witness is the pointwise `limsup` of the strongly measurable representatives of the `f n`.
-- The order-codomain assumptions are inherited from `Measurable.limsup` (`BorelSpace.Order`):
-- unlike the ambient case, Mathlib has no pseudo-metrizable a.e.-limit lemma for a non-ambient `m`,
-- so the `limsup` witness is the only route. This lemma and the two below are consumed by the
-- reverse-martingale Lévy-downward theorem `MeasureTheory.tendsto_ae_condExp_iInf`.
lemma aestronglyMeasurable_of_tendsto_ae'
    {α : Type*} {m₀ : MeasurableSpace α} {μ : @MeasureTheory.Measure α m₀} {m : MeasurableSpace α}
    {f : ℕ → α → β} {g : α → β} (hf : ∀ n, @MeasureTheory.AEStronglyMeasurable α β _ m m₀ (f n) μ)
    (hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))) :
    @MeasureTheory.AEStronglyMeasurable α β _ m m₀ g μ := by
  borelize β
  -- Strongly measurable representatives of the `f n`.
  let f' : ℕ → α → β := fun n => (hf n).mk (f n)
  have hf'_sm : ∀ n, @MeasureTheory.StronglyMeasurable α β _ m (f' n) :=
    fun n => (hf n).stronglyMeasurable_mk
  have hf'_meas : ∀ n, @Measurable α β m _ (f' n) := fun n => (hf'_sm n).measurable
  have hf'_ae : ∀ n, f n =ᵐ[μ] f' n := fun n => (hf n).ae_eq_mk
  -- Use the `limsup` of the representatives as the witness.
  let h := fun x => Filter.atTop.limsup (fun n => f' n x)
  have h_meas : @Measurable α β m _ h := by
    have : MeasurableSpace α := m
    exact Measurable.limsup hf'_meas
  -- `h = g` a.e.: on the set where `f n = f' n` for all `n` and `f n → g`, `limsup (f' ·) = g`.
  have h_ae_eq : h =ᵐ[μ] g := by
    have h_all_eq : ∀ᵐ x ∂μ, ∀ n, f n x = f' n x := MeasureTheory.ae_all_iff.mpr hf'_ae
    filter_upwards [h_all_eq, hlim] with x hx hxlim
    have hlim' : Filter.Tendsto (fun n => f' n x) Filter.atTop (nhds (g x)) := by
      simpa only [fun n => (hx n)] using hxlim
    exact Filter.Tendsto.limsup_eq hlim'
  have h_sm : @MeasureTheory.StronglyMeasurable α β _ m h := by
    have : MeasurableSpace α := m
    exact h_meas.stronglyMeasurable
  exact ⟨h, h_sm, h_ae_eq.symm⟩

/-- A.e. limit of an adapted antitone sequence is `⨅ n, 𝔽 n`-`AEStronglyMeasurable`.

For antitone `𝔽`, if each `g n` is `𝔽 n`-a.e.-strongly-measurable and `g n → Xlim` a.e., then `Xlim`
is `AEStronglyMeasurable[⨅ n, 𝔽 n]`. Codomain `β` at the same order level as the rest of this
section (`ℝ` qualifies). -/
lemma aestronglyMeasurable_iInf_of_tendsto_ae_antitone
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {𝔽 : ℕ → MeasurableSpace Ω} (h_antitone : Antitone 𝔽) {g : ℕ → Ω → β} {Xlim : Ω → β}
    (hg_meas : ∀ n, AEStronglyMeasurable[𝔽 n] (g n) μ)
    (h_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 (Xlim ω))) :
    AEStronglyMeasurable[⨅ n, 𝔽 n] Xlim μ := by
  -- Compose the two `AEStronglyMeasurable` helper lemmas: first show
  -- `AEStronglyMeasurable[𝔽 N] Xlim` for each `N` by feeding the shifted sequence `g (n + N)` into
  -- `aestronglyMeasurable_of_tendsto_ae'` (each shifted term is `𝔽 N`-`AEStronglyMeasurable` by
  -- antitonicity — take its `𝔽 (n+N)`-measurable representative, `mono` it up to `𝔽 N`); then
  -- combine over `N` via `aestronglyMeasurable_iInf_of_antitone`.
  refine aestronglyMeasurable_iInf_of_antitone (μ := μ) h_antitone Xlim (fun N => ?_)
  refine aestronglyMeasurable_of_tendsto_ae' (μ := μ) (f := fun n => g (n + N))
    (fun n => (((hg_meas (n + N)).stronglyMeasurable_mk.mono
      (h_antitone (Nat.le_add_left N n))).aestronglyMeasurable).congr
      (hg_meas (n + N)).ae_eq_mk.symm) ?_
  filter_upwards [h_tendsto] with ω hω
  exact hω.comp (Filter.tendsto_add_atTop_nat N)

end MeasureTheory

end TauCeti

namespace MeasureTheory

/-- A function that is almost everywhere pointwise inseparable from an a.e. strongly measurable
function is a.e. strongly measurable. This is the `Inseparable` analogue of
`AEStronglyMeasurable.congr`; it is useful when the codomain is not T₀, for instance a
seminormed group. -/
theorem AEStronglyMeasurable.congr_inseparable {α γ : Type*} {m m₀ : MeasurableSpace α}
    {μ : Measure[m₀] α} [TopologicalSpace γ] {g h : α → γ} (hg : AEStronglyMeasurable[m] g μ)
    (hgh : ∀ᵐ t ∂μ, Inseparable (g t) (h t)) : AEStronglyMeasurable[m] h μ := by
  classical
  have hm := hg.stronglyMeasurable_mk
  refine ⟨fun t ↦ if Inseparable (hg.mk g t) (h t) then h t else hg.mk g t,
    ⟨hm.approx, fun t ↦ ?_⟩, ?_⟩
  · dsimp only
    split_ifs with ht
    · exact ht.nhds_eq ▸ hm.tendsto_approx t
    · exact hm.tendsto_approx t
  · filter_upwards [hg.ae_eq_mk, hgh] with t ht hi
    simp [← ht, hi]

/-- Extending an `AEStronglyMeasurable[m]` function by zero outside an `m`-measurable set gives
an `AEStronglyMeasurable[m]` function, for an arbitrary measurable space `m` on `α`, unrelated to
the measure's ambient σ-algebra `m₀`. Mathlib's `AEStronglyMeasurable.indicator` covers only the
`m = m₀` case. -/
@[fun_prop]
theorem AEStronglyMeasurable.indicator' {α γ : Type*} {m m₀ : MeasurableSpace α}
    {μ : Measure[m₀] α} [TopologicalSpace γ] [Zero γ] {f : α → γ}
    (hf : AEStronglyMeasurable[m] f μ) {s : Set α} (hs : MeasurableSet[m] s) :
    AEStronglyMeasurable[m] (s.indicator f) μ :=
  ⟨s.indicator (hf.mk f), hf.stronglyMeasurable_mk.indicator hs,
    hf.ae_eq_mk.indicator⟩

section BigOperators

variable {α ι M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
  {m m₀ : MeasurableSpace α} {μ : Measure[m₀] α} {f : ι → α → M}

/-- If multiplication is continuous, then a finite product of functions that are almost everywhere
strongly measurable for `m` is almost everywhere strongly measurable for `m`. The measurable space
`m` need not be the one of the measure. This generalizes Mathlib's
`Finset.aestronglyMeasurable_prod`, where the two agree. -/
@[to_additive /-- If addition is continuous, then a finite sum of functions that are almost
everywhere strongly measurable for `m` is almost everywhere strongly measurable for `m`. The
measurable space `m` need not be the one of the measure. This generalizes Mathlib's
`Finset.aestronglyMeasurable_sum`, where the two agree. -/]
theorem _root_.Finset.aestronglyMeasurable_prod' (s : Finset ι)
    (hf : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) μ) : AEStronglyMeasurable[m] (∏ i ∈ s, f i) μ :=
  s.prod_induction f (AEStronglyMeasurable[m] · μ) (fun _ _ ↦ .mul) aestronglyMeasurable_one hf

/-- The version of `Finset.aestronglyMeasurable_prod'` for the pointwise product. Multiplication is
assumed continuous. This generalizes
Mathlib's `Finset.aestronglyMeasurable_fun_prod`. -/
@[to_additive /-- The version of `Finset.aestronglyMeasurable_sum'` for the pointwise sum.
Addition is assumed continuous. This
generalizes Mathlib's `Finset.aestronglyMeasurable_fun_sum`. -/]
theorem _root_.Finset.aestronglyMeasurable_fun_prod' (s : Finset ι)
    (hf : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) μ) :
    AEStronglyMeasurable[m] (fun x ↦ ∏ i ∈ s, f i x) μ := by
  simpa only [← Finset.prod_apply] using s.aestronglyMeasurable_prod' hf

end BigOperators

open scoped ENNReal in
/-- On a σ-finite measure space, a function that is a.e. strongly measurable on every measurable
set of finite measure is a.e. strongly measurable: glue it over the spanning sets of `μ`. -/
theorem aestronglyMeasurable_of_forall_restrict {α γ : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [TopologicalSpace γ] [TopologicalSpace.PseudoMetrizableSpace γ]
    {f : α → γ} (h : ∀ s, MeasurableSet s → μ s < ∞ → AEStronglyMeasurable f (μ.restrict s)) :
    AEStronglyMeasurable f μ := by
  rw [← Measure.restrict_univ (μ := μ), ← iUnion_spanningSets μ, aestronglyMeasurable_iUnion_iff]
  exact fun n ↦ h _ (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n)

variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace F]
  {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → F}

/-- If `μ.map f ≪ ν`, precomposition with `f` takes functions almost everywhere strongly
measurable for `ν` to functions almost everywhere strongly measurable for `μ`. -/
theorem AEStronglyMeasurable.comp_aemeasurable_of_map_absolutelyContinuous
    (hg : AEStronglyMeasurable g ν) (hf : AEMeasurable f μ) (hmap : μ.map f ≪ ν) :
    AEStronglyMeasurable (g ∘ f) μ :=
  (hg.mono_ac hmap).comp_aemeasurable hf

/-- A function `u` that is almost everywhere strongly measurable for `μ.restrict s`, and agrees
almost everywhere outside `s` with a function `v` almost everywhere strongly measurable for `μ`,
is almost everywhere strongly measurable for `μ`. The set `s` need not be measurable. -/
theorem AEStronglyMeasurable.of_restrict_of_ae_compl_eq {u v : α → F} {s : Set α}
    (hu : AEStronglyMeasurable u (μ.restrict s)) (hv : AEStronglyMeasurable v μ)
    (huv : ∀ᵐ x ∂μ, x ∉ s → u x = v x) : AEStronglyMeasurable u μ := by
  classical
  -- Glue a representative `u'` of `u` on `μ.restrict s` and a representative `v'` of `v` along a
  -- measurable hull `M` of `{u ≠ u'}` for `μ.restrict s`: use `v'` on `M` and `u'` off `M`.
  -- Almost every point of `M` lies outside `s`, where `u = v`.
  obtain ⟨u', hu', huu'⟩ := hu
  obtain ⟨v', hv', hvv'⟩ := hv
  set M := toMeasurable (μ.restrict s) {x | u x ≠ u' x}
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have hMs : ∀ᵐ x ∂μ, x ∉ M ∩ s := by
    rw [← measure_eq_zero_iff_ae_notMem, ← Measure.restrict_apply hM, measure_toMeasurable]
    exact ae_iff.1 huu'
  refine ⟨M.piecewise v' u', hv'.piecewise hM hu', ?_⟩
  filter_upwards [huv, hvv', hMs] with x hx hxv hxM
  by_cases hxM' : x ∈ M
  · rw [Set.piecewise_eq_of_mem _ _ _ hxM', ← hxv]
    exact hx fun hxs ↦ hxM ⟨hxM', hxs⟩
  · rw [Set.piecewise_eq_of_notMem _ _ _ hxM']
    by_contra h
    exact hxM' (subset_toMeasurable _ _ h)

/-- Replacing a function by constants on a countable family of null-measurable sets preserves
almost everywhere strong measurability, provided the prescribed values agree on overlaps. -/
theorem AEStronglyMeasurable.of_eq_const_on [TopologicalSpace.PseudoMetrizableSpace F] {ι : Type*}
    {u : Set ι} {s : ι → Set α} {c : ι → F} {f g : α → F} (hf : AEStronglyMeasurable f μ)
    (hu : u.Countable) (hm : ∀ i ∈ u, NullMeasurableSet (s i) μ)
    (hin : ∀ i ∈ u, ∀ x ∈ s i, g x = c i)
    (hout : ∀ x, (∀ i ∈ u, x ∉ s i) → g x = f x) : AEStronglyMeasurable g μ := by
  have := hu.to_subtype
  refine AEStronglyMeasurable.of_restrict_of_ae_compl_eq (s := ⋃ i ∈ u, s i) ?_ hf
    (.of_forall fun x hx ↦ hout x fun i hi hxi ↦ hx (Set.mem_biUnion hi hxi))
  rw [Set.biUnion_eq_iUnion, aestronglyMeasurable_iUnion_iff]
  intro i
  refine (aestronglyMeasurable_const (b := c i)).congr ?_
  filter_upwards [ae_restrict_mem₀ (hm i i.property)] with x hx
  exact (hin i i.property x hx).symm

/-- A measurable family of translations preserves a.e. strong measurability for the product
measure when the measure on the translated variable is right invariant. -/
theorem AEStronglyMeasurable.comp_prod_sub
    {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableSub₂ G]
    {ν : Measure G} [ν.IsAddRightInvariant] {k : G → F} {c : α → G}
    (hk : AEStronglyMeasurable k ν) (hc : AEMeasurable c μ) :
    AEStronglyMeasurable (fun p : α × G ↦ k (p.2 - c p.1)) (μ.prod ν) := by
  have : MeasurableAdd G := TauCeti.measurableAdd_of_measurableSub
  have hm : Measurable (fun p : α × G ↦ p.2 - hc.mk c p.1) :=
    measurable_snd.sub (hc.measurable_mk.comp measurable_fst)
  have hq : QuasiMeasurePreserving (fun p : α × G ↦ p.2 - hc.mk c p.1) (μ.prod ν) ν := by
    refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
    rw [Measure.map_apply hm hs]
    apply Measure.measure_prod_null_of_ae_null (hm hs)
    exact Eventually.of_forall fun t ↦
      (measurePreserving_sub_right ν (hc.mk c t)).quasiMeasurePreserving.preimage_null hs0
  refine (hk.comp_quasiMeasurePreserving hq).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hc.ae_eq_mk] with p hp
  simp only [Function.comp_def] at hp ⊢
  rw [hp]

/-- A function of two variables that is piecewise in the first variable, equal to `L i y` on the
measurable set `P i` of a finite family, is almost everywhere strongly measurable for the product
measure when every slice `L i` is. -/
theorem aestronglyMeasurable_uncurry_sum_indicator {ι M : Type*} [Fintype ι]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] {P : ι → Set α}
    (hP : ∀ i, MeasurableSet (P i)) {L : ι → β → M} (hL : ∀ i, AEStronglyMeasurable (L i) ν) :
    AEStronglyMeasurable (Function.uncurry fun x y ↦ ∑ i, (P i).indicator (fun _ ↦ L i y) x)
      (μ.prod ν) := by
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
  have : (fun z : α × β ↦ (P i).indicator (fun _ ↦ L i z.2) z.1) =
      (P i ×ˢ Set.univ).indicator fun z ↦ L i z.2 := by
    ext1 z
    by_cases hz : z.1 ∈ P i <;> simp [hz, Set.indicator]
  simpa only [Function.uncurry_def, this, Function.comp_def] using
    ((hL i).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := μ))).indicator
      ((hP i).prod .univ)

/-- An a.e. strongly measurable function with `‖f‖ ≤ C` almost everywhere agrees almost
everywhere with a strongly measurable function bounded everywhere by `max C 0`. -/
theorem AEStronglyMeasurable.exists_stronglyMeasurable_ae_eq_norm_le {E : Type*}
    [SeminormedAddGroup E] {f : α → E} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ∃ f₀ : α → E, StronglyMeasurable f₀ ∧ f =ᵐ[μ] f₀ ∧ ∀ x, ‖f₀ x‖ ≤ max C 0 := by
  set g := hf.mk f
  refine ⟨{x | ‖g x‖ ≤ C}.indicator g, hf.stronglyMeasurable_mk.indicator
    (measurableSet_le (continuous_norm.comp_stronglyMeasurable hf.stronglyMeasurable_mk).measurable
      measurable_const), ?_, fun x ↦ ?_⟩
  · filter_upwards [hf.ae_eq_mk, hC] with x hx hxC
    rw [hx]
    exact (Set.indicator_of_mem (show x ∈ {x | ‖g x‖ ≤ C} by simpa [g, ← hx] using hxC) g).symm
  · by_cases hx : ‖g x‖ ≤ C
    · rw [Set.indicator_of_mem hx g]
      exact hx.trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx g, norm_zero]
      exact le_max_right _ _

/-- An a.e. strongly measurable complex function `f` is a combination, with coefficients of absolute
value `1`, of four nonnegative a.e. strongly measurable functions bounded by `‖f‖`: the positive and
negative parts of its real and imaginary parts. -/
theorem AEStronglyMeasurable.exists_eq_sum_four_mul_nonneg {X : Type*} {m m₀ : MeasurableSpace X}
    {ν : Measure[m₀] X} {f : X → ℂ} (hf : AEStronglyMeasurable[m] f ν) :
    ∃ (c : Fin 4 → ℂ) (h : Fin 4 → X → ℝ), (∀ j, ‖c j‖ = 1) ∧
      (∀ j, AEStronglyMeasurable[m] (h j) ν) ∧ (∀ j x, 0 ≤ h j x) ∧ (∀ j x, h j x ≤ ‖f x‖) ∧
      ∀ x, f x = ∑ j, c j * h j x := by
  have hre := Complex.continuous_re.comp_aestronglyMeasurable hf
  have him := Complex.continuous_im.comp_aestronglyMeasurable hf
  have hle {a b : ℝ} (h : |a| ≤ b) : a⁺ ≤ b ∧ a⁻ ≤ b := by
    rw [posPart_def, negPart_def]
    have := abs_le.1 h
    constructor <;> refine sup_le ?_ ?_ <;> linarith
  refine ⟨![1, -1, Complex.I, -Complex.I], ![fun x ↦ (f x).re⁺, fun x ↦ (f x).re⁻,
    fun x ↦ (f x).im⁺, fun x ↦ (f x).im⁻], ?_, ?_, ?_, ?_, fun x ↦ ?_⟩
  · simp [Fin.forall_fin_succ]
  · simp only [Fin.forall_fin_succ]
    exact ⟨continuous_posPart.comp_aestronglyMeasurable hre,
      continuous_negPart.comp_aestronglyMeasurable hre,
      continuous_posPart.comp_aestronglyMeasurable him,
      continuous_negPart.comp_aestronglyMeasurable him, fun j ↦ j.elim0⟩
  · simp [Fin.forall_fin_succ, posPart_nonneg, negPart_nonneg]
  · simp only [Fin.forall_fin_succ]
    exact ⟨fun x ↦ (hle (Complex.abs_re_le_norm (f x))).1,
      fun x ↦ (hle (Complex.abs_re_le_norm (f x))).2,
      fun x ↦ (hle (Complex.abs_im_le_norm (f x))).1,
      fun x ↦ (hle (Complex.abs_im_le_norm (f x))).2, fun j ↦ j.elim0⟩
  · have h1 := posPart_sub_negPart (f x).re
    have h2 := posPart_sub_negPart (f x).im
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    apply Complex.ext <;> simp <;> linarith

/-- An almost everywhere strongly measurable function is almost everywhere strongly measurable for
the σ-algebra it generates. -/
theorem AEStronglyMeasurable.comap_self {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [Zero E] [mE : MeasurableSpace E] [BorelSpace E]
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable[mE.comap f] f μ := by
  -- Almost all values of `f` lie in the closure of a separable set `t`, and `f` is a.e. equal to
  -- its restriction to the preimage of that closure.
  obtain ⟨-, t, ht, hft⟩ := aestronglyMeasurable_iff_aemeasurable_separable.1 hf
  have hc : MeasurableSet[mE.comap f] (f ⁻¹' closure t) :=
    ⟨_, isClosed_closure.measurableSet, rfl⟩
  refine ⟨(f ⁻¹' closure t).indicator f, ?_, ?_⟩
  · -- The restriction takes values in the separable set `closure t ∪ {0}`.
    refine stronglyMeasurable_iff_measurable_separable.2
      ⟨(comap_measurable f).indicator hc,
        (ht.closure.union (Set.finite_singleton 0).isSeparable).mono
          (Set.range_subset_iff.2 fun x ↦ ?_)⟩
    by_cases hx : x ∈ f ⁻¹' closure t
    · exact Or.inl (by rwa [Set.indicator_of_mem hx])
    · exact Or.inr (by rw [Set.indicator_of_notMem hx, Set.mem_singleton_iff])
  · filter_upwards [hft] with x hx
    exact (Set.indicator_of_mem (show x ∈ f ⁻¹' closure t from subset_closure hx) f).symm

end MeasureTheory

namespace MeasureTheory

/-- A real function is a.e. strongly measurable whenever its product with the identity is.
The value at zero is recovered separately, so the measure may have an atom there. -/
theorem AEStronglyMeasurable.of_id_mul {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : AEStronglyMeasurable (fun x ↦ x * f x) μ) : AEStronglyMeasurable f μ := by
  refine ((aestronglyMeasurable_const (b := f 0)).piecewise
    (measurableSet_singleton (0 : ℝ)).nullMeasurableSet
    (measurable_inv.aestronglyMeasurable.mul h).restrict).congr
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x = 0 <;> simp [Set.piecewise, hx]

/-- A countable family of almost everywhere strongly measurable functions takes values almost
everywhere in a common closed separable submodule, over a separable ring of scalars: the closure
of the span of separable sets carrying their values. Over `ℤ` this gives a closed separable
additive subgroup of a topological additive group. -/
theorem exists_isClosed_isSeparable_submodule_ae_mem {ι α R E : Type*} [Countable ι]
    {m : MeasurableSpace α} {μ : Measure α} [Semiring R] [TopologicalSpace R]
    [TopologicalSpace.SeparableSpace R] [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul R E] {f : ι → α → E}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    ∃ E₀ : Submodule R E, IsClosed (E₀ : Set E) ∧ TopologicalSpace.IsSeparable (E₀ : Set E) ∧
      ∀ i, ∀ᵐ x ∂μ, f i x ∈ E₀ := by
  choose t ht hft using fun i ↦ (hf i).isSeparable_ae_range
  refine ⟨(Submodule.span R (⋃ i, t i)).topologicalClosure,
    Submodule.isClosed_topologicalClosure _, ?_, fun i ↦ (hft i).mono fun x hx ↦
      Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_iUnion.2 ⟨i, hx⟩))⟩
  rw [Submodule.topologicalClosure_coe]
  exact (TopologicalSpace.IsSeparable.iUnion ht).span.closure

/-- A countable family of a.e. strongly measurable functions admits a common closed separable
submodule and a measurable retraction onto it that preserves every function almost everywhere.
The retraction fixes the submodule pointwise; no continuity or linearity is asserted. -/
theorem _root_.TauCeti.exists_separable_submodule_measurable_retraction
    {ι α R E : Type*} [Countable ι] [MeasurableSpace α] {μ : Measure α}
    [Semiring R] [TopologicalSpace R] [TopologicalSpace.SeparableSpace R]
    [AddCommMonoid E] [Module R E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul R E] [MeasurableSpace E] [OpensMeasurableSpace E] {f : ι → α → E}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    ∃ V : Submodule R E, IsClosed (V : Set E) ∧ TopologicalSpace.IsSeparable (V : Set E) ∧
      ∃ r : E → V, Measurable r ∧ (∀ x : V, r x = x) ∧
        ∀ i, ∀ᵐ x ∂μ, (r (f i x) : E) = f i x := by
  obtain ⟨V, hV, hsep, hmem⟩ := exists_isClosed_isSeparable_submodule_ae_mem (R := R) hf
  obtain ⟨r, hr, hfix⟩ := hV.measurableSet.exists_measurable_proj ⟨0, V.zero_mem⟩
  exact ⟨V, hV, hsep, r, hr, hfix, fun i ↦ (hmem i).mono fun x hx ↦
    congrArg Subtype.val (hfix ⟨f i x, hx⟩)⟩

section StarSMul

/-- Pairs `(x, c • x)` with `‖x‖ ≠ 0` and `c : 𝕜`, the domain of `pairScalar`. -/
private abbrev ScalarPairs (𝕜 E : Type*) [Norm E] [SMul 𝕜 E] : Type _ :=
  {r : E × E // ‖r.1‖ ≠ 0 ∧ ∃ c : 𝕜, r.2 = c • r.1}

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [NormSMulClass 𝕜 E]

omit [NormSMulClass 𝕜 E] in
/-- The scalar `c` of a pair `(x, c • x)` with `‖x‖ ≠ 0`; it is unique up to inseparability. -/
private def pairScalar (q : ScalarPairs 𝕜 E) : 𝕜 :=
  q.property.2.choose

omit [NormSMulClass 𝕜 E] in
private theorem pairScalar_spec (q : ScalarPairs 𝕜 E) :
    q.val.2 = pairScalar q • q.val.1 :=
  q.property.2.choose_spec

private theorem continuous_pairScalar :
    Continuous (pairScalar (𝕜 := 𝕜) (E := E)) := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hval : Continuous fun q : ScalarPairs 𝕜 E ↦ q.val := continuous_subtypeVal
  have hx : Tendsto (fun q : ScalarPairs 𝕜 E ↦ ‖q.val.1‖) (𝓝 q₀) (𝓝 ‖q₀.val.1‖) :=
    (continuous_norm.comp (continuous_fst.comp hval)).tendsto q₀
  have hnum : Tendsto (fun q : ScalarPairs 𝕜 E ↦
      ‖q.val.2 - q₀.val.2‖ + ‖pairScalar q₀‖ * ‖q.val.1 - q₀.val.1‖) (𝓝 q₀) (𝓝 0) := by
    have h₁ := tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_snd.comp hval).tendsto q₀)
    have h₂ := tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_fst.comp hval).tendsto q₀)
    simpa using h₁.add (h₂.const_mul ‖pairScalar q₀‖)
  have hlim := hnum.div hx q₀.property.1
  rw [zero_div] at hlim
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hlim
  rw [Pi.div_apply, le_div_iff₀ ((norm_nonneg _).lt_of_ne' q.property.1), ← norm_smul, sub_smul,
    ← pairScalar_spec]
  calc ‖q.val.2 - pairScalar q₀ • q.val.1‖
      = ‖(q.val.2 - q₀.val.2) - pairScalar q₀ • (q.val.1 - q₀.val.1)‖ := by
        rw [smul_sub, ← pairScalar_spec, sub_sub_sub_cancel_right]
    _ ≤ ‖q.val.2 - q₀.val.2‖ + ‖pairScalar q₀‖ * ‖q.val.1 - q₀.val.1‖ := by
        rw [← norm_smul]; exact norm_sub_le _ _

section Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem nullMeasurableSet_norm_ne_zero {F : Type*} [SeminormedAddGroup F] {u : α → F}
    (hu : AEStronglyMeasurable u μ) : NullMeasurableSet {t | ‖u t‖ ≠ 0} μ :=
  (continuous_norm.comp_aestronglyMeasurable hu).aemeasurable.nullMeasurableSet_preimage
    (measurableSet_singleton 0).compl

/-- Over a seminormed ring `𝕜` acting on a seminormed module `E` with `‖c • x‖ = ‖c‖ * ‖x‖`,
if `t ↦ f t • u t` and `u` are a.e. strongly measurable, then the scalar coefficient `f` is a.e.
strongly measurable on the set where `‖u t‖ ≠ 0` (with no measurability hypothesis on `f`). -/
theorem AEStronglyMeasurable.of_smul_restrict_norm_ne_zero {f : α → 𝕜} {u : α → E}
    (hfu : AEStronglyMeasurable (fun t ↦ f t • u t) μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable f (μ.restrict {t | ‖u t‖ ≠ 0}) := by
  classical
  set A := {t | ‖u t‖ ≠ 0}
  rcases A.eq_empty_or_nonempty with hA | ⟨t₀, ht₀⟩
  · simp [hA]
  have hAm : NullMeasurableSet A μ := nullMeasurableSet_norm_ne_zero hu
  let G : α → ScalarPairs 𝕜 E := fun t ↦
    if ht : t ∈ A then ⟨(u t, f t • u t), ht, f t, rfl⟩ else ⟨(u t₀, f t₀ • u t₀), ht₀, f t₀, rfl⟩
  have hG : AEStronglyMeasurable G (μ.restrict A) := by
    refine Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1
      ((hu.prodMk hfu).restrict.congr ?_)
    filter_upwards [ae_restrict_mem₀ hAm] with t ht
    simp [G, ht]
  refine (continuous_pairScalar.comp_aestronglyMeasurable hG).congr_inseparable ?_
  filter_upwards [ae_restrict_mem₀ hAm] with t ht
  have hspec := pairScalar_spec (G t)
  simp only [G, ht, dite_true] at hspec ⊢
  rw [Metric.inseparable_iff, dist_eq_norm]
  have hzero : ‖pairScalar (𝕜 := 𝕜) ⟨(u t, f t • u t), ht, f t, rfl⟩ - f t‖ * ‖u t‖ = 0 := by
    rw [← norm_smul, sub_smul, ← hspec, sub_self, norm_zero]
  exact (mul_eq_zero.1 hzero).resolve_right ht

/-- Over a seminormed ring `𝕜` with a continuous star operation, acting on a seminormed module
`E` with `‖c • x‖ = ‖c‖ * ‖x‖`, if `u : α → E` and `t ↦ f t • u t` are almost-everywhere
strongly measurable, then so is `t ↦ star (f t) • u t` (with no measurability hypothesis
on `f`). -/
theorem aestronglyMeasurable_star_smul_of_aestronglyMeasurable [Star 𝕜] [ContinuousStar 𝕜]
    {f : α → 𝕜} {u : α → E} (hu : AEStronglyMeasurable u μ)
    (hfu : AEStronglyMeasurable (fun t ↦ f t • u t) μ) :
    AEStronglyMeasurable (fun t ↦ star (f t) • u t) μ := by
  classical
  set A := {t | ‖u t‖ ≠ 0}
  have hAm : NullMeasurableSet A μ := nullMeasurableSet_norm_ne_zero hu
  rw [← A.piecewise_same fun t ↦ star (f t) • u t]
  refine AEStronglyMeasurable.piecewise hAm ?_ ?_
  · exact (continuous_star.comp_aestronglyMeasurable
      (hfu.of_smul_restrict_norm_ne_zero hu)).smul hu.restrict
  · refine (aestronglyMeasurable_const (b := (0 : E))).congr_inseparable ?_
    filter_upwards [ae_restrict_mem₀ hAm.compl] with t ht
    have hut : ‖u t‖ = 0 := by simpa [A] using ht
    simp [Metric.inseparable_iff, dist_eq_norm, norm_smul, hut]

/-- Over a seminormed ring `𝕜` with a continuous star involution, acting on a seminormed module
`E` with `‖c • x‖ = ‖c‖ * ‖x‖`, for an almost-everywhere strongly measurable vector function
`u : α → E`, `t ↦ star (f t) • u t` is almost-everywhere strongly measurable if and only if
`t ↦ f t • u t` is. -/
theorem aestronglyMeasurable_star_smul_iff [InvolutiveStar 𝕜] [ContinuousStar 𝕜]
    {f : α → 𝕜} {u : α → E} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t ↦ star (f t) • u t) μ ↔
      AEStronglyMeasurable (fun t ↦ f t • u t) μ :=
  ⟨fun h ↦ by
      simpa only [Pi.star_apply, star_star] using
        aestronglyMeasurable_star_smul_of_aestronglyMeasurable (f := star f) hu h,
    aestronglyMeasurable_star_smul_of_aestronglyMeasurable hu⟩

end Measure

end StarSMul

end MeasureTheory

namespace TauCeti

/-- Under a measure that assigns measure zero to singletons, a map sending a set `s` of nonzero
measure to points that are pairwise at distance at least `ε > 0` cannot be almost-everywhere
strongly measurable on `s`, since any separable subset of the codomain meets `u '' s` in a
countable set. -/
theorem not_aestronglyMeasurable_restrict_of_pairwise_le_dist {α β : Type*} [MeasurableSpace α]
    [PseudoMetricSpace β] {μ : Measure α} [NullSingletonClass μ] {u : α → β} {s : Set α}
    {ε : ℝ} (hμs : μ s ≠ 0) (hε : 0 < ε)
    (hsep : s.Pairwise fun x y => ε ≤ dist (u x) (u y)) :
    ¬ AEStronglyMeasurable u (μ.restrict s) := by
  intro hmeas
  obtain ⟨t, ht_sep, ht_ae⟩ := hmeas.isSeparable_ae_range
  -- The points `u x` (`x ∈ s`) are pairwise more than `ε / 2` apart, so the separable set `t`
  -- contains countably many of them. As `u` is injective on `s`, `s ∩ u ⁻¹' t` is countable and
  -- therefore `μ`-null.
  have hinj : Set.InjOn u s := fun x hx y hy hxy => by
    by_contra hne
    have := hsep hx hy hne
    simp only [hxy, dist_self] at this
    linarith
  have hsep' : Metric.IsSeparated (ENNReal.ofReal (ε / 2)) (u '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy := hsep hx hy fun h => hne (h ▸ rfl)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (hε.trans_le hxy)]
    linarith
  have hcnt : (s ∩ u ⁻¹' t).Countable :=
    Set.MapsTo.countable_of_injOn (t := u '' s ∩ t)
      (fun x hx => ⟨Set.mem_image_of_mem u hx.1, hx.2⟩) (hinj.mono Set.inter_subset_left)
      ((hsep'.subset Set.inter_subset_left).countable_of_isSeparable
        (ENNReal.ofReal_pos.2 (half_pos hε)).ne' (ht_sep.mono Set.inter_subset_right))
  have hnull : μ s = 0 := by
    refine measure_mono_null (fun x hx => ?_)
      (measure_union_null (hcnt.measure_zero μ)
        (Measure.measure_inter_eq_zero_of_restrict (mem_ae_iff.1 ht_ae)))
    exact (em (x ∈ u ⁻¹' t)).imp (fun h => ⟨hx, h⟩) (fun h => ⟨h, hx⟩)
  exact hμs hnull

/-- A finite sum of scalar products from the two factors is a.e. strongly measurable on
the product when each factor is a.e. strongly measurable, for arbitrary measures. -/
theorem aestronglyMeasurable_sum_smul_prod
    {α β ι 𝕜 X : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    [Fintype ι] [TopologicalSpace 𝕜] [TopologicalSpace X] [AddCommMonoid X] [ContinuousAdd X]
    [SMul 𝕜 X] [ContinuousSMul 𝕜 X] (k : ι → α → 𝕜) (v : ι → β → X)
    (hk : ∀ i, AEStronglyMeasurable (k i) μ)
    (hv : ∀ i, AEStronglyMeasurable (v i) ν) :
    AEStronglyMeasurable (fun z : α × β ↦ ∑ i, k i z.1 • v i z.2) (μ.prod ν) := by
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hk i).comp_fst.smul (hv i).comp_snd

/-- A finite sum with scalars from the second factor and vectors from the first is a.e. strongly
measurable on the product, for arbitrary measures. Measurability is needed only for indices in the
summation set. Swapping the factors in `aestronglyMeasurable_sum_smul_prod` would instead require
the measure on the vector variable to be s-finite. -/
theorem aestronglyMeasurable_finsetSum_snd_smul_fst
    {α β ι 𝕜 X : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    [TopologicalSpace 𝕜] [TopologicalSpace X] [AddCommMonoid X] [ContinuousAdd X]
    [SMul 𝕜 X] [ContinuousSMul 𝕜 X] (s : Finset ι) {k : ι → β → 𝕜} {v : ι → α → X}
    (hk : ∀ i ∈ s, AEStronglyMeasurable (k i) ν)
    (hv : ∀ i ∈ s, AEStronglyMeasurable (v i) μ) :
    AEStronglyMeasurable (fun z : α × β ↦ ∑ i ∈ s, k i z.2 • v i z.1) (μ.prod ν) :=
  Finset.aestronglyMeasurable_fun_sum _ fun i hi ↦ (hk i hi).comp_snd.smul (hv i hi).comp_fst

/-- A countable family of a.e. strongly measurable functions is jointly a.e. strongly
measurable on a product whose first factor is the index space, for arbitrary measures. -/
theorem aestronglyMeasurable_uncurry_of_countable {α ι X : Type*} [MeasurableSpace α]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] [TopologicalSpace X]
    {ν : Measure ι} {μ : Measure α} {f : ι → α → X} (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (Function.uncurry f) (ν.prod μ) := by
  refine ⟨Function.uncurry fun i ↦ (hf i).mk (f i), stronglyMeasurable_uncurry_of_countable
    fun i ↦ (hf i).stronglyMeasurable_mk, ?_⟩
  have h : ∀ᵐ t ∂μ, ∀ i, f i t = (hf i).mk (f i) t := ae_all_iff.mpr fun i ↦ (hf i).ae_eq_mk
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with z hz using hz z.1

end TauCeti
