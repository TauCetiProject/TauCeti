/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Group.Arithmetic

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
- `MeasureTheory.AEStronglyMeasurable.exists_stronglyMeasurable_ae_eq_norm_le`: an a.e. strongly
  measurable function with `‖f‖ ≤ C` almost everywhere agrees almost everywhere with a strongly
  measurable function bounded everywhere by `max C 0`.
- `MeasureTheory.aestronglyMeasurable_star_smul_of_aestronglyMeasurable` and
  `MeasureTheory.aestronglyMeasurable_star_smul_iff`: over a normed field `𝕜` with a
  norm-preserving additive star involution and a normed `𝕜`-space `E`, for an a.e. strongly
  measurable `u : α → E`, `t ↦ star (f t) • u t` is a.e. strongly measurable if and only if
  `t ↦ f t • u t` is, with no measurability hypothesis on `f`.
- `TauCeti.not_aestronglyMeasurable_restrict_of_pairwise_le_dist`: under a null-singleton measure, a
  map sending a set of nonzero measure to pairwise `ε`-separated points (`ε > 0`) is not a.e.
  strongly measurable on that set.
- `Finset.aestronglyMeasurable_sup'` and `Finset.aestronglyMeasurable_fun_sup'`: finite nonempty
  suprema preserve a.e. strong measurability.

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
    [SeminormedAddCommGroup E] {f : α → E} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ∃ f₀ : α → E, StronglyMeasurable f₀ ∧ f =ᵐ[μ] f₀ ∧ ∀ x, ‖f₀ x‖ ≤ max C 0 := by
  set g := hf.mk f
  refine ⟨{x | ‖g x‖ ≤ C}.indicator g, hf.stronglyMeasurable_mk.indicator
    (measurableSet_le hf.stronglyMeasurable_mk.norm.measurable measurable_const), ?_, fun x ↦ ?_⟩
  · filter_upwards [hf.ae_eq_mk, hC] with x hx hxC
    rw [hx]
    exact (Set.indicator_of_mem (show x ∈ {x | ‖g x‖ ≤ C} by simpa [g, ← hx] using hxC) g).symm
  · by_cases hx : ‖g x‖ ≤ C
    · rw [Set.indicator_of_mem hx g]
      exact hx.trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx g, norm_zero]
      exact le_max_right _ _

end MeasureTheory

section Order

/-- The supremum of a nonempty finite family of a.e. strongly measurable functions is a.e. strongly
measurable. -/
@[fun_prop]
theorem _root_.Finset.aestronglyMeasurable_sup' {α β ι : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} [TopologicalSpace β] [SemilatticeSup β] [ContinuousSup β] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → β} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (s.sup' hs f) μ :=
  s.sup'_induction (p := fun g ↦ AEStronglyMeasurable g μ) hs f (fun _ ha _ hb ↦ ha.sup hb) hf

/-- The pointwise supremum of a nonempty finite family of a.e. strongly measurable functions is a.e.
strongly measurable. -/
@[fun_prop]
theorem _root_.Finset.aestronglyMeasurable_fun_sup' {α β ι : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} [TopologicalSpace β] [SemilatticeSup β] [ContinuousSup β] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → β} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun a ↦ s.sup' hs fun i ↦ f i a) μ := by
  simpa only [← Finset.sup'_apply] using s.aestronglyMeasurable_sup' hs hf

end Order

namespace MeasureTheory

section StarSMul

variable {𝕜 E : Type*} [NormedField 𝕜] [StarAddMonoid 𝕜] [NormedStarGroup 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private def starPairMap (q : {r : E × E // ∃ c : 𝕜, r.2 = c • r.1}) : E :=
  letI := Classical.propDecidable
  if q.val.1 = 0 then 0 else star q.property.choose • q.val.1

omit [NormedStarGroup 𝕜] in
private theorem starPairMap_apply {x : E} {c : 𝕜}
    (h : (x, c • x) ∈ {r : E × E | ∃ c : 𝕜, r.2 = c • r.1}) :
    starPairMap (𝕜 := 𝕜) ⟨(x, c • x), h⟩ = star c • x := by
  dsimp [starPairMap]
  split_ifs with hx
  · simp [hx]
  · rw [smul_left_injective 𝕜 hx h.choose_spec.symm]

private theorem continuous_starPairMap :
    Continuous (starPairMap (𝕜 := 𝕜) (E := E)) := by
  rw [Metric.continuous_iff]
  rintro ⟨⟨x₀, y₀⟩, hp₀⟩ ε hε
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : 𝕜, y₀ = c₀ • x₀ := hp₀
  have hC : 0 < 1 + 2 * ‖c₀‖ := by positivity
  refine ⟨ε / (1 + 2 * ‖c₀‖), div_pos hε hC, ?_⟩
  rintro ⟨⟨x, y⟩, hp⟩ hdist
  obtain ⟨c, rfl⟩ : ∃ c : 𝕜, y = c • x := hp
  rw [starPairMap_apply, starPairMap_apply, _root_.dist_eq_norm]
  have hd : max ‖x - x₀‖ ‖c • x - c₀ • x₀‖ < ε / (1 + 2 * ‖c₀‖) := by
    simpa [Subtype.dist_eq, Prod.dist_eq, _root_.dist_eq_norm] using hdist
  have hx : ‖x - x₀‖ ≤ max ‖x - x₀‖ ‖c • x - c₀ • x₀‖ := le_max_left _ _
  have hy : ‖c • x - c₀ • x₀‖ ≤ max ‖x - x₀‖ ‖c • x - c₀ • x₀‖ := le_max_right _ _
  have hdiff : (c - c₀) • x = (c • x - c₀ • x₀) - c₀ • (x - x₀) := by
    rw [sub_smul, smul_sub, sub_sub_sub_cancel_right]
  have hbound : ‖star c • x - star c₀ • x₀‖ ≤
      (1 + 2 * ‖c₀‖) * max ‖x - x₀‖ ‖c • x - c₀ • x₀‖ := by
    calc ‖star c • x - star c₀ • x₀‖
        = ‖(star c - star c₀) • x + star c₀ • (x - x₀)‖ := by
          rw [sub_smul, smul_sub, sub_add_sub_cancel]
      _ ≤ ‖(star c - star c₀) • x‖ + ‖star c₀ • (x - x₀)‖ := norm_add_le _ _
      _ = ‖star (c - c₀)‖ * ‖x‖ + ‖star c₀‖ * ‖x - x₀‖ := by
          rw [← star_sub, norm_smul, norm_smul]
      _ = ‖(c - c₀) • x‖ + ‖c₀‖ * ‖x - x₀‖ := by
          rw [norm_star, norm_star, ← norm_smul]
      _ ≤ (‖c • x - c₀ • x₀‖ + ‖c₀ • (x - x₀)‖) + ‖c₀‖ * ‖x - x₀‖ := by
          gcongr; rw [hdiff]; exact norm_sub_le _ _
      _ = ‖c • x - c₀ • x₀‖ + 2 * ‖c₀‖ * ‖x - x₀‖ := by
          rw [norm_smul]; ring
      _ ≤ 1 * max ‖x - x₀‖ ‖c • x - c₀ • x₀‖ +
          2 * ‖c₀‖ * max ‖x - x₀‖ ‖c • x - c₀ • x₀‖ := by
          gcongr; linarith
      _ = (1 + 2 * ‖c₀‖) * max ‖x - x₀‖ ‖c • x - c₀ • x₀‖ := by ring
  exact hbound.trans_lt ((lt_div_iff₀' hC).1 hd)

section Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Over a normed field `𝕜` with a norm-preserving additive star involution, if `u : α → E` and
`t ↦ f t • u t` are almost-everywhere strongly measurable, then so is `t ↦ star (f t) • u t`
(with no measurability hypothesis on `f`). -/
theorem aestronglyMeasurable_star_smul_of_aestronglyMeasurable {f : α → 𝕜} {u : α → E}
    (hu : AEStronglyMeasurable u μ)
    (hfu : AEStronglyMeasurable (fun t ↦ f t • u t) μ) :
    AEStronglyMeasurable (fun t ↦ star (f t) • u t) μ := by
  let g : α → {r : E × E // ∃ c : 𝕜, r.2 = c • r.1} :=
    fun t ↦ ⟨(u t, f t • u t), f t, rfl⟩
  have hg : AEStronglyMeasurable g μ :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1 (hu.prodMk hfu)
  exact (continuous_starPairMap.comp_aestronglyMeasurable hg).congr
    (Filter.Eventually.of_forall fun _ ↦ starPairMap_apply _)

/-- Over a normed field `𝕜` with a norm-preserving additive star involution, for an
almost-everywhere strongly measurable vector function `u : α → E`, `t ↦ star (f t) • u t` is
almost-everywhere strongly measurable if and only if `t ↦ f t • u t` is. -/
theorem aestronglyMeasurable_star_smul_iff {f : α → 𝕜} {u : α → E}
    (hu : AEStronglyMeasurable u μ) :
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
  -- Open `(ε / 2)`-balls in the separable subspace `t` around `u x` (`x ∈ s ∩ u ⁻¹' t`) are
  -- pairwise disjoint, so `s ∩ u ⁻¹' t` is countable and therefore `μ`-null.
  have hpair : Set.PairwiseDisjoint (s ∩ u ⁻¹' t)
      fun x : α => ((↑) : t → β) ⁻¹' Metric.ball (u x) (ε / 2) := by
    rintro x ⟨hxs, _⟩ y ⟨hys, _⟩ hxy
    refine Set.disjoint_left.2 fun z hzx hzy => ?_
    have htri : dist (u x) (u y) ≤ dist (u x) (z : β) + dist (z : β) (u y) :=
      dist_triangle _ _ _
    have hdx : dist (u x) (z : β) < ε / 2 := by simpa [dist_comm] using Metric.mem_ball.1 hzx
    have hdy : dist (z : β) (u y) < ε / 2 := Metric.mem_ball.1 hzy
    linarith [hsep hxs hys hxy]
  have hcnt : (s ∩ u ⁻¹' t).Countable := by
    have : TopologicalSpace.SeparableSpace t := ht_sep.separableSpace
    exact hpair.countable_of_isOpen (fun _ _ => Metric.isOpen_ball.preimage continuous_subtypeVal)
      fun x hx => ⟨⟨u x, hx.2⟩, Set.mem_preimage.2 (Metric.mem_ball_self (half_pos hε))⟩
  have hnull : μ s = 0 := by
    refine measure_mono_null (fun x hx => ?_)
      (measure_union_null (hcnt.measure_zero μ)
        (Measure.measure_inter_eq_zero_of_restrict (mem_ae_iff.1 ht_ae)))
    exact (em (x ∈ u ⁻¹' t)).imp (fun h => ⟨hx, h⟩) (fun h => ⟨h, hx⟩)
  exact hμs hnull

end TauCeti
