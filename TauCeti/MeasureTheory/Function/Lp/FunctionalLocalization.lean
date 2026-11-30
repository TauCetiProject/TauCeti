/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Functionals on Bochner spaces live on σ-finite sets

Let `1 < p < ∞`, let `μ` be an arbitrary measure and `X` a normed space over `𝕜 = ℝ` or `ℂ`.
Every bounded linear functional `Φ` on `Lᵖ(μ; X)` is carried by a measurable set `s` on which
`μ` is σ-finite: `Φ f = Φ (1_s f)` for every `f`
(`TauCeti.exists_sigmaFinite_comp_indicatorMultiplication_eq`).

This reduces duality of Bochner spaces on an arbitrary measure space to σ-finite restrictions of
the measure: if the integral pairing `L^q(μ|_s; X⋆) → (Lᵖ(μ|_s; X))⋆` is onto for every
measurable `s` with `μ|_s` σ-finite, then so is `L^q(μ; X⋆) → (Lᵖ(μ; X))⋆`
(`TauCeti.bochnerDualMap_surjective_of_forall_sigmaFinite_restrict`); the representing density
is extended by zero off `s`.

The hypothesis `p > 1` is needed: for counting measure on an uncountable set `I`, the functional
`f ↦ ∑ i, f i` on `L¹ = ℓ¹(I)` is carried by no countable set.

## Implementation notes

The set is found by maximizing the norm `‖Φ ∘ 1_s‖` of the restriction of `Φ` over the measurable
sets `s` with `μ.restrict s` σ-finite; a countable union of almost maximizing sets attains the
supremum. For a disjoint measurable set `t`, `Lᵖ(s ∪ t)` is the `ℓᵖ` sum of `Lᵖ(s)` and `Lᵖ(t)`,
so for `x` almost norming on `s`, `y` supported in `t` and small `τ > 0` the test vector
`(1 - τᵖ) x + τ y` has norm at most one, and it gains `τ ‖Φ y‖` against a loss of order `τᵖ`.
Since `p > 1`, `Φ` therefore vanishes on every function supported off a maximizing set. Every
function in `Lᵖ` vanishes off a σ-finite set, since `p < ∞`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorem 1.3.10 and Corollary 1.3.13, pp. 43–47 (duality of Bochner
  spaces).
-/

public section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal

namespace TauCeti

variable {𝕜 S X : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The restriction of a measure to a countable union of sets with σ-finite restrictions is
σ-finite. -/
private theorem sigmaFinite_restrict_iUnion_of_forall {s : ℕ → Set S}
    (hs : ∀ n, SigmaFinite (μ.restrict (s n))) : SigmaFinite (μ.restrict (⋃ n, s n)) := by
  -- Cover each `s n` by its intersections with the spanning sets of `μ.restrict (s n)`.
  have hcover : ⋃ n, s n = ⋃ k : ℕ × ℕ, spanningSets (μ.restrict (s k.1)) k.2 ∩ s k.1 :=
    Subset.antisymm
      (iUnion_subset fun n x hx ↦ mem_iUnion.2
        ⟨(n, spanningSetsIndex (μ.restrict (s n)) x), mem_spanningSetsIndex _ x, hx⟩)
      (iUnion_subset fun k ↦ inter_subset_right.trans (subset_iUnion s k.1))
  rw [hcover]
  exact μ.sigmaFinite_restrict_iUnion _ fun k ↦ by
    rw [← Measure.restrict_apply (measurableSet_spanningSets _ _)]
    exact measure_spanningSets_lt_top _ _

/-- **Lower bound on a disjoint union.** Let `s` and `t` be disjoint measurable sets and let
`σ, τ ≥ 0` with `σᵖ + τᵖ ≤ 1`. For `x` and `y` in the unit ball of `Lᵖ`, the norm of the
restriction of `Φ` to `s ∪ t` is at least `σ ‖Φ (1_s x)‖ + τ ‖Φ (1_t y)‖`. -/
private theorem add_le_norm_comp_indicatorMultiplication_union (hp : p ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp X p μ)) {s t : Set S} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : Disjoint s t) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hστ : σ ^ p.toReal + τ ^ p.toReal ≤ 1) {x y : Lp X p μ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    σ * ‖Φ (Lp.indicatorMultiplication 𝕜 p hs x)‖ + τ * ‖Φ (Lp.indicatorMultiplication 𝕜 p ht y)‖ ≤
      ‖Φ ∘L Lp.indicatorMultiplication 𝕜 p (hs.union ht)‖ := by
  set Ms := (Lp.indicatorMultiplication 𝕜 p hs : Lp X p μ →L[𝕜] Lp X p μ)
  set Mt := (Lp.indicatorMultiplication 𝕜 p ht : Lp X p μ →L[𝕜] Lp X p μ)
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  -- Rotate `x` and `y` so that both values of `Φ` become nonnegative reals.
  obtain ⟨c₁, hc₁, hc₁x⟩ := RCLike.exists_norm_eq_mul_self (Φ (Ms x))
  obtain ⟨c₂, hc₂, hc₂y⟩ := RCLike.exists_norm_eq_mul_self (Φ (Mt y))
  set u := Ms (((σ : 𝕜) * c₁) • x) + Mt (((τ : 𝕜) * c₂) • y)
  have hu : ‖u‖ ≤ 1 := by
    have hpow : ‖u‖ ^ p.toReal ≤ 1 := by
      rw [Lp.norm_indicatorMultiplication_add_rpow_of_disjoint hp hs ht hst]
      have h₁ : ‖Ms (((σ : 𝕜) * c₁) • x)‖ ≤ σ := by
        refine (Lp.norm_indicatorMultiplication_apply_le hs _).trans ?_
        rw [norm_smul, norm_mul, hc₁, mul_one, RCLike.norm_ofReal, abs_of_nonneg hσ]
        exact mul_le_of_le_one_right hσ hx
      have h₂ : ‖Mt (((τ : 𝕜) * c₂) • y)‖ ≤ τ := by
        refine (Lp.norm_indicatorMultiplication_apply_le ht _).trans ?_
        rw [norm_smul, norm_mul, hc₂, mul_one, RCLike.norm_ofReal, abs_of_nonneg hτ]
        exact mul_le_of_le_one_right hτ hy
      calc _ ≤ σ ^ p.toReal + τ ^ p.toReal := by gcongr
        _ ≤ 1 := hστ
    by_contra h
    exact (Real.one_lt_rpow (not_le.1 h) hp0).not_ge hpow
  have hMu : Lp.indicatorMultiplication 𝕜 p (hs.union ht) u = u := by
    simp only [u, map_add]
    congr 1
    · exact DFunLike.congr_fun (Lp.indicatorMultiplication_comp_indicatorMultiplication_of_subset
        hs _ subset_union_left) _
    · exact DFunLike.congr_fun (Lp.indicatorMultiplication_comp_indicatorMultiplication_of_subset
        ht _ subset_union_right) _
  have hΦu : Φ u = ((σ * ‖Φ (Ms x)‖ + τ * ‖Φ (Mt y)‖ : ℝ) : 𝕜) := by
    simp only [u, map_add, map_smul, smul_eq_mul, mul_assoc, ← hc₁x, ← hc₂y]
    push_cast
    ring
  calc σ * ‖Φ (Ms x)‖ + τ * ‖Φ (Mt y)‖ = ‖Φ u‖ := by
        rw [hΦu, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    _ = ‖(Φ ∘L Lp.indicatorMultiplication 𝕜 p (hs.union ht)) u‖ := by rw [comp_apply, hMu]
    _ ≤ ‖Φ ∘L Lp.indicatorMultiplication 𝕜 p (hs.union ht)‖ :=
        ((Φ ∘L _).le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)

/-- **Strict increase.** Let `1 < p < ∞` and let `s` and `t` be disjoint measurable sets. If `Φ`
does not vanish on some function supported in `t`, then the restriction of `Φ` to `s ∪ t` has
strictly larger norm than its restriction to `s`. -/
private theorem norm_comp_indicatorMultiplication_lt_union (hp1 : 1 < p) (hp : p ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp X p μ)) {s t : Set S} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : Disjoint s t) {g : Lp X p μ} (hg : Φ (Lp.indicatorMultiplication 𝕜 p ht g) ≠ 0) :
    ‖Φ ∘L Lp.indicatorMultiplication 𝕜 p hs‖ <
      ‖Φ ∘L Lp.indicatorMultiplication 𝕜 p (hs.union ht)‖ := by
  set a := ‖Φ ∘L Lp.indicatorMultiplication 𝕜 p hs‖
  -- The normalization `y` of `g`, with `b = ‖Φ (1_t y)‖ > 0`.
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  set y := (‖g‖⁻¹ : 𝕜) • g
  have hy : ‖y‖ ≤ 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hg0)]
  set b := ‖Φ (Lp.indicatorMultiplication 𝕜 p ht y)‖
  have hb : 0 < b := by
    simp only [b, y, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 hg0)) (norm_pos_iff.2 hg)
  -- Weights `σ = 1 - τᵖ` and `τ` with `σᵖ + τᵖ ≤ 1`, the loss `a τᵖ` being less than `τ b / 2`.
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp
  have hp' : 0 < p.toReal - 1 := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hlim : Tendsto (fun τ : ℝ ↦ a * τ ^ (p.toReal - 1)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 _ (Or.inr hp'.le)).tendsto).const_mul a
    rw [Real.zero_rpow hp'.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨τ, hτ, hτ0, hτ1⟩ :=
    ((hlim.eventually (gt_mem_nhds (half_pos hb))).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  set σ := 1 - τ ^ p.toReal
  have hσ0 : 0 < σ := sub_pos.2 (Real.rpow_lt_one hτ0.le hτ1 hp0)
  have hσ1 : σ ≤ 1 := sub_le_self _ (Real.rpow_nonneg hτ0.le _)
  have hσp : σ ^ p.toReal ≤ σ := by
    have h1p : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1.le
    exact (Real.rpow_le_rpow_of_exponent_ge hσ0 hσ1 h1p).trans_eq (Real.rpow_one σ)
  have hloss : a * τ ^ p.toReal < τ * (b / 2) := by
    have hτp : τ ^ p.toReal = τ * τ ^ (p.toReal - 1) := by
      rw [← Real.rpow_one_add' hτ0.le (by linarith), add_sub_cancel]
    rw [hτp, mul_left_comm]
    exact mul_lt_mul_of_pos_left hτ hτ0
  -- An almost norming vector `x` for the restriction of `Φ` to `s`.
  obtain ⟨x, hx1, hx⟩ := (Φ ∘L Lp.indicatorMultiplication 𝕜 p hs).exists_lt_apply_of_lt_opNorm
    (show a - τ * b / 4 < a by nlinarith)
  rw [comp_apply] at hx
  have key := add_le_norm_comp_indicatorMultiplication_union hp Φ hs ht hst hσ0.le hτ0.le
    (by linarith) hx1.le hy
  have hgain : σ * (a - τ * b / 4) ≤ σ * ‖Φ (Lp.indicatorMultiplication 𝕜 p hs x)‖ := by gcongr
  have hσb : σ * (τ * b / 4) ≤ τ * b / 4 := mul_le_of_le_one_left (by positivity) hσ1
  nlinarith

/-- A function vanishing off `t` is the sum of its parts in `s` and in `t \ s`. -/
private theorem eq_indicatorMultiplication_add_indicatorMultiplication_sdiff {s t : Set S}
    (hs : MeasurableSet s) (ht : MeasurableSet t) {f : Lp X p μ} (hft : ∀ x ∈ tᶜ, f x = 0) :
    f = Lp.indicatorMultiplication 𝕜 p hs f + Lp.indicatorMultiplication 𝕜 p (ht.diff hs) f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (Lp.indicatorMultiplication 𝕜 p hs f)
    (Lp.indicatorMultiplication 𝕜 p (ht.diff hs) f), Lp.indicatorMultiplication_ae (𝕜 := 𝕜) hs f,
    Lp.indicatorMultiplication_ae (𝕜 := 𝕜) (ht.diff hs) f] with x h h₀ h₁
  rw [h, Pi.add_apply, h₀, h₁]
  by_cases hx : x ∈ s
  · simp [hx]
  · by_cases hxt : x ∈ t
    · simp [hx, hxt]
    · simp [hx, hxt, hft x hxt]

/-- **Functionals on `Lᵖ` live on σ-finite sets.** For `1 < p < ∞` and an arbitrary measure `μ`,
every bounded linear functional `Φ` on `Lᵖ(μ; X)` is carried by a measurable set `s` on which `μ`
is σ-finite: `Φ (1_s f) = Φ f` for every `f ∈ Lᵖ(μ; X)`. -/
theorem exists_sigmaFinite_comp_indicatorMultiplication_eq (hp1 : 1 < p) (hp : p ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp X p μ)) :
    ∃ (s : Set S) (hs : MeasurableSet s), SigmaFinite (μ.restrict s) ∧
      Φ ∘L Lp.indicatorMultiplication 𝕜 p hs = Φ := by
  -- The norms of the restrictions of `Φ` to measurable sets with σ-finite restrictions of `μ`.
  set V : Set ℝ := {r | ∃ (s : Set S) (hs : MeasurableSet s), SigmaFinite (μ.restrict s) ∧
    ‖Φ ∘L Lp.indicatorMultiplication 𝕜 p hs‖ = r}
  have hVne : V.Nonempty :=
    ⟨_, ∅, .empty, by rw [Measure.restrict_empty]; infer_instance, rfl⟩
  have hVbdd : BddAbove V := ⟨‖Φ‖, by
    rintro _ ⟨s, hs, -, rfl⟩
    exact (opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Lp.norm_indicatorMultiplication_le hs))⟩
  -- A countable union of almost maximizing sets attains the supremum.
  obtain ⟨r, -, hr, hrV⟩ := exists_seq_tendsto_sSup hVne hVbdd
  choose s hs hσ hsr using hrV
  have hs₀ : MeasurableSet (⋃ n, s n) := .iUnion hs
  have hσ₀ := sigmaFinite_restrict_iUnion_of_forall hσ
  have hmax : ‖Φ ∘L Lp.indicatorMultiplication 𝕜 p hs₀‖ = sSup V :=
    le_antisymm (le_csSup hVbdd ⟨_, hs₀, hσ₀, rfl⟩) <| le_of_tendsto' hr fun n ↦
      hsr n ▸ Lp.norm_comp_indicatorMultiplication_le_of_subset (hs n) hs₀ (subset_iUnion s n) Φ
  refine ⟨_, hs₀, hσ₀, ContinuousLinearMap.ext fun f ↦ ?_⟩
  -- `f` vanishes off a σ-finite set `t`, and `Φ` vanishes on the part of `f` in `t \ ⋃ n, s n`.
  obtain ⟨t, ht, hft, hσt⟩ :=
    (Lp.finStronglyMeasurable f (zero_lt_one.trans hp1).ne' hp).exists_set_sigmaFinite
  have htd : MeasurableSet (t \ ⋃ n, s n) := ht.diff hs₀
  have hzero : Φ (Lp.indicatorMultiplication 𝕜 p htd f) = 0 := by
    by_contra h
    have : SigmaFinite (μ.restrict (t \ ⋃ n, s n)) :=
      Measure.sigmaFinite_of_le (μ.restrict t) (Measure.restrict_mono sdiff_subset le_rfl)
    have hlt := norm_comp_indicatorMultiplication_lt_union hp1 hp Φ hs₀ htd disjoint_sdiff_right h
    exact hlt.not_ge (hmax ▸ le_csSup hVbdd ⟨_, hs₀.union htd, inferInstance, rfl⟩)
  rw [comp_apply]
  conv_rhs => rw [eq_indicatorMultiplication_add_indicatorMultiplication_sdiff (𝕜 := 𝕜) hs₀ ht hft]
  rw [map_add, hzero, add_zero]

/-- **Duality of Bochner spaces reduces to σ-finite measures.** Let `1 < p < ∞` and let `q` be
the Hölder conjugate exponent. If for every measurable set `s` on which `μ` is σ-finite every
functional on `Lᵖ(μ|_s; X)` is integration against some `g ∈ L^q(μ|_s; X⋆)`, then every functional
on `Lᵖ(μ; X)` is integration against some `g ∈ L^q(μ; X⋆)`. -/
theorem bochnerDualMap_surjective_of_forall_sigmaFinite_restrict {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [q.HolderConjugate p] (hp1 : 1 < p) (hp : p ≠ ∞)
    (h : ∀ s : Set S, MeasurableSet s → SigmaFinite (μ.restrict s) →
      Function.Surjective (bochnerDualMap 𝕜 X (μ.restrict s) p q)) :
    Function.Surjective (bochnerDualMap 𝕜 X μ p q) := by
  intro Φ
  obtain ⟨s, hs, hσ, hΦ⟩ := exists_sigmaFinite_comp_indicatorMultiplication_eq hp1 hp Φ
  -- Extension by zero from `s` to the whole space, for `X`- and for `X⋆`-valued functions.
  let E : Lp X p (μ.restrict s) →L[𝕜] Lp X p μ :=
    (castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (extendByZeroLpₗᵢ 𝕜 μ hs.nullMeasurableSet (subset_univ s)).toContinuousLinearMap
  obtain ⟨g, hg⟩ := h s hs hσ (Φ ∘L E)
  refine ⟨castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ
    (extendByZeroLpₗᵢ 𝕜 μ hs.nullMeasurableSet (subset_univ s) g), ContinuousLinearMap.ext
      fun f ↦ ?_⟩
  set f' := LpToLpRestrictCLM S X 𝕜 μ p s f
  -- The extension of the restriction of `f` is `1_s f`, so `Φ f = (Φ ∘ E) f'`.
  have hE : E f' = Lp.indicatorMultiplication 𝕜 p hs f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_castLpₗᵢ_extendByZeroLpₗᵢ 𝕜 hs.nullMeasurableSet f',
      Lp.indicatorMultiplication_ae (𝕜 := 𝕜) hs f,
      (ae_eq_restrict_iff_indicator_ae_eq hs).1 (LpToLpRestrictCLM_coeFn 𝕜 s f)] with x h₁ h₂ h₃
    simp only [E, comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometry.coe_toContinuousLinearMap]
    rw [h₁, h₂, h₃]
  rw [← hΦ, comp_apply, ← hE, ← comp_apply Φ E, ← hg,
    bochnerDualMap_apply_of_ae_eq (coeFn_castLpₗᵢ_extendByZeroLpₗᵢ 𝕜 hs.nullMeasurableSet g)
      (ae_eq_refl _), bochnerDualMap_apply, ← integral_indicator hs]
  -- Both sides are the integral of `g (f)` over `s`.
  refine integral_congr_ae ?_
  filter_upwards [(ae_eq_restrict_iff_indicator_ae_eq hs).1 (LpToLpRestrictCLM_coeFn 𝕜 s f)]
    with x hx
  by_cases hxs : x ∈ s
  · simp only [indicator_of_mem hxs] at hx ⊢
    rw [hx]
  · simp [indicator_of_notMem hxs]

end TauCeti
