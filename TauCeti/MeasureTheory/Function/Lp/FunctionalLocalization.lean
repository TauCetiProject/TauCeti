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

The set `s` is the union of σ-finite supports of a sequence `fₙ` in the unit ball with
`‖Φ fₙ‖ → ‖Φ‖`. For `h ∈ Lᵖ(μ; X)` and `τ > 0`, the functions `fₙ` and `τ 1_{sᶜ} h` have
disjoint supports, so the `p`-th power of the norm is additive on them, and testing `Φ` on
suitably rotated versions of their sum gives `‖Φ fₙ‖ + τ ‖Φ (1_{sᶜ} h)‖ ≤ ‖Φ‖ (1 + τᵖ ‖h‖ᵖ)`.
Letting `n → ∞` and then `τ → 0` shows `Φ (1_{sᶜ} h) = 0`, because `p > 1`.

This reduces duality of Bochner spaces on an arbitrary measure space to σ-finite restrictions of
the measure: if the integral pairing `L^q(μ|_s; X⋆) → (Lᵖ(μ|_s; X))⋆` is onto for every
measurable `s` with `μ|_s` σ-finite, then so is `L^q(μ; X⋆) → (Lᵖ(μ; X))⋆`
(`TauCeti.bochnerDualMap_surjective_of_forall_sigmaFinite_restrict`); the representing density
is extended by zero off `s`.

The hypothesis `p > 1` is needed: for counting measure on an uncountable set `I`, the functional
`f ↦ ∑ i, f i` on `L¹ = ℓ¹(I)` is carried by no countable set.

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

/-- The key estimate: if `f` lies in the closed unit ball of `Lᵖ(μ; X)`, `h ∈ Lᵖ(μ; X)` and
`τ ≥ 0`, then `‖Φ (1_s f)‖ + τ ‖Φ (1_{sᶜ} h)‖ ≤ ‖Φ‖ (1 + τᴾ ‖h‖ᴾ)`, where `P = p.toReal`. -/
private theorem norm_apply_add_mul_norm_apply_le (hp : p ≠ ∞) (Φ : StrongDual 𝕜 (Lp X p μ))
    {s : Set S} (hs : MeasurableSet s) {f : Lp X p μ} (hf : ‖f‖ ≤ 1) (h : Lp X p μ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    ‖Φ (Lp.indicatorMultiplication 𝕜 p hs f)‖ +
        τ * ‖Φ (Lp.indicatorMultiplication 𝕜 p hs.compl h)‖ ≤
      ‖Φ‖ * (1 + τ ^ p.toReal * ‖h‖ ^ p.toReal) := by
  set Ms := (Lp.indicatorMultiplication 𝕜 p hs : Lp X p μ →L[𝕜] Lp X p μ)
  set Mc := (Lp.indicatorMultiplication 𝕜 p hs.compl : Lp X p μ →L[𝕜] Lp X p μ)
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  -- Test `Φ` on `u = 1_s (w f) + 1_{sᶜ} (τ v h)`, with unimodular scalars `w, v` rotating both
  -- values of `Φ` to nonnegative reals.
  obtain ⟨w, hw1, hw⟩ := RCLike.exists_norm_eq_mul_self (Φ (Ms f))
  obtain ⟨v, hv1, hv⟩ := RCLike.exists_norm_eq_mul_self (Φ (Mc h))
  set u := Ms (w • f) + Mc (((τ : 𝕜) * v) • h)
  have hΦu : Φ u = ((‖Φ (Ms f)‖ + τ * ‖Φ (Mc h)‖ : ℝ) : 𝕜) := by
    simp only [u, map_add, map_smul, smul_eq_mul, mul_assoc, ← hw, ← hv]
    push_cast
    ring
  set c := 1 + τ ^ p.toReal * ‖h‖ ^ p.toReal
  -- The supports of the two summands are disjoint, so `‖u‖ᴾ ≤ 1 + τᴾ ‖h‖ᴾ`, hence `‖u‖ ≤ c`.
  have hu : ‖u‖ ≤ c := by
    have hpow : ‖u‖ ^ p.toReal ≤ c := by
      rw [Lp.norm_indicatorMultiplication_add_rpow_of_aedisjoint hp hs hs.compl
        disjoint_compl_right.aedisjoint]
      have h₁ : ‖Ms (w • f)‖ ≤ 1 :=
        (Lp.norm_indicatorMultiplication_apply_le hs _).trans (by rwa [norm_smul, hw1, one_mul])
      have h₂ : ‖Mc (((τ : 𝕜) * v) • h)‖ ≤ τ * ‖h‖ :=
        (Lp.norm_indicatorMultiplication_apply_le hs.compl _).trans_eq (by
          rw [norm_smul, norm_mul, hv1, mul_one, RCLike.norm_ofReal, abs_of_nonneg hτ])
      calc _ ≤ 1 ^ p.toReal + (τ * ‖h‖) ^ p.toReal := by gcongr
        _ = c := by rw [Real.one_rpow, Real.mul_rpow hτ (norm_nonneg _)]
    by_contra hlt
    have h1 : 1 ≤ ‖u‖ := (le_add_of_nonneg_right (by positivity)).trans (not_le.1 hlt).le
    exact hlt ((Real.self_le_rpow_of_one_le h1 hP).trans hpow)
  calc ‖Φ (Ms f)‖ + τ * ‖Φ (Mc h)‖ = ‖Φ u‖ := by
        rw [hΦu, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    _ ≤ ‖Φ‖ * ‖u‖ := Φ.le_opNorm u
    _ ≤ ‖Φ‖ * c := by gcongr

/-- **Functionals on `Lᵖ` live on σ-finite sets.** For `1 < p < ∞` and an arbitrary measure `μ`,
every bounded linear functional `Φ` on `Lᵖ(μ; X)` is carried by a measurable set `s` on which `μ`
is σ-finite: `Φ (1_s f) = Φ f` for every `f ∈ Lᵖ(μ; X)`. -/
theorem exists_sigmaFinite_comp_indicatorMultiplication_eq (hp1 : 1 < p) (hp : p ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp X p μ)) :
    ∃ (s : Set S) (hs : MeasurableSet s), SigmaFinite (μ.restrict s) ∧
      Φ ∘L Lp.indicatorMultiplication 𝕜 p hs = Φ := by
  -- Elements `f n` of the unit ball with `‖Φ (f n)‖ → ‖Φ‖`, and σ-finite sets `t n` carrying them.
  obtain ⟨r, -, hr, hrlim⟩ := exists_seq_strictMono_tendsto ‖Φ‖
  choose f hf1 hfr using fun n ↦ Φ.exists_lt_apply_of_lt_opNorm (hr n)
  choose t ht htf htσ using fun n ↦
    (Lp.finStronglyMeasurable (f n) (zero_lt_one.trans hp1).ne' hp).exists_set_sigmaFinite
  have hs : MeasurableSet (⋃ n, t n) := .iUnion ht
  have hfs (n : ℕ) : Lp.indicatorMultiplication 𝕜 p hs (f n) = f n :=
    Lp.indicatorMultiplication_eq_self_of_ae_notMem hs <| ae_of_all _ fun x hx ↦
      htf n x fun hxt ↦ hx (mem_iUnion_of_mem n hxt)
  refine ⟨_, hs, Measure.sigmaFinite_restrict_iUnion_of_sigmaFinite,
    ContinuousLinearMap.ext fun g ↦ ?_⟩
  set P := p.toReal with hP_def
  have hP : 1 < P := by
    rw [hP_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hp hp1
  set a := ‖Φ (Lp.indicatorMultiplication 𝕜 p hs.compl g)‖
  -- Letting `n → ∞` in the key estimate and dividing by `τ > 0`.
  have key (τ : ℝ) (hτ : 0 < τ) : a ≤ ‖Φ‖ * ‖g‖ ^ P * τ ^ (P - 1) := by
    have hlim : ‖Φ‖ + τ * a ≤ ‖Φ‖ * (1 + τ ^ P * ‖g‖ ^ P) :=
      le_of_tendsto' (hrlim.add_const _) fun n ↦ by
        grw [(hfr n).le]
        simpa only [hfs n] using norm_apply_add_mul_norm_apply_le hp Φ hs (hf1 n).le g hτ.le
    rw [Real.rpow_sub_one hτ.ne', mul_div_assoc', le_div_iff₀ hτ]
    linarith
  -- Letting `τ → 0`: since `P > 1`, the right side of `key` tends to `0`, so `Φ (1_{sᶜ} g) = 0`.
  have htend : Tendsto (fun τ : ℝ ↦ ‖Φ‖ * ‖g‖ ^ P * τ ^ (P - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun τ : ℝ ↦ τ ^ (P - 1)) (𝓝 0) (𝓝 0) := by
      have := Real.continuousAt_rpow_const 0 (P - 1) (Or.inr (by linarith))
      rwa [ContinuousAt, Real.zero_rpow (by linarith)] at this
    simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul (‖Φ‖ * ‖g‖ ^ P)
  have hzero : Φ (Lp.indicatorMultiplication 𝕜 p hs.compl g) = 0 :=
    norm_le_zero_iff.1 (ge_of_tendsto htend (eventually_nhdsWithin_of_forall key))
  rw [comp_apply]
  conv_rhs => rw [← Lp.indicatorMultiplication_add_compl (𝕜 := 𝕜) hs g]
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
    (extendByZeroRestrict 𝕜 μ hs.nullMeasurableSet).toContinuousLinearMap
  obtain ⟨g, hg⟩ := h s hs hσ (Φ ∘L E)
  refine ⟨extendByZeroRestrict 𝕜 μ hs.nullMeasurableSet g, ContinuousLinearMap.ext fun f ↦ ?_⟩
  set f' := LpToLpRestrictCLM S X 𝕜 μ p s f
  -- The extension of the restriction of `f` is `1_s f`, so `Φ f = (Φ ∘ E) f'`.
  have hE : E f' = Lp.indicatorMultiplication 𝕜 p hs f :=
    extendByZeroRestrict_LpToLpRestrictCLM hs f
  rw [← hΦ, comp_apply, ← hE, ← comp_apply Φ E, ← hg,
    bochnerDualMap_apply_of_ae_eq (coeFn_extendByZeroRestrict 𝕜 hs.nullMeasurableSet g)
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
