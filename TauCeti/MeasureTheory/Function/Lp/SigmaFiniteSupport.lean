/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Functionals on `Lᵖ` live on a σ-finite set

Let `1 < p < ∞`. On an arbitrary measure space, every bounded linear functional `Φ` on the Bochner
space `Lᵖ(μ; X)` is carried by a measurable set `s` on which `μ` is σ-finite: `Φ f = 0` for every
`f ∈ Lᵖ(μ; X)` vanishing almost everywhere on `s`
(`TauCeti.exists_sigmaFinite_restrict_forall_apply_eq_zero`). This reduces the representation of
functionals on `Lᵖ(μ; X)` for arbitrary `μ` to the σ-finite measure `μ.restrict s`.

The set `s` is the union of σ-finite supports of a sequence `fₙ` in the unit ball with
`‖Φ fₙ‖ → ‖Φ‖`. If `h` vanishes on `s` and `Φ h ≠ 0`, then for `t > 0` and suitable unimodular
scalars the vectors `fₙ` and `t h` have disjoint supports, so the `p`-th power of the norm is
additive on them (`MeasureTheory.AEDisjoint.eLpNorm_add_rpow`), and testing `Φ` on their sum gives
`‖Φ‖ + t ‖Φ h‖ ≤ ‖Φ‖ (1 + tᵖ ‖h‖ᵖ)`. Letting `t → 0` contradicts `p > 1`.

The hypothesis `p > 1` cannot be dropped: if `μ` is counting measure on an uncountable set, the
functional `f ↦ ∑ₓ f x` on `L¹(μ)` is carried by no countable set.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 1.3.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [SeminormedAddCommGroup E]

/-- The `p`-th power of the `Lᵖ` seminorm, `0 < p < ∞`, is additive on functions whose supports
are almost everywhere disjoint, provided `f` is almost everywhere strongly measurable. -/
theorem AEDisjoint.eLpNorm_add_rpow {f g : α → E} {p : ℝ≥0∞}
    (h : AEDisjoint μ (Function.support f) (Function.support g)) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (f + g) p μ ^ p.toReal = eLpNorm f p μ ^ p.toReal + eLpNorm g p μ ^ p.toReal := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  by_cases hg : AEStronglyMeasurable g μ
  swap
  · -- Both sides are infinite: `f + g` is not a.e. strongly measurable either.
    have hfg : ¬AEStronglyMeasurable (f + g) μ := fun hfg ↦ hg <| by simpa using hfg.sub hf
    simp [eLpNorm_of_not_aestronglyMeasurable hg, eLpNorm_of_not_aestronglyMeasurable hfg,
      ENNReal.top_rpow_of_pos hP]
  rw [eLpNorm_eq_eLpNorm' hp0 hp (hf.add hg), eLpNorm_eq_eLpNorm' hp0 hp hf,
    eLpNorm_eq_eLpNorm' hp0 hp hg, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hP,
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hP, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hP,
    ← lintegral_add_left' (hf.eNorm.pow_const _)]
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
  by_cases hfx : f x = 0
  · simp [hfx, ENNReal.zero_rpow_of_pos hP]
  · simp [Function.notMem_support.1 fun hgx ↦ hx ⟨Function.mem_support.2 hfx, hgx⟩,
      ENNReal.zero_rpow_of_pos hP]

end MeasureTheory

namespace TauCeti

variable {𝕜 S X : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The key estimate: if `f` lies in the closed unit ball of `Lᵖ(μ; X)` and vanishes almost
everywhere off a set `s`, while `h` vanishes almost everywhere on `s`, then for `τ ≥ 0`
`‖Φ f‖ + τ ‖Φ h‖ ≤ ‖Φ‖ (1 + τᴾ ‖h‖ᴾ)`, `P = p.toReal`. It is obtained by testing `Φ` on
`w • f + (τ v) • h` for unimodular scalars `w, v` turning `Φ f` and `Φ h` into their norms; the
supports are disjoint, so the `P`-th power of the norm of this vector is `‖f‖ᴾ + τᴾ ‖h‖ᴾ`. -/
private theorem norm_apply_add_mul_norm_apply_le (hp : p ≠ ∞) (Φ : StrongDual 𝕜 (Lp X p μ))
    {s : Set S} {f h : Lp X p μ} (hf1 : ‖f‖ ≤ 1) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0)
    (hhs : ∀ᵐ x ∂μ, x ∈ s → h x = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖Φ f‖ + τ * ‖Φ h‖ ≤ ‖Φ‖ * (1 + τ ^ p.toReal * ‖h‖ ^ p.toReal) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  obtain ⟨w, hw1, hw⟩ := RCLike.exists_norm_eq_mul_self (Φ f)
  obtain ⟨v, hv1, hv⟩ := RCLike.exists_norm_eq_mul_self (Φ h)
  set F := w • f
  set G := ((τ : 𝕜) * v) • h
  have hΦ : ‖Φ (F + G)‖ = ‖Φ f‖ + τ * ‖Φ h‖ := by
    have : Φ (F + G) = ((‖Φ f‖ + τ * ‖Φ h‖ : ℝ) : 𝕜) := by
      simp only [F, G, map_add, map_smul, smul_eq_mul, RCLike.ofReal_mul, hw, hv, mul_assoc]
    rw [this, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  -- The supports of `F` and `G` are almost everywhere disjoint.
  have hdisj : AEDisjoint μ (Function.support F) (Function.support G) := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hfs, hhs, Lp.coeFn_smul w f, Lp.coeFn_smul ((τ : 𝕜) * v) h]
      with x hfx hhx hFx hGx ⟨hFx', hGx'⟩
    by_cases hxs : x ∈ s
    · exact hGx' (by rw [hGx, Pi.smul_apply, hhx hxs, smul_zero])
    · exact hFx' (by rw [hFx, Pi.smul_apply, hfx hxs, smul_zero])
  have hnorm : ‖F + G‖ ^ p.toReal = ‖F‖ ^ p.toReal + ‖G‖ ^ p.toReal := by
    simp only [Lp.norm_def, ENNReal.toReal_rpow]
    rw [eLpNorm_congr_ae (Lp.coeFn_add F G),
      hdisj.eLpNorm_add_rpow hp0 hp (Lp.aestronglyMeasurable F),
      ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (Lp.eLpNorm_ne_top F))
        (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (Lp.eLpNorm_ne_top G))]
  have hle : ‖F + G‖ ≤ 1 + τ ^ p.toReal * ‖h‖ ^ p.toReal := by
    have h1 : 1 ≤ 1 + τ ^ p.toReal * ‖h‖ ^ p.toReal := le_add_of_nonneg_right (by positivity)
    refine (Real.rpow_le_rpow_iff (z := p.toReal) (norm_nonneg _) (by positivity)
      (by linarith)).1 ?_
    refine le_trans ?_ (Real.self_le_rpow_of_one_le h1 hP)
    rw [hnorm, norm_smul, norm_smul, hw1, one_mul, norm_mul, hv1, mul_one, RCLike.norm_ofReal,
      abs_of_nonneg hτ, Real.mul_rpow hτ (norm_nonneg _)]
    gcongr
    exact Real.rpow_le_one (norm_nonneg _) hf1 (by positivity)
  calc ‖Φ f‖ + τ * ‖Φ h‖ = ‖Φ (F + G)‖ := hΦ.symm
    _ ≤ ‖Φ‖ * ‖F + G‖ := Φ.le_opNorm _
    _ ≤ ‖Φ‖ * (1 + τ ^ p.toReal * ‖h‖ ^ p.toReal) := by gcongr

/-- **Functionals on `Lᵖ` live on a σ-finite set.** For `1 < p < ∞` and an arbitrary measure
`μ`, every bounded linear functional `Φ` on `Lᵖ(μ; X)` is carried by a measurable set `s` on which
`μ` is σ-finite: `Φ f = 0` whenever `f` vanishes almost everywhere on `s`. -/
theorem exists_sigmaFinite_restrict_forall_apply_eq_zero (hp1 : 1 < p) (hp : p ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp X p μ)) :
    ∃ s, MeasurableSet s ∧ SigmaFinite (μ.restrict s) ∧
      ∀ f : Lp X p μ, (f : S → X) =ᵐ[μ.restrict s] 0 → Φ f = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  -- Elements `f n` of the unit ball with `‖Φ (f n)‖ → ‖Φ‖`, and σ-finite sets `t n` carrying them.
  obtain ⟨r, -, hr, hrlim⟩ := exists_seq_strictMono_tendsto ‖Φ‖
  choose f hf1 hfr using fun n ↦ Φ.exists_lt_apply_of_lt_opNorm (hr n)
  choose t ht htf htσ using fun n ↦
    ((Lp.memLp (f n)).aefinStronglyMeasurable hp0 hp).exists_set_sigmaFinite
  have hs : MeasurableSet (⋃ n, t n) := .iUnion ht
  refine ⟨⋃ n, t n, hs, Measure.sigmaFinite_restrict_iUnion_of_sigmaFinite, fun h hh ↦ ?_⟩
  by_contra hΦh
  set P := p.toReal with hP_def
  have hP : 1 < P := by
    rw [hP_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hp hp1
  have hfs (n : ℕ) : ∀ᵐ x ∂μ, x ∉ ⋃ n, t n → f n x = 0 := by
    filter_upwards [(ae_restrict_iff' (ht n).compl).1 (htf n)] with x hx hxs
    exact hx fun hxt ↦ hxs (mem_iUnion_of_mem n hxt)
  -- Letting `n → ∞` in the key estimate and dividing by `τ > 0`.
  have key (τ : ℝ) (hτ : 0 < τ) : ‖Φ h‖ ≤ ‖Φ‖ * ‖h‖ ^ P * τ ^ (P - 1) := by
    have hlim : ‖Φ‖ + τ * ‖Φ h‖ ≤ ‖Φ‖ * (1 + τ ^ P * ‖h‖ ^ P) :=
      le_of_tendsto' (hrlim.add_const _) fun n ↦ by
        grw [(hfr n).le]
        exact norm_apply_add_mul_norm_apply_le hp Φ (hf1 n).le (hfs n)
          ((ae_restrict_iff' hs).1 hh) hτ.le
    rw [Real.rpow_sub_one hτ.ne', mul_div_assoc', le_div_iff₀ hτ, mul_comm]
    linarith
  -- Letting `τ → 0`: since `P > 1`, the right side of `key` tends to `0`.
  have htend : Tendsto (fun τ : ℝ ↦ ‖Φ‖ * ‖h‖ ^ P * τ ^ (P - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun τ : ℝ ↦ τ ^ (P - 1)) (𝓝 0) (𝓝 0) := by
      have := Real.continuousAt_rpow_const 0 (P - 1) (Or.inr (by linarith))
      rwa [ContinuousAt, Real.zero_rpow (by linarith)] at this
    simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul (‖Φ‖ * ‖h‖ ^ P)
  exact hΦh (norm_le_zero_iff.1 (ge_of_tendsto htend
    (eventually_nhdsWithin_of_forall fun τ hτ ↦ key τ hτ)))

end TauCeti
