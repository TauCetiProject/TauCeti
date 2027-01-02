/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Order.Filter.AtTopBot.CompleteLattice
import TauCeti.Topology.Algebra.InfiniteSum.Cumulative

/-!
# The `Lᵖ` integral is bounded by the `p`-th power of the `Lᵖ` seminorm

For a finite exponent `p ≠ 0`, Mathlib's `MeasureTheory.eLpNorm_nnreal_pow_eq_lintegral` identifies
`eLpNorm f p μ ^ p` with `∫⁻ ‖f‖ₑ ^ p ∂μ` for an almost everywhere strongly measurable `f`. Without
measurability the seminorm is `∞` by convention, so the inequality
`∫⁻ ‖f‖ₑ ^ p ∂μ ≤ eLpNorm f p μ ^ p` holds for every `f`
(`TauCeti.lintegral_rpow_enorm_le_rpow_eLpNorm`). This is the form in which a bound on the `Lᵖ`
seminorm is used to bound an integral, with no measurability side condition; in particular
convergence to zero in `Lᵖ` gives convergence to zero of the integrals
(`TauCeti.tendsto_lintegral_rpow_enorm_of_tendsto_eLpNorm`), and a bound `M` on the seminorm of
`G ∘ X` gives `∫⁻ ‖G‖ₑ ^ p ∂(μ.map X) ≤ M ^ p`
(`TauCeti.lintegral_rpow_enorm_map_le_of_eLpNorm_comp_le`). For a natural
exponent `n ≠ 0` and measurable `f` the identity reads `∫⁻ ‖f‖ₑ ^ n ∂μ = eLpNorm f n μ ^ n`
(`TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow`); for `n = 2` and `f` with values in `[0, ∞]` it
reads `eLpNorm f 2 μ ^ 2 = ∫⁻ f ^ 2 ∂μ` (`TauCeti.eLpNorm_two_sq_eq_lintegral_sq`). For an
almost everywhere strongly measurable `f` and `p ≠ 0, ∞` in `ℝ≥0∞`, the two sides agree
(`MeasureTheory.lintegral_rpow_enorm_eq_eLpNorm_rpow`), so `∫⁻ ‖f‖ₑ ^ p ∂μ ≤ t ^ p` gives
`eLpNorm f p μ ≤ t` (`MeasureTheory.eLpNorm_le_of_lintegral_rpow_le`). In particular a pointwise
bound `‖k x‖ ^ q ≤ t ^ (q - p) ‖f x‖ ^ p` with `t = ‖f‖_p` integrates to `‖k‖_q ≤ t`
(`MeasureTheory.eLpNorm_le_of_rpow_le_rpow_mul`). For `p ≠ 0`, dividing by a constant `c`
divides the seminorm by `c`: `eLpNorm (‖f‖ₑ / c) p μ = eLpNorm f p μ / c`
(`MeasureTheory.eLpNorm_enorm_div_const`).

For finite nonzero exponents `p` and `q`, the same identification turns a comparison
`‖f‖_q ≤ K ‖f‖_p` of seminorms into the inequality
`∫⁻ ‖f‖ₑ ^ q ≤ K ^ q (∫⁻ ‖f‖ₑ ^ p) ^ (q / p)` between lintegrals of powers
(`MeasureTheory.eLpNorm_le_mul_eLpNorm_iff_lintegral_rpow`).

Consequently a function in `Lᵖ` for `p ≠ 0` is finite almost everywhere
(`MeasureTheory.MemLp.ae_enorm_lt_top`), including for `p = ∞`. For a real exponent `p > 0`, a
function in `L^{ofReal p}` has finite `p`-th power integral `∫⁻ ‖f‖ₑ ^ p ∂μ`
(`MeasureTheory.MemLp.lintegral_enorm_rpow_ne_top`). Conversely, for `p ≥ 0`, an almost everywhere
strongly measurable function whose `p`-th power integral is finite is in `L^{ofReal p}`
(`MeasureTheory.AEStronglyMeasurable.memLp_ofReal_of_lintegral_rpow_eNorm_lt_top`).

For an almost everywhere strongly measurable function, square integrability is equivalent to
finiteness of the lower integral of its squared extended norm
(`MeasureTheory.AEStronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top`). Hence adding a
square integrable function to one that is not square integrable gives a function whose squared
extended norm has lower integral `∞` (`MeasureTheory.lintegral_enorm_add_sq_eq_top_of_not_memLp`).

The same identification gives monotone convergence for the seminorm: the `Lᵖ` seminorm of the
supremum of an increasing sequence of functions with values in `[0, ∞]` is the supremum of their
seminorms (`MeasureTheory.eLpNorm_iSup_eq_iSup_eLpNorm`), also for `p = ∞`. The same holds for a
family indexed by a directed order, possibly uncountable, whose filter `atTop` is countably
generated, through its running suprema `⨆ t ≤ T, f t` when these are almost everywhere measurable
(`MeasureTheory.eLpNorm_iSup_eq_iSup_eLpNorm_biSup_le`). If the members of such a family are almost
everywhere measurable and the family is monotone almost everywhere, each running supremum agrees
almost everywhere with a member, and the seminorm of the supremum is the supremum of the seminorms
(`MeasureTheory.eLpNorm_iSup_eq_iSup_eLpNorm_of_monotone`). For two families indexed by such an
order without maximal elements, this computes the seminorm of the larger of one supremum and a
multiple of the other from the suprema up to each index, when these are almost everywhere measurable
(`MeasureTheory.eLpNorm_max_iSup_eq_iSup_eLpNorm`). Likewise the seminorm of a sum over a nonempty
directed order whose filter `atTop` is countably generated is the supremum of the seminorms of its
cumulative sums, when these are almost everywhere measurable
(`MeasureTheory.eLpNorm_add_tsum_eq_iSup_eLpNorm`). Fatou's lemma bounds
the seminorm of an almost everywhere limit of such functions by the `liminf` of their seminorms
(`MeasureTheory.eLpNorm_le_liminf_eLpNorm_of_ae_tendsto`), also for `p = ∞`. More generally, a
function dominated almost everywhere by the pointwise `liminf` of such functions has seminorm at
most the `liminf` of their seminorms (`MeasureTheory.eLpNorm_le_liminf_of_ae_le_liminf`), even
when the sequence itself does not converge. It also shows that a maximal inequality in `L²` strictly
before the minimum of a random time `τ` and of each time of a localizing sequence holds strictly
before `τ` (`MeasureTheory.lintegral_iSup_lt_sq_le_of_forall_eLpNorm_min_le`). With the triangle
inequality the identification gives Minkowski's inequality for series: for `1 ≤ p` the `Lᵖ`
seminorm of the sum of a countable family of functions with values in `[0, ∞]` is at most the sum
of their seminorms (`MeasureTheory.eLpNorm_tsum_le`). In particular a step function `∑ᵢ cᵢ 1_{Aᵢ}`
has `Lᵖ` seminorm at most `∑ᵢ cᵢ μ(Aᵢ) ^ (1 / p)` (`MeasureTheory.eLpNorm_tsum_indicator_const_le`).
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

variable {α ε : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace ε] [ContinuousENorm ε]

namespace TauCeti

/-- For `p ≠ 0`, the integral `∫⁻ ‖f‖ₑ ^ p ∂μ` is at most `eLpNorm f p μ ^ p`, whether or not `f` is
almost everywhere strongly measurable. -/
theorem lintegral_rpow_enorm_le_rpow_eLpNorm {p : ℝ≥0} (hp : p ≠ 0) (f : α → ε) :
    ∫⁻ x, ‖f x‖ₑ ^ (p : ℝ) ∂μ ≤ eLpNorm f p μ ^ (p : ℝ) := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact (eLpNorm_nnreal_pow_eq_lintegral hp hf).ge
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.top_rpow_of_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp))]
    exact le_top

/-- For `0 < p` and an almost everywhere measurable `X`, a bound `M` on the `Lᵖ` seminorm of `G ∘ X`
bounds the integral of `‖G‖ₑ ^ p` against the image measure by `M ^ p`, whether or not `G` is almost
everywhere strongly measurable. -/
theorem lintegral_rpow_enorm_map_le_of_eLpNorm_comp_le {β : Type*} [MeasurableSpace β] {X : α → β}
    {G : β → ε} {p : ℝ} (hp : 0 < p) (hX : AEMeasurable X μ) {M : ℝ≥0∞}
    (hM : eLpNorm (G ∘ X) (.ofReal p) μ ≤ M) : ∫⁻ x, ‖G x‖ₑ ^ p ∂μ.map X ≤ M ^ p := by
  have h := lintegral_rpow_enorm_le_rpow_eLpNorm (μ := μ) (Real.toNNReal_pos.2 hp).ne' (G ∘ X)
  rw [Real.coe_toNNReal p hp.le] at h
  exact ((lintegral_map_le _ hX).trans h).trans (ENNReal.rpow_le_rpow hM hp.le)

/-- For `n ≠ 0`, the `n`-th power of the `Lⁿ` seminorm of an almost everywhere strongly measurable
function is the integral of `‖f‖ₑ ^ n`. -/
theorem lintegral_enorm_pow_eq_eLpNorm_pow {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {n : ℕ} (hn : n ≠ 0) {f : α → ε}
    (hf : AEStronglyMeasurable f μ) : ∫⁻ x, ‖f x‖ₑ ^ n ∂μ = eLpNorm f n μ ^ n := by
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := (n : ℝ≥0)) (Nat.cast_ne_zero.2 hn) hf).symm

/-- The square of the `L²` seminorm of an almost everywhere measurable function into `[0, ∞]` is
the integral of its square. -/
theorem eLpNorm_two_sq_eq_lintegral_sq {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, f x ^ 2 ∂μ := by
  simpa using (lintegral_enorm_pow_eq_eLpNorm_pow two_ne_zero hf.aestronglyMeasurable).symm

/-- If the `Lᵖ` seminorms of `f i` tend to zero, `p ≠ 0`, so do the integrals of `‖f i‖ₑ ^ p`. No
measurability is needed. -/
theorem tendsto_lintegral_rpow_enorm_of_tendsto_eLpNorm {ι : Type*} {l : Filter ι} {p : ℝ≥0}
    (hp : p ≠ 0) {f : ι → α → ε} (hf : Tendsto (fun i ↦ eLpNorm (f i) p μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x, ‖f i x‖ₑ ^ (p : ℝ) ∂μ) l (𝓝 0) := by
  have h := ((ENNReal.continuous_rpow_const (y := (p : ℝ))).tendsto 0).comp hf
  rw [ENNReal.zero_rpow_of_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp))] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun i ↦ lintegral_rpow_enorm_le_rpow_eLpNorm hp (f i)

end TauCeti

namespace MeasureTheory

/-- An almost everywhere strongly measurable function is in `L²` exactly when the lower
integral of its squared extended norm is finite. -/
theorem AEStronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top
    {ε : Type*} [TopologicalSpace ε] [ENorm ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num) (by norm_num) hf]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

/-- For a real exponent `p ≥ 0`, an almost everywhere strongly measurable function whose `p`-th
power integral `∫⁻ ‖f‖ₑ ^ p ∂μ` is finite is in `L^{ofReal p}`. -/
theorem AEStronglyMeasurable.memLp_ofReal_of_lintegral_rpow_eNorm_lt_top
    {ε : Type*} [TopologicalSpace ε] [ENorm ε] {f : α → ε} (hf : AEStronglyMeasurable f μ) {p : ℝ}
    (hp : 0 ≤ p) (h : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ∞) : MemLp f (.ofReal p) μ := by
  rcases hp.eq_or_lt with rfl | hp
  · rw [ENNReal.ofReal_zero, memLp_zero_iff]
    exact ⟨hf, (measure_mono (Set.subset_univ _)).trans_lt (by simpa using h)⟩
  · rwa [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
      hf, ENNReal.toReal_ofReal hp.le]

/-- If an almost everywhere strongly measurable `f` is not in `L²` and `g` is, then `f + g` is not
in `L²` either: the lower integral of its squared extended norm is `∞`. -/
theorem lintegral_enorm_add_sq_eq_top_of_not_memLp {E : Type*} [NormedAddCommGroup E]
    {f g : α → E} (hf : AEStronglyMeasurable f μ) (hf₂ : ¬MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫⁻ x, ‖f x + g x‖ₑ ^ 2 ∂μ = ∞ :=
  not_lt_top_iff.1 <| mt (hf.add hg.aestronglyMeasurable).memLp_two_iff_lintegral_enorm_sq_lt_top.2
    (mt (memLp_add_iff_memLp_left hg).1 hf₂)

/-- For `p ≠ 0, ∞`, the integral of `‖f‖ₑ ^ p` is the `p`-th power of the `Lᵖ` seminorm of `f`. -/
theorem lintegral_rpow_enorm_eq_eLpNorm_rpow {f : α → ε} {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ = eLpNorm f p μ ^ p.toReal := by
  rw [eLpNorm_eq_eLpNorm' hp0 hp hf,
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp0 hp)]

/-- If `∫ ‖k‖ ^ q ≤ t ^ q` then `‖k‖_q ≤ t`. -/
theorem eLpNorm_le_of_lintegral_rpow_le {k : α → ε} {q : ℝ≥0∞} {t : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) (hk : AEStronglyMeasurable k μ) (h : ∫⁻ x, ‖k x‖ₑ ^ q.toReal ∂μ ≤ t ^ q.toReal) :
    eLpNorm k q μ ≤ t := by
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  rw [← ENNReal.rpow_le_rpow_iff hq', ← lintegral_rpow_enorm_eq_eLpNorm_rpow hq0 hq hk]
  exact h

/-- For `p ≠ 0`, the `Lᵖ` seminorm of `x ↦ ‖f x‖ₑ / c` is `eLpNorm f p μ / c`. -/
theorem eLpNorm_enorm_div_const {f : α → ε} {p : ℝ≥0∞} (hp : p ≠ 0)
    (hf : AEStronglyMeasurable f μ) (c : ℝ≥0∞) :
    eLpNorm (fun x => ‖f x‖ₑ / c) p μ = eLpNorm f p μ / c := by
  simp_rw [div_eq_mul_inv, mul_comm _ c⁻¹]
  rw [eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hp), eLpNorm_eNorm _ hf]

/-- If `‖f‖_q ≤ M` for `M ≠ 0, ∞`, then `∫ M ^ (r - q) ‖f‖ ^ q ≤ M ^ r` for every real `r`. -/
theorem lintegral_rpow_sub_mul_rpow_enorm_le {f : α → ε} {q M : ℝ≥0∞} (r : ℝ) (hq0 : q ≠ 0)
    (hq : q ≠ ∞) (hM0 : M ≠ 0) (hM : M ≠ ∞) (hf : AEStronglyMeasurable f μ)
    (hfM : eLpNorm f q μ ≤ M) :
    ∫⁻ x, M ^ (r - q.toReal) * ‖f x‖ₑ ^ q.toReal ∂μ ≤ M ^ r := by
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hM0 hM),
    lintegral_rpow_enorm_eq_eLpNorm_rpow hq0 hq hf]
  calc M ^ (r - q.toReal) * eLpNorm f q μ ^ q.toReal
      ≤ M ^ (r - q.toReal) * M ^ q.toReal := by gcongr
    _ = M ^ r := by rw [← ENNReal.rpow_add _ _ hM0 hM, sub_add_cancel]

/-- If `‖k x‖ ^ q ≤ t ^ (q - p) ‖f x‖ ^ p` pointwise, where `t = ‖f‖_p`, then `‖k‖_q ≤ t`. -/
theorem eLpNorm_le_of_rpow_le_rpow_mul {f k : α → ε} {p q : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hq0 : q ≠ 0) (hq : q ≠ ∞) (hf : AEStronglyMeasurable f μ)
    (hk : AEStronglyMeasurable k μ) (ht0 : eLpNorm f p μ ≠ 0) (ht : eLpNorm f p μ ≠ ∞)
    (hkf : ∀ x, ‖k x‖ₑ ^ q.toReal ≤
      eLpNorm f p μ ^ (q.toReal - p.toReal) * ‖f x‖ₑ ^ p.toReal) :
    eLpNorm k q μ ≤ eLpNorm f p μ :=
  eLpNorm_le_of_lintegral_rpow_le hq0 hq hk <| (lintegral_mono hkf).trans <|
    lintegral_rpow_sub_mul_rpow_enorm_le _ hp0 hp ht0 ht hf le_rfl

/-- **Monotone convergence for the `Lᵖ` seminorm.** The `Lᵖ` seminorm of the pointwise supremum
of an almost everywhere increasing sequence of almost everywhere measurable functions with values
in `[0, ∞]` is the supremum of their `Lᵖ` seminorms. -/
theorem eLpNorm_iSup_eq_iSup_eLpNorm {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ)
    (hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x) {p : ℝ≥0∞} :
    eLpNorm (fun x ↦ ⨆ n, f n x) p μ = ⨆ n, eLpNorm (f n) p μ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · -- At `p = ∞` each `f n` is bounded almost everywhere by its essential supremum.
    refine le_antisymm ?_ (iSup_le fun n ↦
      eLpNorm_mono_eNorm (hf n).aestronglyMeasurable fun x ↦ ?_)
    · rw [eLpNorm_exponent_top (AEMeasurable.iSup hf).aestronglyMeasurable, eLpNormEssSup]
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_all_iff.2 fun n ↦ ae_le_eLpNormEssSup (f := f n) (μ := μ)] with x hx
      simp only [eNorm_eq_self] at hx ⊢
      exact iSup_mono fun n ↦
        (hx n).trans_eq (eLpNorm_exponent_top (hf n).aestronglyMeasurable).symm
    · simpa only [eNorm_eq_self] using le_iSup (fun n ↦ f n x) n
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [eLpNorm_exponent_zero (AEMeasurable.iSup hf).aestronglyMeasurable,
      eLpNorm_exponent_zero (hf _).aestronglyMeasurable, iSup_const]
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      (AEMeasurable.iSup hf).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hf _).aestronglyMeasurable, eNorm_eq_self,
    ENNReal.iSup_rpow_of_pos hr]
  rw [lintegral_iSup' (fun n ↦ (hf n).pow_const _)
    (hmono.mono fun x hx m n hmn ↦ ENNReal.rpow_le_rpow (hx hmn) hr.le),
    ENNReal.iSup_rpow_of_pos (by positivity)]

/-- **Monotone convergence for the `Lᵖ` seminorm of a running supremum.** For a family of functions
with values in `[0, ∞]` indexed by a directed order whose filter `atTop` is countably generated, and
whose running suprema `⨆ t ≤ T, f t` are almost everywhere measurable, the `Lᵖ` seminorm of the
supremum over all indices is the supremum over `T` of the `Lᵖ` seminorms of the running suprema.
The index need not be countable. -/
theorem eLpNorm_iSup_eq_iSup_eLpNorm_biSup_le {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [(atTop : Filter ι).IsCountablyGenerated] {f : ι → α → ℝ≥0∞}
    (hf : ∀ T, AEMeasurable (fun x ↦ ⨆ t ≤ T, f t x) μ) {p : ℝ≥0∞} :
    eLpNorm (fun x ↦ ⨆ t, f t x) p μ = ⨆ T, eLpNorm (fun x ↦ ⨆ t ≤ T, f t x) p μ := by
  cases isEmpty_or_nonempty ι
  · simp
  have h := TauCeti.map_iSup_eq_iSup_map_biSup_le (f := f) (Φ := fun g ↦ eLpNorm g p μ)
    fun u hu ↦ by
      simpa only [← iSup_apply] using eLpNorm_iSup_eq_iSup_eLpNorm (fun n ↦ hf (u n))
        (ae_of_all _ fun x _ _ hmn ↦ biSup_mono fun _ ht ↦ ht.trans (hu hmn))
  simpa only [← iSup_apply] using h

/-- **Monotone convergence for the `Lᵖ` seminorm along a directed order.** For a family of almost
everywhere measurable functions with values in `[0, ∞]` that is monotone almost everywhere and
indexed by a directed order whose filter `atTop` is countably generated, the `Lᵖ` seminorm of the
supremum is the supremum of the `Lᵖ` seminorms. The index need not be countable. -/
theorem eLpNorm_iSup_eq_iSup_eLpNorm_of_monotone {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [(atTop : Filter ι).IsCountablyGenerated] {f : ι → α → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ)
    (hmono : ∀ᵐ x ∂μ, Monotone fun i ↦ f i x) {p : ℝ≥0∞} :
    eLpNorm (fun x ↦ ⨆ i, f i x) p μ = ⨆ i, eLpNorm (f i) p μ := by
  have h (i : ι) : (fun x ↦ ⨆ j ≤ i, f j x) =ᵐ[μ] f i :=
    hmono.mono fun _ hx ↦ biSup_le_eq_of_monotone hx i
  rw [eLpNorm_iSup_eq_iSup_eLpNorm_biSup_le fun i ↦ (hf i).congr (h i).symm]
  exact iSup_congr fun i ↦ eLpNorm_congr_ae (h i)

/-- **Monotone convergence for the maximum of two suprema.** For two families of functions with
values in `[0, ∞]`, indexed by a directed order without maximal elements whose filter `atTop` is
countably generated, and whose running suprema `⨆ i ≤ n, f i` and `⨆ i < n, g i` are almost
everywhere measurable, the `Lᵖ` seminorm of `max (⨆ i, f i) (c * ⨆ i, g i)` is the supremum over
`n` of those of `max (⨆ i ≤ n, f i) (c * ⨆ i < n, g i)`. The index need not be countable. -/
theorem eLpNorm_max_iSup_eq_iSup_eLpNorm {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [NoMaxOrder ι] [(atTop : Filter ι).IsCountablyGenerated] {f g : ι → α → ℝ≥0∞}
    (hf : ∀ n, AEMeasurable (fun x ↦ ⨆ i ≤ n, f i x) μ)
    (hg : ∀ n, AEMeasurable (fun x ↦ ⨆ i < n, g i x) μ) (c : ℝ≥0∞) {p : ℝ≥0∞} :
    eLpNorm (fun x ↦ max (⨆ i, f i x) (c * ⨆ i, g i x)) p μ =
      ⨆ n, eLpNorm (fun x ↦ max (⨆ i ≤ n, f i x) (c * ⨆ i < n, g i x)) p μ := by
  have hsup (x : α) : max (⨆ i, f i x) (c * ⨆ i, g i x) =
      ⨆ n, max (⨆ i ≤ n, f i x) (c * ⨆ i < n, g i x) := by
    rw [iSup_sup_eq, ← ENNReal.mul_iSup, biSup_le_eq_iSup, biSup_lt_eq_iSup]
  simp only [hsup]
  refine eLpNorm_iSup_eq_iSup_eLpNorm_of_monotone (fun n ↦ (hf n).max ((hg n).const_mul c))
    (ae_of_all _ fun x i j hij ↦ ?_)
  exact max_le_max (biSup_mono fun _ hk ↦ hk.trans hij)
    (mul_le_mul_right (biSup_mono fun _ hk ↦ hk.trans_le hij) c)

/-- **Monotone convergence for the `Lᵖ` seminorm of a cumulative sum.** Let `a` be an almost
everywhere measurable function and `d` a family of functions, all with values in `[0, ∞]`. If `d` is
indexed by a nonempty directed order whose filter `atTop` is countably generated, and its cumulative
sums `∑_{i ≤ n} d i` are almost everywhere measurable, then the `Lᵖ` seminorm of `a + ∑ᵢ d i` is the
supremum over `n` of those of `a + ∑_{i ≤ n} d i`. The index need not be countable. -/
theorem eLpNorm_add_tsum_eq_iSup_eLpNorm {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    [(atTop : Filter ι).IsCountablyGenerated] {a : α → ℝ≥0∞} {d : ι → α → ℝ≥0∞}
    (ha : AEMeasurable a μ) (hd : ∀ n : ι, AEMeasurable (fun x ↦ ∑' i : Set.Iic n, d i x) μ)
    {p : ℝ≥0∞} :
    eLpNorm (fun x ↦ a x + ∑' i, d i x) p μ =
      ⨆ n : ι, eLpNorm (fun x ↦ a x + ∑' i : Set.Iic n, d i x) p μ := by
  have hmono (x : α) : Monotone fun n : ι ↦ ∑' i : Set.Iic n, d i x := fun _ _ hmn ↦
    tsum_mono_subtype (d · x) (Set.Iic_subset_Iic.2 hmn)
  simp only [TauCeti.tsum_eq_iSup_tsum_Iic (ι := ι), ENNReal.add_iSup]
  exact eLpNorm_iSup_eq_iSup_eLpNorm_of_monotone
    (f := fun n x ↦ a x + ∑' i : Set.Iic n, d i x) (fun n ↦ ha.add (hd n))
    (ae_of_all _ fun x ↦ (hmono x).const_add (a x))

/-- **Minkowski's inequality for series.** For `1 ≤ p`, the `Lᵖ` seminorm of the pointwise sum of
a countable family of almost everywhere measurable functions with values in `[0, ∞]` is at most the
sum of their `Lᵖ` seminorms. -/
theorem eLpNorm_tsum_le {ι : Type*} [Countable ι] {f : ι → α → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∑' i, f i x) p μ ≤ ∑' i, eLpNorm (f i) p μ := by
  have := Encodable.ofCountable ι
  -- The indices of code below `n` form an increasing sequence of finite sets exhausting `ι`.
  set s : ℕ → Finset ι := fun n ↦
    (Finset.range n).preimage Encodable.encode Encodable.encode_injective.injOn
  have hs : ∀ t : Finset ι, ∃ n, t ⊆ s n := fun t ↦
    ⟨t.sup Encodable.encode + 1, fun i hi ↦ by
      simpa [s, Nat.lt_succ_iff] using Finset.le_sup (f := Encodable.encode) hi⟩
  have hmono : Monotone s := fun m n hmn i ↦ by
    simpa [s] using fun h ↦ h.trans_le hmn
  simp_rw [tsum_eq_iSup_sum' s hs]
  rw [eLpNorm_iSup_eq_iSup_eLpNorm (fun n ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦ hf i)
    (ae_of_all _ fun x m n hmn ↦ Finset.sum_le_sum_of_subset (hmono hmn))]
  exact iSup_mono fun n ↦ by
    simpa only [Finset.sum_fn] using eLpNorm_sum_le (s := s n) (f := f) (μ := μ) hp

/-- For `1 ≤ p`, the `Lᵖ` seminorm of a step function `∑ᵢ cᵢ 1_{Aᵢ}` over countably many null
measurable sets is at most `∑ᵢ cᵢ μ(Aᵢ) ^ (1 / p)`. -/
theorem eLpNorm_tsum_indicator_const_le {ι : Type*} [Countable ι] {A : ι → Set α}
    (hA : ∀ i, NullMeasurableSet (A i) μ) (c : ι → ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∑' i, (A i).indicator (fun _ ↦ c i) x) p μ ≤
      ∑' i, c i * μ (A i) ^ (1 / p.toReal) :=
  (eLpNorm_tsum_le (fun i ↦ aemeasurable_const.indicator₀ (hA i)) hp).trans <|
    tsum_le_tsum fun i ↦ by
      simpa only [eNorm_eq_self] using eLpNorm_indicator_const_le (c i) p (hA i)

/-- **Fatou's inequality with domination.** If `H ≤ liminf h n` almost everywhere, then its
`Lᵖ` seminorm is at most `liminf ‖h n‖_p`, including at `p = ∞`. -/
theorem eLpNorm_le_liminf_of_ae_le_liminf {p : ℝ≥0∞} {h : ℕ → α → ℝ≥0∞} {H : α → ℝ≥0∞}
    (hh : ∀ n, AEMeasurable (h n) μ) (hH : AEMeasurable H μ)
    (hle : ∀ᵐ x ∂μ, H x ≤ liminf (fun n ↦ h n x) atTop) :
    eLpNorm H p μ ≤ liminf (fun n ↦ eLpNorm (h n) p μ) atTop := by
  simp_rw [liminf_eq_iSup_iInf_of_nat] at hle ⊢
  refine (eLpNorm_mono_eNorm_ae (g := fun x ↦ ⨆ n, ⨅ k ≥ n, h k x)
    hH.aestronglyMeasurable (by
      simpa only [eNorm_eq_self] using hle)).trans ?_
  rw [eLpNorm_iSup_eq_iSup_eLpNorm
    (fun n ↦ .iInf fun k ↦ .iInf fun _ ↦ hh k) (ae_of_all _ fun x a b hab ↦ ?_)]
  · refine iSup_le fun n ↦ le_iSup_of_le n (le_iInf fun k ↦ le_iInf fun hnk ↦ ?_)
    exact eLpNorm_mono_eNorm_ae (AEMeasurable.iInf fun k ↦ .iInf fun _ ↦ hh k).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        simpa only [eNorm_eq_self] using iInf_le_of_le k (iInf_le_of_le hnk le_rfl))
  · exact le_iInf fun k ↦ le_iInf fun hbk ↦
      iInf_le_of_le k (iInf_le_of_le (hab.trans hbk) le_rfl)

/-- For finite nonzero exponents `p` and `q`, the comparison `‖f‖_q ≤ K ‖f‖_p` of extended `Lᵖ`
seminorms is the inequality `∫⁻ ‖f‖ₑ ^ q ≤ K ^ q (∫⁻ ‖f‖ₑ ^ p) ^ (q / p)` between lintegrals of
powers. -/
theorem eLpNorm_le_mul_eLpNorm_iff_lintegral_rpow {f : α → ε} (hf : AEStronglyMeasurable f μ)
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (hq0 : q ≠ 0) (hq : q ≠ ∞) (K : ℝ≥0∞) :
    eLpNorm f q μ ≤ K * eLpNorm f p μ ↔
      ∫⁻ a, ‖f a‖ₑ ^ q.toReal ∂μ ≤
        K ^ q.toReal * (∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂μ) ^ (q.toReal / p.toReal) := by
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hf, one_div, one_div,
    ENNReal.rpow_inv_le_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul,
    inv_mul_eq_div]

/-- **Fatou's lemma for the `Lᵖ` seminorm.** If functions `h n` with values in `[0, ∞]` converge
almost everywhere to `H`, then `‖H‖_q ≤ liminf ‖h n‖_q`, for every exponent `q`. -/
theorem eLpNorm_le_liminf_eLpNorm_of_ae_tendsto {q : ℝ≥0∞} {h : ℕ → α → ℝ≥0∞} {H : α → ℝ≥0∞}
    (hh : ∀ n, AEMeasurable (h n) μ) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (H x))) :
    eLpNorm H q μ ≤ liminf (fun n ↦ eLpNorm (h n) q μ) atTop :=
  eLpNorm_le_liminf_of_ae_le_liminf hh (aemeasurable_of_tendsto_metrizable_ae' hh hlim)
    (hlim.mono fun _ hx ↦ hx.liminf_eq.ge)

/-- **Fatou's lemma for maximal functions.** Let `ρ k` be random times such that almost surely every
time `t` is strictly before `ρ k` for `k` large enough. If the squared `L²` seminorms of the
suprema of `f` strictly before `τ ∧ ρ k` are at most `C`, then `E[sup_{t < τ} f_t²] ≤ C`. No
measurability is assumed, since the `L²` seminorm of a function which is not almost everywhere
measurable is `∞`. -/
theorem lintegral_iSup_lt_sq_le_of_forall_eLpNorm_min_le {ι Ω : Type*} [LinearOrder ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : ι → Ω → ℝ≥0∞} {τ : Ω → WithTop ι}
    {ρ : ℕ → Ω → WithTop ι} {C : ℝ≥0∞}
    (hρ : ∀ᵐ ω ∂P, ∀ t : ι, ∀ᶠ k in atTop, (t : WithTop ι) < ρ k ω)
    (h : ∀ k, eLpNorm (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < min (τ ω) (ρ k ω)), f t ω) 2 P ^ 2 ≤
      C) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω ^ 2 ∂P ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  let g (k : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ (t : ι) (_ : (t : WithTop ι) < min (τ ω) (ρ k ω)), f t ω
  have hg (k : ℕ) : AEMeasurable (g k) P :=
    (aestronglyMeasurable_of_eLpNorm_lt_top ((ENNReal.pow_lt_top_iff.1
      ((h k).trans_lt hC.lt_top)).resolve_right two_ne_zero)).aemeasurable
  calc ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω ^ 2 ∂P
      ≤ ∫⁻ ω, liminf (fun k ↦ g k ω ^ 2) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hρ] with ω hω
        refine iSup₂_le fun t ht ↦ le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [hω t] with k hk
        gcongr
        exact le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < min (τ ω) (ρ k ω)) ↦ f t ω) t
          (lt_min ht hk)
    _ ≤ liminf (fun k ↦ ∫⁻ ω, g k ω ^ 2 ∂P) atTop :=
        lintegral_liminf_le' fun k ↦ (hg k).pow_const 2
    _ ≤ C := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
        obtain ⟨k, hk⟩ := hb.exists
        exact hk.trans ((TauCeti.eLpNorm_two_sq_eq_lintegral_sq (hg k)).symm.trans_le (h k))

end MeasureTheory

namespace MeasureTheory.MemLp

/-- A function in `Lᵖ` with `p ≠ 0` is finite almost everywhere. -/
theorem ae_enorm_lt_top {f : α → ε} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp : p ≠ 0) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ < ∞ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
    exact hx.trans_lt (eLpNormEssSup_le_eLpNorm_top.trans_lt hf.eLpNorm_lt_top)
  have hlt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp hp_top hf.eLpNorm_lt_top
  filter_upwards [ae_lt_top' (hf.aestronglyMeasurable.eNorm.pow_const _) hlt.ne] with x hx
  exact (ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hp hp_top)).1 hx

/-- For a real exponent `p > 0`, a function in `L^{ofReal p}` has finite `p`-th power integral
`∫⁻ ‖f‖ₑ ^ p ∂μ`. -/
theorem lintegral_enorm_rpow_ne_top {f : α → ε} {p : ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hp : 0 < p) : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≠ ∞ := by
  have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp.le] at h
  exact h.ne

end MeasureTheory.MemLp
