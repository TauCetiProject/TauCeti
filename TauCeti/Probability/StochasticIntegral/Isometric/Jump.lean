/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.LeftRightLim
public import TauCeti.Probability.StochasticIntegral.Isometric
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Martingale.JumpSum.Weighted
import TauCeti.Probability.Process.JumpSum
import TauCeti.Probability.Process.SimpleProcess.Approximation
import TauCeti.Topology.Order.Cadlag

/-!
# The jumps of the isometric stochastic integral

Let `M` be a square-integrable martingale with values in a Hilbert space, let `B` be a continuous
bilinear map with values in a Hilbert space and let `ν` be a finite measure dominating the masses
`E[1_A ‖M v - M u‖²]` on the predictable rectangles `(u, v] × A`. For a predictable process `V` with
`∫ ‖V‖² dν < ∞`, the jumps of the stochastic integral `N = ∫ B(V, dM)` are those of `M` transformed
by `V`: almost surely, at every time `s`, `ΔN s = B (V s) (ΔM s)`. The process `V` may be unbounded.

For simple processes this is a computation. The integrals of simple processes `W n` which converge
to `V` fast enough in `L²(ν)` converge to `N` almost surely, uniformly in time. By the weighted
Bessel inequality, almost surely `∑ n, ‖W n s - V s‖² ‖ΔM s‖² < ∞` at every time `s`, although
`W n s` need not converge to `V s` at every `s`. So the jumps `B (W n s) (ΔM s)` converge to
`B (V s) (ΔM s)`.

## Main statements

* `TauCeti.ae_forall_tendsto_coe_Iio_atTop_stochasticIntegralL2`: the left values of the stochastic
  integral. The left value of a path at `s` is its limit along `atTop` on `Iio s`: the limit from
  the left when `s` is not isolated on the left, and the value at the predecessor of `s` when there
  is one. On `ℕ` the statement is `N (n + 1) - N n = B (V (n + 1)) (M (n + 1) - M n)`.
* `TauCeti.ae_forall_stochasticIntegralL2_sub_leftLim_eq`: the jump formula for Mathlib's
  `Function.leftLim`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§20–22.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace TauCeti

/-- The left value of the elementary integral at `s`, when the path of `X` has left value `l` at
`s`. This is `SimpleProcess.tendsto_nhdsLT_integral` when `s` is not isolated on the left. -/
private theorem SimpleProcess.tendsto_coe_Iio_atTop_integral {ι Ω E F G : Type*} [LinearOrder ι]
    [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G}
    (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {s : ι} {ω : Ω} {l : F}
    (hX : Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 l)) :
    Tendsto (fun x : Iio s ↦ (V ●[B] X) x ω) atTop
      (𝓝 ((V ●[B] X) s ω - B (V s ω) (X s ω - l))) := by
  by_cases hs : Order.IsSuccPrelimit s
  · exact (tendsto_comp_coe_Iio_atTop hs).2
      (V.tendsto_nhdsLT_integral ((tendsto_comp_coe_Iio_atTop hs).1 hX))
  obtain ⟨u, hu⟩ := Order.not_isSuccPrelimit_iff.1 hs
  -- the times before `s` are eventually equal to its predecessor `u`
  have hev : ∀ᶠ x : Iio s in atTop, u = x := by
    filter_upwards [eventually_ge_atTop (⟨u, hu.lt⟩ : Iio s)] with x hx
    exact le_antisymm (Subtype.coe_le_coe.2 hx) (hu.le_of_lt x.property)
  have : Nonempty (Iio s) := ⟨⟨u, hu.lt⟩⟩
  obtain rfl : l = X u ω :=
    tendsto_nhds_unique hX (tendsto_const_nhds.congr' (hev.mono fun x hx ↦ congrArg (X · ω) hx))
  rw [← V.integral_apply_sub_integral_apply_of_covBy X hu, sub_sub_cancel]
  exact tendsto_const_nhds.congr' (hev.mono fun x hx ↦ congrArg ((V ●[B] X) · ω) hx)

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsComplete P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {M : ι → Ω → F} {B : E →L[ℝ] F →L[ℝ] G} {ν : Measure (ι × Ω)} [IsFiniteMeasure ν]
  {V : ι → Ω → E}

/-- If the terms `a n` of `[0, ∞]` have a finite sum, so do their squares. -/
private theorem tsum_sq_ne_top {a : ℕ → ℝ≥0∞} (h : ∑' n, a n ≠ ∞) : ∑' n, a n ^ 2 ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top h h) ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n ↦ ?_
  rw [sq]
  exact mul_le_mul_left (le_tsum a n) _

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
/-- If simple processes `W n` converge to `V` in `L²(ν)` with summable errors, then almost surely
`‖W n s - V s‖ ‖ΔM s‖` tends to `0` at every time `s` after the initial time. -/
private theorem ae_forall_tendsto_eNorm_sub_mul_zero (hM : IsSquareIntegrable M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) {M' : ι → Ω → F}
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hV : IsStronglyPredictable 𝓕 V) {W : ℕ → SimpleProcess E 𝓕}
    (hW : ∑' n, eLpNorm (uncurry ⇑(W n) - uncurry V) 2 ν ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ s ∈ Ioi (⊥ : ι),
      Tendsto (fun n ↦ ‖W n s ω - V s ω‖ₑ * ‖M s ω - M' s ω‖ₑ) atTop (𝓝 0) := by
  have hsub (n : ℕ) : StronglyMeasurable[𝓕.predictable] (uncurry ⇑(W n) - uncurry V) :=
    (W n).isStronglyPredictable.stronglyMeasurable_uncurry.sub hV.stronglyMeasurable_uncurry
  have hf : Measurable[𝓕.predictable] fun q ↦ ∑' n, ‖(uncurry ⇑(W n) - uncurry V) q‖ₑ ^ 2 := by
    let := 𝓕.predictable -- measurability on `ι × Ω` is for the predictable σ-algebra
    exact Measurable.tsum fun n ↦ (hsub n).eNorm.pow_const 2
  have hf_fin : ∫⁻ q, ∑' n, ‖(uncurry ⇑(W n) - uncurry V) q‖ₑ ^ 2 ∂ν ≠ ∞ := by
    have hm (n : ℕ) := (hsub n).mono 𝓕.predictable_le_prod
    rw [lintegral_tsum fun n ↦ ((hm n).eNorm.pow_const 2).aemeasurable]
    simp_rw [← eLpNorm_two_sq_eq_lintegral (hm _).aestronglyMeasurable]
    exact tsum_sq_ne_top hW
  obtain ⟨g, hgm, hle, hg⟩ := hM.martingale.exists_aemeasurable_tsum_mul_eNorm_sub_sq_le ℝ hν
    (fun t ↦ measure_ne_top ν _)
    (.of_forall fun ω ↦ (hM.isCadlag ω).isRightContinuous.isRightContinuousOn) hM' hf
  filter_upwards [hle, ae_lt_top' hgm (hg.trans_lt hf_fin.lt_top).ne] with ω h h' s hs
  have hs' : ∑' n, (‖W n s ω - V s ω‖ₑ * ‖M s ω - M' s ω‖ₑ) ^ 2 ≠ ∞ := by
    simp_rw [mul_pow, ENNReal.tsum_mul_right]
    exact (((le_tsum (fun s : Ioi (⊥ : ι) ↦ (∑' n, ‖(uncurry ⇑(W n) - uncurry V) (s, ω)‖ₑ ^ 2) *
      ‖M s ω - M' s ω‖ₑ ^ 2) ⟨s, hs⟩).trans h).trans_lt h').ne
  have := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs')
  simpa only [Function.comp_def, ENNReal.pow_rpow_inv_natCast two_ne_zero,
    ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < ((2 : ℕ) : ℝ)⁻¹)] using this

/-- If simple processes `W n` converge to `V` in `L²(ν)` with summable errors, their integrals
converge to the integral of `V` almost surely, uniformly in time. -/
private theorem ae_tendstoUniformly_stochasticIntegralL2 (hM : IsSquareIntegrable M 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 ν) {W : ℕ → SimpleProcess E 𝓕}
    (hW : ∑' n, eLpNorm (uncurry ⇑(W n) - uncurry V) 2 ν ≠ ∞) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun n t ↦ stochasticIntegralL2 B hM ν (SimpleProcess.toL2Predictable E 𝓕 ν (W n)) t ω)
      (stochasticIntegralL2 B hM ν (hV.toL2Predictable hV_mem) · ω) atTop := by
  refine SquareIntegrable.ae_tendstoUniformly_of_tsum_ne_top (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (eNorm_ne_top (x := stochasticIntegralL2 (E := E) B hM ν)) hW) ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n ↦ ?_
  rw [← map_sub, SimpleProcess.toL2Predictable_apply, ← IsStronglyPredictable.toL2Predictable_sub]
  refine (ContinuousLinearMap.le_opENorm _ _).trans_eq ?_
  rw [IsStronglyPredictable.eNorm_toL2Predictable]
  rfl

/-- **The jumps of the isometric stochastic integral.** Let `V` be a predictable process with
`∫ ‖V‖² dν < ∞`, not necessarily bounded, and let `N = ∫ B(V, dM)`. Almost surely, at every time `s`
where the path of `M` has the left value `l`, the path of `N` has the left value
`N s - B (V s) (M s - l)`: the jump of `N` at `s` is `B (V s) (ΔM s)`. The left value of a path at
`s` is its limit along `atTop` on `Iio s`, which is the value at the predecessor of `s` when there
is one. -/
theorem ae_forall_tendsto_coe_Iio_atTop_stochasticIntegralL2 (hM : IsSquareIntegrable M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 ν) :
    ∀ᵐ ω ∂P, ∀ s l, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 l) →
      Tendsto (fun x : Iio s ↦ stochasticIntegralL2 B hM ν (hV.toL2Predictable hV_mem) x ω) atTop
        (𝓝 (stochasticIntegralL2 B hM ν (hV.toL2Predictable hV_mem) s ω -
          B (V s ω) (M s ω - l))) := by
  obtain ⟨W, hW⟩ := SimpleProcess.exists_seq_forall_tsum_eLpNorm_sub_ne_top (κ := Unit)
    (ν := fun _ ↦ ν) one_le_two ENNReal.ofNat_ne_top hV fun _ ↦ hV_mem
  replace hW := hW ()
  obtain ⟨M', hM'⟩ := exists_ae_forall_tendsto_coe_Iio_atTop_of_ae_isCadlag (P := P)
    (.of_forall hM.isCadlag)
  filter_upwards [ae_tendstoUniformly_stochasticIntegralL2 (B := B) hM hV hV_mem hW, hM',
    ae_forall_tendsto_eNorm_sub_mul_zero hM hν (hM'.mono fun ω h s _ ↦ h.1 s) hV hW,
    ae_all_iff.2 fun n ↦ SimpleProcess.coeFn_integralL2ₗ (B := B) hM (W n)]
    with ω hunif hω hzero hint s l hl
  rcases eq_or_ne s ⊥ with rfl | hs
  · have : IsEmpty (Iio (⊥ : ι)) := by simp
    simp [filter_eq_bot_of_isEmpty atTop]
  have hs' : ⊥ < s := bot_lt_iff_ne_bot.2 hs
  have : Nonempty (Iio s) := ⟨⟨⊥, hs'⟩⟩
  obtain rfl := tendsto_nhds_unique hl (hω.1 s)
  -- each path of an integral of a simple process has the expected left value at `s`
  have hint' (n : ℕ) (t : ι) : stochasticIntegralL2 B hM ν (SimpleProcess.toL2Predictable E 𝓕 ν
      (W n)) t ω = (W n ●[B] M) t ω := by
    rw [stochasticIntegralL2_toL2Predictable hM hν]
    exact hint n t
  have hconv : Tendsto (fun n ↦ B (W n s ω) (M s ω - M' s ω)) atTop
      (𝓝 (B (V s ω) (M s ω - M' s ω))) := by
    refine tendsto_iff_eNorm_sub_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (g := fun _ ↦ 0) (h := fun n ↦ ‖B‖ₑ * (‖W n s ω - V s ω‖ₑ *
        ‖M s ω - M' s ω‖ₑ)) ?_ (fun _ ↦ zero_le) fun n ↦ ?_)
    · simpa using ENNReal.Tendsto.const_mul (hzero s hs') (.inr eNorm_ne_top)
    · rw [← sub_apply, ← map_sub]
      refine ((B _).le_opENorm _).trans ?_
      grw [B.le_opENorm]
      rw [mul_assoc]
  refine hunif.tendsto_of_eventually_tendsto (p' := map ((↑) : Iio s → ι) atTop)
    (L := fun n ↦ (W n ●[B] M) s ω - B (W n s ω) (M s ω - M' s ω)) (.of_forall fun n ↦ ?_) ?_
  · simp_rw [hint' n]
    exact tendsto_map'_iff.2 ((W n).tendsto_coe_Iio_atTop_integral hl)
  · refine Tendsto.sub ?_ hconv
    simpa only [hint'] using hunif.tendsto_at s

/-- **The jumps of the isometric stochastic integral**, for left limits. Let `V` be a predictable
process with `∫ ‖V‖² dν < ∞`, not necessarily bounded, and let `N = ∫ B(V, dM)`. Almost surely, at
every time `s`, `N s - N (s-) = B (V s) (M s - M (s-))`. At the times isolated on the left both
sides are `0`; see `TauCeti.ae_forall_tendsto_coe_Iio_atTop_stochasticIntegralL2` for a statement
which has content at these times. -/
theorem ae_forall_stochasticIntegralL2_sub_leftLim_eq (hM : IsSquareIntegrable M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 ν) :
    ∀ᵐ ω ∂P, ∀ s,
      stochasticIntegralL2 B hM ν (hV.toL2Predictable hV_mem) s ω -
          leftLim (stochasticIntegralL2 B hM ν (hV.toL2Predictable hV_mem) · ω) s =
        B (V s ω) (M s ω - leftLim (M · ω) s) := by
  filter_upwards [ae_forall_tendsto_coe_Iio_atTop_stochasticIntegralL2 (B := B) hM hν hV hV_mem]
    with ω h s
  by_cases hs : 𝓝[<] s = ⊥
  · simp [leftLim_eq_of_eq_bot _ hs]
  have hs' : Order.IsSuccPrelimit s := by
    by_contra h'
    exact hs (nhdsLT_eq_bot_iff.2 (.inr (Order.not_isSuccPrelimit_iff.1 h')))
  have : NeBot (𝓝[<] s) := ⟨hs⟩
  rw [leftLim_eq_of_tendsto ((tendsto_comp_coe_Iio_atTop hs').1
    (h s _ ((hM.isCadlag ω).tendsto_coe_Iio_atTop_leftLim s hs'))), sub_sub_cancel]

end TauCeti
