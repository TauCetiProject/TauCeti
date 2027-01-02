/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integral
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.Density
import TauCeti.Probability.Process.SimpleProcess.L2Bound

/-!
# Second moment of the stochastic integral against a martingale

Let `M` be a martingale with values in a Banach space `F` and almost surely right-continuous paths,
and let `N = ∫ B(V, dM)` be the stochastic integral `B.stochIntegral V M 𝓕 P`, for a continuous
bilinear map `B` with values in a Hilbert space. Let `ν` be a measure on `ι × Ω` which dominates the
masses `E[1_A ‖M v - M u‖²]` on the predictable rectangles `(u, v] × A`. This file bounds the second
moments of the increments and of the values of `N` by integrals of `‖V‖²` for `ν`, with equality if
`ν` gives exactly these masses and `B` is isometric. The hypotheses on `M` and on `ν` concern only
the time interval in the estimate, and `M` need not be bounded in `L²`.

The estimates are the limits of those for simple processes in
`TauCeti.Probability.Process.SimpleProcess.L2Bound`.

## Main statements

* `MeasureTheory.Martingale.setLIntegral_eNorm_stochIntegral_sub_sq_le`,
  `setLIntegral_eNorm_stochIntegral_sub_sq_eq`: the bound, and the isometry, for the increments of
  `∫ B(V, dM)` over `(s, t]`, on an event `C` known at time `s`. The bound holds for every `V`, and
  the isometry for `M`-integrable `V` which is square integrable for `ν` on `(s, t] × C`.
* `MeasureTheory.Martingale.lintegral_eNorm_stochIntegral_sq_le`,
  `lintegral_eNorm_stochIntegral_sq_eq`: the same for the value at a time `t`.

When `F` is a Hilbert space and `M` is square integrable, the usual choice for `ν` is the Doléans
measure of a nondecreasing right-continuous process `A` such that `‖M‖² - A` is a martingale, such
as the predictable quadratic variation of `M`; see
`MeasureTheory.Martingale.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.4.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace MeasureTheory.Martingale

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {M : ι → Ω → F} {B : E →L[ℝ] F →L[ℝ] G} {ν : Measure (ι × Ω)} {V : ι → Ω → E} {s t : ι}
  {C : Set Ω}

omit [SecondCountableTopology ι] in
/-- The bound for the increments of the elementary integral, as a bound between `L²` seminorms. -/
private theorem eLpNorm_integral_sub_le (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, s ≤ u → u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hst : s ≤ t) (ht : MemLp (M t - M s) 2 P) (hC : MeasurableSet[𝓕 s] C)
    (U : SimpleProcess E 𝓕) :
    eLpNorm (fun ω ↦ (U ●[B] M) t ω - (U ●[B] M) s ω) 2 (P.restrict C) ≤
      ‖B‖ₑ * eLpNorm (uncurry ⇑U) 2 (ν.restrict (Ioc s t ×ˢ C)) := by
  have hN : AEStronglyMeasurable (fun ω ↦ (U ●[B] M) t ω - (U ●[B] M) s ω) (P.restrict C) :=
    ((U.integrable_integral_apply fun u _ ↦ hM.integrable u).sub
      (U.integrable_integral_apply fun u _ ↦ hM.integrable u)).aestronglyMeasurable.restrict
  have hU : AEStronglyMeasurable (uncurry ⇑U) (ν.restrict (Ioc s t ×ˢ C)) :=
    (U.isStronglyPredictable.stronglyMeasurable_uncurry.mono
      𝓕.predictable_le_prod).aestronglyMeasurable
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, eLpNorm_two_sq_eq_lintegral hN,
    eLpNorm_two_sq_eq_lintegral hU]
  exact U.setLIntegral_eNorm_integral_sub_sq_le hM hν hst ht hC

/-- Let `V` be `M`-integrable and square integrable for `ν` on `(s, t] × C`, a set of finite
measure. There are simple processes `W n` such that the `L²` seminorms of the increments over
`(s, t]` of their elementary integrals on `C`, and those of `W n` on `(s, t] × C`, tend to the ones
of `∫ B(V, dM)` and of `V`. -/
private theorem exists_seq_simpleProcess_tendsto_eLpNorm (hM : Martingale M 𝓕 P)
    (hM_rc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hν : ∀ u v, s ≤ u → u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hst : s ≤ t) (ht : MemLp (M t - M s) 2 P) (hC : MeasurableSet[𝓕 s] C)
    (hν_top : ν (Ioc s t ×ˢ C) ≠ ∞) (hV : B.IsStochIntegrable V M 𝓕 P)
    (hV_mem : MemLp (uncurry V) 2 (ν.restrict (Ioc s t ×ˢ C))) :
    ∃ W : ℕ → SimpleProcess E 𝓕,
      Tendsto (fun n ↦ eLpNorm (uncurry ⇑(W n)) 2 (ν.restrict (Ioc s t ×ˢ C))) atTop
        (𝓝 (eLpNorm (uncurry V) 2 (ν.restrict (Ioc s t ×ˢ C)))) ∧
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ (W n ●[B] M) t ω - (W n ●[B] M) s ω) 2 (P.restrict C))
        atTop (𝓝 (eLpNorm (fun ω ↦
          B.stochIntegral V M 𝓕 P t ω - B.stochIntegral V M 𝓕 P s ω) 2 (P.restrict C))) := by
  have h_simple := eLpNorm_integral_sub_le (B := B) hM hν hst ht hC
  set μ := ν.restrict (Ioc s t ×ˢ C)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hν_top
  obtain ⟨A, hA, hVA⟩ := ContinuousLinearMap.isStochIntegrable_iff.1 hV
  obtain ⟨W, hW, hW_sum⟩ := hA.exists_isApproxSeq_tsum_eLpNorm_sub_ne_top hVA μ hV_mem
  have h_err := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hW_sum
  refine ⟨W, ?_, ?_⟩
  · simpa only [sub_zero] using tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub
      (X := fun n ↦ uncurry ⇑(W n)) (U := uncurry V) (Y := 0)
      (by simpa only [eLpNorm_sub_comm] using h_err)
  let X (n : ℕ) (ω : Ω) : G := (W n ●[B] M) t ω - (W n ●[B] M) s ω
  let Y (ω : Ω) : G := B.stochIntegral V M 𝓕 P t ω - B.stochIntegral V M 𝓕 P s ω
  have hXY : ∀ᵐ ω ∂P.restrict C, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω)) := by
    refine ae_restrict_of_ae ((hW.ae_tendsto_stochIntegral (fun u ↦
      (hM.stronglyMeasurable u).aestronglyMeasurable.mono (𝓕.le u)) hM_rc).mono fun ω h ↦ ?_)
    exact (h t).sub (h s)
  have hX (n : ℕ) : AEStronglyMeasurable (X n) (P.restrict C) :=
    aestronglyMeasurable_of_eLpNorm_lt_top <|
      (h_simple (W n)).trans_lt (ENNReal.mul_lt_top (by simp) ((W n).memLp 2 μ).eLpNorm_lt_top)
  have hY := aestronglyMeasurable_of_tendsto_ae _ hX hXY
  -- Fatou's lemma, and the bound for the differences `W n - W m`
  have h_le (n : ℕ) : eLpNorm (X n - Y) 2 (P.restrict C) ≤
      ‖B‖ₑ * eLpNorm (uncurry ⇑(W n) - uncurry V) 2 μ := by
    have h_Fatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (fun m ↦ (hX n).sub (hX m)) _
      ((hX n).sub hY) (hXY.mono fun ω h ↦ tendsto_const_nhds.sub h)
    have h_diff (m : ℕ) : eLpNorm (X n - X m) 2 (P.restrict C) ≤
        ‖B‖ₑ * (eLpNorm (uncurry ⇑(W n) - uncurry V) 2 μ +
          eLpNorm (uncurry ⇑(W m) - uncurry V) 2 μ) := by
      have h_sub : X n - X m = fun ω ↦ ((W n - W m) ●[B] M) t ω - ((W n - W m) ●[B] M) s ω := by
        ext ω
        simp only [X, Pi.sub_apply, SimpleProcess.integral_sub_left]
        abel
      rw [h_sub, eLpNorm_sub_comm (uncurry ⇑(W m))]
      refine (h_simple _).trans (mul_le_mul_right ?_ _)
      rw [SimpleProcess.coe_sub, Function.uncurry_sub,
        ← sub_add_sub_cancel (uncurry ⇑(W n)) (uncurry V)]
      exact eLpNorm_add_le one_le_two
    have h_bound := ENNReal.Tendsto.const_mul (a := ‖B‖ₑ)
      (h_err.const_add (eLpNorm (uncurry ⇑(W n) - uncurry V) 2 μ)) (.inr eNorm_ne_top)
    rw [add_zero] at h_bound
    exact h_Fatou.trans ((liminf_le_liminf (.of_forall h_diff)).trans h_bound.liminf_eq.le)
  have h_sub : Tendsto (fun n ↦ eLpNorm (Y - X n) 2 (P.restrict C)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      fun n ↦ (eLpNorm_sub_comm _ _ _ _).trans_le (h_le n)
    simpa using ENNReal.Tendsto.const_mul h_err (.inr (eNorm_ne_top (x := B)))
  simpa only [sub_zero] using tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0) h_sub

/-- **The bound for the increments.** Let `M` be a martingale with almost surely right-continuous
paths and let `ν` dominate the masses `E[1_A ‖M v - M u‖²]` on the predictable rectangles
`(u, v] × A` with `s ≤ u ≤ v ≤ t`. If `M t - M s` is square integrable, `C ∈ 𝓕 s` and
`ν ((s, t] × C) < ∞`, then `N = ∫ B(V, dM)` satisfies
`E[1_C ‖N t - N s‖²] ≤ ‖B‖² ∫_{(s, t] × C} ‖V‖² dν`. No hypothesis on `V` is needed: if `V` is not
`M`-integrable, then `N = 0`. -/
theorem setLIntegral_eNorm_stochIntegral_sub_sq_le (hM : Martingale M 𝓕 P)
    (hM_rc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hν : ∀ u v, s ≤ u → u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hst : s ≤ t) (ht : MemLp (M t - M s) 2 P) (hC : MeasurableSet[𝓕 s] C)
    (hν_top : ν (Ioc s t ×ˢ C) ≠ ∞) :
    ∫⁻ ω in C, ‖B.stochIntegral V M 𝓕 P t ω - B.stochIntegral V M 𝓕 P s ω‖ₑ ^ 2 ∂P ≤
      ‖B‖ₑ ^ 2 * ∫⁻ q in Ioc s t ×ˢ C, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  by_cases hV : B.IsStochIntegrable V M 𝓕 P
  swap
  · simp [ContinuousLinearMap.stochIntegral_of_not_isStochIntegrable hV]
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  by_cases h_top : ∫⁻ q in Ioc s t ×ˢ C, ‖V q.1 q.2‖ₑ ^ 2 ∂ν = ∞
  · simp [h_top, hB]
  have hVm : AEStronglyMeasurable (uncurry V) (ν.restrict (Ioc s t ×ˢ C)) :=
    (hV.isStronglyPredictable.stronglyMeasurable_uncurry.mono
      𝓕.predictable_le_prod).aestronglyMeasurable
  have hV_mem := hVm.memLp_two_iff_lintegral_enorm_sq_lt_top.2 (lt_top_iff_ne_top.2 h_top)
  obtain ⟨W, h_norm, h_incr⟩ := hM.exists_seq_simpleProcess_tendsto_eLpNorm (B := B) hM_rc hν
    hst ht hC hν_top hV hV_mem
  -- the bound passes to the limit from the simple processes
  have h_le := le_of_tendsto_of_tendsto' h_incr
    (ENNReal.Tendsto.const_mul h_norm (.inr (eNorm_ne_top (x := B))))
    fun n ↦ hM.eLpNorm_integral_sub_le hν hst ht hC (W n)
  have hN (u : ι) : AEStronglyMeasurable (B.stochIntegral V M 𝓕 P u) (P.restrict C) :=
    (ContinuousLinearMap.aestronglyMeasurable_stochIntegral
      (fun v ↦ (hM.integrable v).aestronglyMeasurable) u).restrict
  have hN_sub := (hN t).fun_sub (hN s)
  have hUm : AEStronglyMeasurable (fun q : ι × Ω ↦ V q.1 q.2) (ν.restrict (Ioc s t ×ˢ C)) := hVm
  rw [← eLpNorm_two_sq_eq_lintegral hN_sub, ← eLpNorm_two_sq_eq_lintegral hUm, ← mul_pow]
  exact pow_left_mono 2 h_le

/-- **The isometry for the increments.** Let `M` be a martingale with almost surely
right-continuous paths, let `‖B e x‖ = ‖e‖ ‖x‖` and let `ν` give the mass `E[1_A ‖M v - M u‖²]` to
the predictable rectangles `(u, v] × A` with `s ≤ u ≤ v ≤ t`. If `M t - M s` is square integrable,
`C ∈ 𝓕 s` and `V` is `M`-integrable and square integrable for `ν` on `(s, t] × C`, then
`N = ∫ B(V, dM)` satisfies `E[1_C ‖N t - N s‖²] = ∫_{(s, t] × C} ‖V‖² dν`. -/
theorem setLIntegral_eNorm_stochIntegral_sub_sq_eq (hM : Martingale M 𝓕 P)
    (hM_rc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (hν : ∀ u v, s ≤ u → u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ν (Ioc u v ×ˢ A) = ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P)
    (hst : s ≤ t) (ht : MemLp (M t - M s) 2 P) (hC : MeasurableSet[𝓕 s] C)
    (hV : B.IsStochIntegrable V M 𝓕 P)
    (hV_mem : MemLp (uncurry V) 2 (ν.restrict (Ioc s t ×ˢ C))) :
    ∫⁻ ω in C, ‖B.stochIntegral V M 𝓕 P t ω - B.stochIntegral V M 𝓕 P s ω‖ₑ ^ 2 ∂P =
      ∫⁻ q in Ioc s t ×ˢ C, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  have hν_top : ν (Ioc s t ×ˢ C) ≠ ∞ := by
    rw [hν s t le_rfl hst le_rfl C hC]
    exact ((ht.restrict C).aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1
      (ht.restrict C)).ne
  obtain ⟨W, h_norm, h_incr⟩ := hM.exists_seq_simpleProcess_tendsto_eLpNorm (B := B) hM_rc
    (fun u v hu huv hv A hA ↦ (hν u v hu huv hv A hA).ge) hst ht hC hν_top hV hV_mem
  have hVm : AEStronglyMeasurable (fun q : ι × Ω ↦ V q.1 q.2) (ν.restrict (Ioc s t ×ˢ C)) :=
    hV_mem.aestronglyMeasurable
  have hN (u : ι) : AEStronglyMeasurable (B.stochIntegral V M 𝓕 P u) (P.restrict C) :=
    (ContinuousLinearMap.aestronglyMeasurable_stochIntegral
      (fun v ↦ (hM.integrable v).aestronglyMeasurable) u).restrict
  rw [← eLpNorm_two_sq_eq_lintegral ((hN t).fun_sub (hN s)), ← eLpNorm_two_sq_eq_lintegral hVm]
  -- the isometry passes to the limit from the simple processes
  refine congrArg (· ^ 2) (tendsto_nhds_unique h_incr (h_norm.congr fun n ↦ ?_))
  have hW : AEStronglyMeasurable (uncurry ⇑(W n)) (ν.restrict (Ioc s t ×ˢ C)) :=
    ((W n).isStronglyPredictable.stronglyMeasurable_uncurry.mono
      𝓕.predictable_le_prod).aestronglyMeasurable
  have hX : AEStronglyMeasurable (fun ω ↦ (W n ●[B] M) t ω - (W n ●[B] M) s ω) (P.restrict C) :=
    (((W n).integrable_integral_apply fun u _ ↦ hM.integrable u).sub
      ((W n).integrable_integral_apply fun u _ ↦ hM.integrable u)).aestronglyMeasurable.restrict
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  simp only [eLpNorm_two_sq_eq_lintegral hW, eLpNorm_two_sq_eq_lintegral hX]
  exact ((W n).setLIntegral_eNorm_integral_sub_sq_eq hM hB hν hst ht hC).symm

/-- **The bound at a fixed time.** Let `M` be a martingale with almost surely right-continuous
paths and let `ν` dominate the masses `E[1_A ‖M v - M u‖²]` on the predictable rectangles
`(u, v] × A` with `u ≤ v ≤ t`. If `ν ((⊥, t] × Ω) < ∞`, then
`E ‖(∫ B(V, dM))_t‖² ≤ ‖B‖² ∫_{(⊥, t] × Ω} ‖V‖² dν`, without any hypothesis on `V`. -/
theorem lintegral_eNorm_stochIntegral_sq_le (hM : Martingale M 𝓕 P)
    (hM_rc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hν : ∀ u v, u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hν_top : ν (Ioc ⊥ t ×ˢ univ) ≠ ∞) :
    ∫⁻ ω, ‖B.stochIntegral V M 𝓕 P t ω‖ₑ ^ 2 ∂P ≤
      ‖B‖ₑ ^ 2 * ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  -- the domination on `(⊥, t] × Ω` makes `M t - M ⊥` square integrable
  have ht : MemLp (M t - M ⊥) 2 P := by
    have hm : AEStronglyMeasurable (M t - M ⊥) P :=
      (hM.integrable t).aestronglyMeasurable.sub (hM.integrable ⊥).aestronglyMeasurable
    refine hm.memLp_two_iff_lintegral_enorm_sq_lt_top.2 (lt_of_le_of_lt ?_ hν_top.lt_top)
    simpa using hν ⊥ t bot_le le_rfl univ .univ
  simpa using hM.setLIntegral_eNorm_stochIntegral_sub_sq_le (B := B) (V := V) hM_rc
    (fun u v _ ↦ hν u v) (bot_le (a := t)) ht .univ hν_top

/-- **The isometry at a fixed time.** Let `M` be a martingale with almost surely right-continuous
paths, let `‖B e x‖ = ‖e‖ ‖x‖` and let `ν` give the mass `E[1_A ‖M v - M u‖²]` to the predictable
rectangles `(u, v] × A` with `u ≤ v ≤ t`. If `M t - M ⊥` is square integrable and `V` is
`M`-integrable and square integrable for `ν` on `(⊥, t] × Ω`, then
`E ‖(∫ B(V, dM))_t‖² = ∫_{(⊥, t] × Ω} ‖V‖² dν`. -/
theorem lintegral_eNorm_stochIntegral_sq_eq (hM : Martingale M 𝓕 P)
    (hM_rc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (hν : ∀ u v, u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ν (Ioc u v ×ˢ A) = ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P)
    (ht : MemLp (M t - M ⊥) 2 P) (hV : B.IsStochIntegrable V M 𝓕 P)
    (hV_mem : MemLp (uncurry V) 2 (ν.restrict (Ioc ⊥ t ×ˢ univ))) :
    ∫⁻ ω, ‖B.stochIntegral V M 𝓕 P t ω‖ₑ ^ 2 ∂P =
      ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  simpa using hM.setLIntegral_eNorm_stochIntegral_sub_sq_eq hM_rc hB (fun u v _ ↦ hν u v)
    (bot_le (a := t)) ht .univ hV hV_mem

end MeasureTheory.Martingale
