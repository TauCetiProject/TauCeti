/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.Continuous.Part
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.DoobMeyer.Uniqueness
import TauCeti.Probability.Martingale.SecondMoment
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Strong orthogonality of the continuous and purely discontinuous parts

Let `E` be a Hilbert space. A square-integrable martingale `N` with values in `E` is purely
discontinuous if it is orthogonal, in the Hilbert space `ℳ²(E)`, to every square-integrable
martingale `M` without jumps. This is one equation between expectations, `E⟪M_∞, N_∞⟫ = 0`. This
file proves that `M` and `N` are then *strongly* orthogonal: the process `⟪M, N⟫` is a martingale.

For the proof, let `s ≤ t` and let `A` be an event known at time `s`. The process
`r ↦ 1_A (M_{t ∧ r} - M_{s ∧ r})` is again a square-integrable martingale without jumps, and it is
constant from time `t` on. Its orthogonality to `N` is the equation `E[1_A ⟪M_t - M_s, N_t⟫] = 0`,
and `E[1_A ⟪M_s, N_t⟫] = E[1_A ⟪M_s, N_s⟫]` since `N` is a martingale.

Consequently the second-order quantities attached to a sum `X = M + N` are the sums of those of `M`
and `N`. The process `‖X‖² - (‖M‖² + ‖N‖²)` is a martingale, the second moments of the increments
add up on every event known at the beginning of the increment, and the sum of a compensator of
`‖M‖²` and a compensator of `‖N‖²` is a compensator of `‖X‖²`. For the decomposition `X = Xᶜ + Xᵈ`
and predictable compensators, the last statement is the identity `⟨X⟩ = ⟨Xᶜ⟩ + ⟨Xᵈ⟩` between
predictable quadratic variations.

## Main statements

* `TauCeti.IsPurelyDiscontinuous.martingale_inner`: `⟪M, N⟫` is a martingale if `M` is a
  square-integrable martingale without jumps and `N` is purely discontinuous.
* `TauCeti.IsAESquareIntegrable.isPurelyDiscontinuous_iff_martingale_inner`: for a time set with a
  first time `⊥`, `N` is purely discontinuous if and only if `N_⊥ = 0` almost surely and `⟪M, N⟫` is
  a martingale for all such `M`.
* `TauCeti.IsPurelyDiscontinuous.martingale_norm_add_sq_sub`: `‖M + N‖² - (‖M‖² + ‖N‖²)` is a
  martingale.
* `TauCeti.IsPurelyDiscontinuous.martingale_norm_add_sq_sub_add`: the sum of a compensator of
  `‖M‖²` and a compensator of `‖N‖²` is a compensator of `‖M + N‖²`.
* `TauCeti.IsPurelyDiscontinuous.setIntegral_norm_add_sub_add_sq`: the second moments of the
  increments add up.
* `TauCeti.IsSquareIntegrable.martingale_inner_continuousPart_discontinuousPart`: `⟪Xᶜ, Yᵈ⟫` is a
  martingale.
* `TauCeti.IsSquareIntegrable.indist_add_of_martingale_norm_sq_sub`: the predictable compensator of
  `‖X‖²` is the sum of those of `‖Xᶜ‖²` and `‖Xᵈ‖²`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.5.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI, 6.17.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {M N X Y : ι → Ω → E}

/-! ### Strong orthogonality -/

namespace IsPurelyDiscontinuous

/-- Let `N` be purely discontinuous and let `M` be a square-integrable martingale without jumps. The
increment of `M` between `s` and `t` is orthogonal to `N_t` on every event known at time `s`. -/
private theorem setIntegral_inner_sub_eq_zero [SigmaFiniteFiltration P 𝓕]
    (hN : IsPurelyDiscontinuous N 𝓕 P) (hM : IsSquareIntegrable M 𝓕 P)
    (hMj : ∀ᵐ ω ∂P, HasNoJumps (M · ω)) {s t : ι} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) : ∫ ω in A, ⟪M t ω - M s ω, N t ω⟫_ℝ ∂P = 0 := by
  have hN2 := hN.isAESquareIntegrable
  -- Test `N` against the martingale without jumps `r ↦ 1_A (M_{t ∧ r} - M_{s ∧ r})`.
  set Y : ι → Ω → E := fun r ↦ A.indicator (M (min t r) - M (min s r)) with hY_def
  have hY : IsAESquareIntegrable Y 𝓕 P := (hM.martingale.isSquareIntegrable_indicator_min_sub_min
    hM.isCadlag hst (hM.memLp_two t) hA).isAESquareIntegrable
  have hYj : ∀ᵐ ω ∂P, HasNoJumps (Y · ω) := by
    filter_upwards [hMj] with ω hω
    by_cases hωA : ω ∈ A
    · simpa only [hY_def, Set.indicator_of_mem hωA, Pi.sub_def, min_comm] using
        (hω.comp_min_const t).sub (hω.comp_min_const s)
    · simpa only [hY_def, Set.indicator_of_notMem hωA] using hasNoJumps_const 0
  have hYt {r : ι} (hr : t ≤ r) : SquareIntegrable.mk Y hY r =ᵐ[P] A.indicator (M t - M s) := by
    refine ((SquareIntegrable.coeFn_mk Y hY).ae_eq_eval r).trans (Eq.eventuallyEq ?_)
    simp only [hY_def, min_eq_left hr, min_eq_left (hst.trans hr)]
  have h0 : ⟪SquareIntegrable.mk N hN2, SquareIntegrable.mk Y hY⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal ((mk_mem_continuousSquareIntegrable hY).2 hYj)
      (hN2.mk_mem_orthogonal_continuousSquareIntegrable.2 hN)
  rw [SquareIntegrable.inner_eq_integral_inner_of_forall_ae_eq _ _
    fun r hr ↦ (hYt hr).trans (hYt le_rfl).symm] at h0
  rw [← h0, ← integral_indicator (𝓕.le s A hA)]
  refine integral_congr_ae ?_
  filter_upwards [hYt le_rfl, (SquareIntegrable.coeFn_mk N hN2).ae_eq_eval t] with ω h1 h2
  rw [h1, h2, real_inner_comm]
  by_cases hωA : ω ∈ A <;> simp [hωA]

/-- **Martingales without jumps and purely discontinuous martingales are strongly orthogonal.** If
`M` is a square-integrable martingale whose paths almost surely have no jumps and `N` is adapted and
purely discontinuous, then `⟪M, N⟫` is a martingale. -/
theorem martingale_inner [SigmaFiniteFiltration P 𝓕] (hN : IsPurelyDiscontinuous N 𝓕 P)
    (hNa : StronglyAdapted 𝓕 N) (hM : IsSquareIntegrable M 𝓕 P)
    (hMj : ∀ᵐ ω ∂P, HasNoJumps (M · ω)) : Martingale (fun t ω ↦ ⟪M t ω, N t ω⟫_ℝ) 𝓕 P := by
  have hNm := hN.isAESquareIntegrable.martingale hNa
  have hint (s t : ι) : Integrable (fun ω ↦ ⟪M s ω, N t ω⟫_ℝ) P :=
    (hM.memLp_two s).integrable_inner (hN.isAESquareIntegrable.memLp_two t)
  refine (StronglyAdapted.martingale_iff_setIntegral_eq
    (fun t ↦ (hM.martingale.stronglyMeasurable t).inner (hNa t)) fun t ↦ hint t t).2
      fun s t hst A hA ↦ ?_
  -- `N` is a martingale, so its increment is orthogonal to `1_A M_s`.
  have h1 : ∫ ω in A, ⟪M s ω, N t ω - N s ω⟫_ℝ ∂P = 0 := by
    rw [← integral_indicator (𝓕.le s A hA), ← hNm.integral_bilin_sub_eq_zero (innerSL ℝ) hst
      ((hM.martingale.stronglyMeasurable s).indicator hA).aestronglyMeasurable]
    congr 1 with ω
    by_cases hω : ω ∈ A <;> simp [hω, innerSL_real_apply_apply, inner_sub_right]
  have h2 := hN.setIntegral_inner_sub_eq_zero hM hMj hst hA
  simp only [inner_sub_left, inner_sub_right] at h1 h2
  rw [integral_sub (hint _ _).integrableOn (hint _ _).integrableOn, sub_eq_zero] at h1 h2
  rw [h2, h1]

/-- If `M` is a square-integrable martingale without jumps and `N` is adapted and purely
discontinuous, then `‖M + N‖² - (‖M‖² + ‖N‖²)` is a martingale. -/
theorem martingale_norm_add_sq_sub [SigmaFiniteFiltration P 𝓕] (hN : IsPurelyDiscontinuous N 𝓕 P)
    (hNa : StronglyAdapted 𝓕 N) (hM : IsSquareIntegrable M 𝓕 P)
    (hMj : ∀ᵐ ω ∂P, HasNoJumps (M · ω)) :
    Martingale (fun t ω ↦ ‖M t ω + N t ω‖ ^ 2 - (‖M t ω‖ ^ 2 + ‖N t ω‖ ^ 2)) 𝓕 P := by
  convert (hN.martingale_inner hNa hM hMj).smul (2 : ℝ) using 3 with t ω
  simp only [Pi.smul_apply, smul_eq_mul, norm_add_sq_real]
  ring

/-- The increments of a square-integrable martingale `M` without jumps and of an adapted purely
discontinuous process `N` between `s` and `t` are orthogonal on every event known at time `s`. -/
theorem setIntegral_inner_sub_sub_eq_zero [SigmaFiniteFiltration P 𝓕]
    (hN : IsPurelyDiscontinuous N 𝓕 P) (hNa : StronglyAdapted 𝓕 N) (hM : IsSquareIntegrable M 𝓕 P)
    (hMj : ∀ᵐ ω ∂P, HasNoJumps (M · ω)) {s t : ι} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) : ∫ ω in A, ⟪M t ω - M s ω, N t ω - N s ω⟫_ℝ ∂P = 0 := by
  have h := hM.martingale.integral_smul_bilin_sub_sub
    (hN.isAESquareIntegrable.martingale hNa) (innerSL ℝ) hst (hM.memLp_two t)
    (hN.isAESquareIntegrable.memLp_two t) (g := A.indicator fun _ ↦ 1) (C := 1)
    (stronglyMeasurable_const.indicator hA).aestronglyMeasurable
    (.of_forall fun ω ↦ (norm_indicator_le_norm_self _ _).trans (by simp))
  simp only [integral_indicator_one_smul (𝓕.le s A hA), innerSL_real_apply_apply] at h
  have hMN := hN.martingale_inner hNa hM hMj
  rw [h, integral_sub (hMN.integrable t).integrableOn (hMN.integrable s).integrableOn, sub_eq_zero]
  exact (hMN.setIntegral_eq hst hA).symm

/-- **The second moments of the increments add up.** If `M` is a square-integrable martingale
without jumps and `N` is adapted and purely discontinuous, then for `s ≤ t` and an event `A` known
at time `s`, the second moment on `A` of the increment of `M + N` between `s` and `t` is the sum of
those of the increments of `M` and `N`. -/
theorem setIntegral_norm_add_sub_add_sq [SigmaFiniteFiltration P 𝓕]
    (hN : IsPurelyDiscontinuous N 𝓕 P) (hNa : StronglyAdapted 𝓕 N) (hM : IsSquareIntegrable M 𝓕 P)
    (hMj : ∀ᵐ ω ∂P, HasNoJumps (M · ω)) {s t : ι} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, ‖(M t ω + N t ω) - (M s ω + N s ω)‖ ^ 2 ∂P =
      ∫ ω in A, ‖M t ω - M s ω‖ ^ 2 ∂P + ∫ ω in A, ‖N t ω - N s ω‖ ^ 2 ∂P := by
  have hMi : MemLp (fun ω ↦ M t ω - M s ω) 2 P := (hM.memLp_two t).sub (hM.memLp_two s)
  have hNi : MemLp (fun ω ↦ N t ω - N s ω) 2 P :=
    (hN.isAESquareIntegrable.memLp_two t).sub (hN.isAESquareIntegrable.memLp_two s)
  have hMN : Integrable (fun ω ↦ 2 * ⟪M t ω - M s ω, N t ω - N s ω⟫_ℝ) P :=
    (hMi.integrable_inner hNi).const_mul 2
  simp only [add_sub_add_comm, norm_add_sq_real]
  rw [integral_add (hMi.norm.integrable_sq.fun_add hMN).integrableOn
      hNi.norm.integrable_sq.integrableOn,
    integral_add hMi.norm.integrable_sq.integrableOn hMN.integrableOn]
  simp [integral_const_mul, hN.setIntegral_inner_sub_sub_eq_zero hNa hM hMj hst hA]

/-- If `A` compensates `‖M‖²` and `B` compensates `‖N‖²`, where `M` is a square-integrable
martingale without jumps and `N` is adapted and purely discontinuous, then `A + B` compensates
`‖M + N‖²`: the process `‖M + N‖² - (A + B)` is a martingale. -/
theorem martingale_norm_add_sq_sub_add [SigmaFiniteFiltration P 𝓕]
    (hN : IsPurelyDiscontinuous N 𝓕 P) (hNa : StronglyAdapted 𝓕 N) (hM : IsSquareIntegrable M 𝓕 P)
    (hMj : ∀ᵐ ω ∂P, HasNoJumps (M · ω)) {A B : ι → Ω → ℝ}
    (hA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hB : Martingale (fun t ω ↦ ‖N t ω‖ ^ 2 - B t ω) 𝓕 P) :
    Martingale (fun t ω ↦ ‖M t ω + N t ω‖ ^ 2 - (A t ω + B t ω)) 𝓕 P := by
  convert ((hN.martingale_norm_add_sq_sub hNa hM hMj).add hA).add hB using 3 with t ω
  simp only [Pi.add_apply]
  ring

end IsPurelyDiscontinuous

/-- **Characterization of the purely discontinuous martingales by strong orthogonality.** Let the
time set have a first time `⊥` and let the measure be finite. An adapted a.e. square-integrable
process `N` is purely discontinuous if and only if `N_⊥ = 0` almost surely and `⟪M, N⟫` is a
martingale for every square-integrable martingale `M` whose paths almost surely have no jumps. -/
theorem IsAESquareIntegrable.isPurelyDiscontinuous_iff_martingale_inner [OrderBot ι]
    [IsFiniteMeasure P] (hN : IsAESquareIntegrable N 𝓕 P) (hNa : StronglyAdapted 𝓕 N) :
    IsPurelyDiscontinuous N 𝓕 P ↔ N ⊥ =ᵐ[P] 0 ∧ ∀ M : ι → Ω → E, IsSquareIntegrable M 𝓕 P →
      (∀ᵐ ω ∂P, HasNoJumps (M · ω)) → Martingale (fun t ω ↦ ⟪M t ω, N t ω⟫_ℝ) 𝓕 P := by
  refine ⟨fun h ↦ ⟨h.ae_bot_eq_zero, fun M hM hMj ↦ h.martingale_inner hNa hM hMj⟩,
    fun ⟨h0, h⟩ ↦ hN.mk_mem_orthogonal_continuousSquareIntegrable.1 <|
      (Submodule.mem_orthogonal _ _).2 fun M hM ↦ ?_⟩
  -- `E⟪M_t, N_t⟫ = E⟪M_⊥, N_⊥⟫ = 0` for every `t`, and `⟪M, N⟫` is the limit of these expectations.
  have hmart := h M M.isSquareIntegrable (mem_continuousSquareIntegrable.1 hM)
  refine tendsto_nhds_unique (M.tendsto_integral_inner _) (tendsto_const_nhds.congr fun t ↦ ?_)
  have hbot := hmart.setIntegral_eq (bot_le : ⊥ ≤ t) .univ
  rw [setIntegral_univ, setIntegral_univ,
    integral_eq_zero_of_ae (h0.mono fun ω hω ↦ by simp [hω])] at hbot
  rw [hbot]
  refine integral_congr_ae ?_
  filter_upwards [(SquareIntegrable.coeFn_mk N hN).ae_eq_eval t] with ω hω
  rw [hω]

/-! ### The two parts of a square-integrable martingale -/

namespace IsSquareIntegrable

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- The continuous part of a square-integrable martingale and the purely discontinuous part of
another one are strongly orthogonal: `⟪Xᶜ, Yᵈ⟫` is a martingale. -/
theorem martingale_inner_continuousPart_discontinuousPart (X : ι → Ω → E)
    (hY : IsSquareIntegrable Y 𝓕 P) :
    Martingale (fun t ω ↦ ⟪continuousPart X 𝓕 P t ω, TauCeti.discontinuousPart Y 𝓕 P t ω⟫_ℝ) 𝓕 P :=
  hY.isAESquareIntegrable.isPurelyDiscontinuous_discontinuousPart.martingale_inner
    hY.discontinuousPart.martingale.stronglyAdapted (isSquareIntegrable_continuousPart X 𝓕 P)
    (ae_hasNoJumps_continuousPart X 𝓕 P)

/-- For a square-integrable martingale `X`, the process `‖X‖² - (‖Xᶜ‖² + ‖Xᵈ‖²)` is a
martingale. -/
theorem martingale_norm_sq_sub_continuousPart_add_discontinuousPart
    (hX : IsSquareIntegrable X 𝓕 P) :
    Martingale (fun t ω ↦ ‖X t ω‖ ^ 2 -
      (‖continuousPart X 𝓕 P t ω‖ ^ 2 + ‖TauCeti.discontinuousPart X 𝓕 P t ω‖ ^ 2)) 𝓕 P := by
  simpa [discontinuousPart_def] using
    hX.isAESquareIntegrable.isPurelyDiscontinuous_discontinuousPart.martingale_norm_add_sq_sub
      hX.discontinuousPart.martingale.stronglyAdapted (isSquareIntegrable_continuousPart X 𝓕 P)
      (ae_hasNoJumps_continuousPart X 𝓕 P)

/-- On an event `A` known at time `s ≤ t`, the second moment of the increment between `s` and `t` of
a square-integrable martingale `X` is the sum of those of the increments of its continuous part and
of its purely discontinuous part. -/
theorem setIntegral_norm_sub_sq_eq_continuousPart_add_discontinuousPart
    (hX : IsSquareIntegrable X 𝓕 P) {s t : ι} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, ‖X t ω - X s ω‖ ^ 2 ∂P =
      ∫ ω in A, ‖continuousPart X 𝓕 P t ω - continuousPart X 𝓕 P s ω‖ ^ 2 ∂P +
      ∫ ω in A, ‖TauCeti.discontinuousPart X 𝓕 P t ω -
        TauCeti.discontinuousPart X 𝓕 P s ω‖ ^ 2 ∂P := by
  simpa [discontinuousPart_def] using
    hX.isAESquareIntegrable.isPurelyDiscontinuous_discontinuousPart.setIntegral_norm_add_sub_add_sq
      hX.discontinuousPart.martingale.stronglyAdapted (isSquareIntegrable_continuousPart X 𝓕 P)
      (ae_hasNoJumps_continuousPart X 𝓕 P) hst hA

/-- For a square-integrable martingale `X`, the sum of a process `A` compensating `‖Xᶜ‖²` and of a
process `B` compensating `‖Xᵈ‖²` compensates `‖X‖²`. -/
theorem martingale_norm_sq_sub_add (hX : IsSquareIntegrable X 𝓕 P) {A B : ι → Ω → ℝ}
    (hA : Martingale (fun t ω ↦ ‖continuousPart X 𝓕 P t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hB : Martingale (fun t ω ↦ ‖TauCeti.discontinuousPart X 𝓕 P t ω‖ ^ 2 - B t ω) 𝓕 P) :
    Martingale (fun t ω ↦ ‖X t ω‖ ^ 2 - (A t ω + B t ω)) 𝓕 P := by
  simpa [discontinuousPart_def] using
    hX.isAESquareIntegrable.isPurelyDiscontinuous_discontinuousPart.martingale_norm_add_sq_sub_add
      hX.discontinuousPart.martingale.stronglyAdapted (isSquareIntegrable_continuousPart X 𝓕 P)
      (ae_hasNoJumps_continuousPart X 𝓕 P) hA hB

/-- **The predictable compensator of `‖X‖²` is the sum of those of `‖Xᶜ‖²` and `‖Xᵈ‖²`.** Let `X` be
a square-integrable martingale, and let `A`, `B` and `C` be predictable processes with nondecreasing
right-continuous paths such that `‖Xᶜ‖² - A`, `‖Xᵈ‖² - B` and `‖X‖² - C` are martingales. If `C` and
`A + B` have the same initial value almost surely, then they are indistinguishable. In terms of
predictable quadratic variations, this is `⟨X⟩ = ⟨Xᶜ⟩ + ⟨Xᵈ⟩`. -/
theorem indist_add_of_martingale_norm_sq_sub [OrderBot ι] [CompactIccSpace ι]
    (hX : IsSquareIntegrable X 𝓕 P) {A B C : ι → Ω → ℝ}
    (hA : Martingale (fun t ω ↦ ‖continuousPart X 𝓕 P t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hB : Martingale (fun t ω ↦ ‖TauCeti.discontinuousPart X 𝓕 P t ω‖ ^ 2 - B t ω) 𝓕 P)
    (hC : Martingale (fun t ω ↦ ‖X t ω‖ ^ 2 - C t ω) 𝓕 P)
    (hA_pred : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB_pred : IsStronglyPredictable 𝓕 B) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hC_pred : IsStronglyPredictable 𝓕 C) (hC_mono : ∀ ω, Monotone (C · ω))
    (hC_rc : ∀ ω, IsRightContinuous (C · ω)) (h_bot : C ⊥ =ᵐ[P] A ⊥ + B ⊥) :
    C ≡ᵐ[P] A + B :=
  (doob_meyer_unique_of_integrable (S := fun t ω ↦ ‖X t ω‖ ^ 2)
    (fun t ↦ (hX.memLp_two t).norm.integrable_sq) (by ext; simp) (by ext; simp) hC
    (hX.martingale_norm_sq_sub_add hA hB) hC_pred hC_mono hC_rc (hA_pred.add hB_pred)
    (fun ω ↦ (hA_mono ω).add (hB_mono ω)) (fun ω t ↦ (hA_rc ω t).add (hB_rc ω t)) h_bot).1

end IsSquareIntegrable

end TauCeti
