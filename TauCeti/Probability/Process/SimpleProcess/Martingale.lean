/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Martingale.SquareIntegrable
public import TauCeti.Probability.Process.SimpleProcess.ElementaryPredictableSet
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Normed.Operator.Mul
import TauCeti.Probability.Martingale.Basic

/-!
# Elementary integrals of martingales and submartingales

The elementary integral of a simple process against a martingale is a martingale, and the
elementary integral of a simple process with nonnegative heights against a real submartingale is a
submartingale. Consequently the elementary integral against a martingale has expectation zero at
every time. This last property characterizes martingales among adapted integrable processes: the
expectation of the elementary integral of the indicator of `(s, t] × A` at time `t` is
`∫_A (X t - X s)`, and these integrals vanish for all `s ≤ t` and all events `A` known at time `s`
exactly when `X` is a martingale. In terms of gambling, a game is fair exactly when no bounded
predictable strategy trading at finitely many deterministic dates has a nonzero expected gain at a
deterministic time.

## Main statements

* `TauCeti.SimpleProcess.martingale_integral`: the elementary integral of a simple process against
  a Banach-valued martingale, for any continuous bilinear pairing with values in a Banach space, is
  a martingale.
* `TauCeti.SimpleProcess.isSquareIntegrable_integral`: the elementary integral of a simple process
  against a square-integrable martingale is a square-integrable martingale.
* `TauCeti.SimpleProcess.submartingale_integral`: the elementary integral of a real simple process
  with nonnegative heights against a real submartingale is a submartingale.
* `TauCeti.SimpleProcess.integral_integral_eq_zero_of_martingale`: the elementary integral of a
  simple process against a Banach-valued martingale, for any continuous bilinear pairing, has
  expectation zero.
* `MeasureTheory.StronglyAdapted.martingale_iff_integral_integral_indicator_IocProd_eq_zero`: an
  adapted integrable Banach-valued process is a martingale if and only if the elementary integrals
  of the indicators of the rectangles `(s, t] × A` have expectation zero at time `t`.
* `MeasureTheory.StronglyAdapted.martingale_iff_integral_integral_eq_zero`: an adapted integrable
  Banach-valued process is a martingale if and only if the elementary integrals of all real simple
  processes have expectation zero, with the real case
  `MeasureTheory.StronglyAdapted.martingale_iff_integral_integral_real_eq_zero`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §8 and
  §16.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter II.

## Provenance

`martingale_integral` and `submartingale_integral` have prior formalizations by Rémy Degenne in
brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), files
`BrownianMotion/StochasticIntegral/ElementaryIntegral.lean` and
`BrownianMotion/StochasticIntegral/MartingaleTransform.lean`. The proofs here were written
independently of those files, by comparing integrals over events known at the earlier time.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} [SigmaFiniteFiltration P 𝓕]

namespace TauCeti.SimpleProcess

omit [CompleteSpace F] [SigmaFiniteFiltration P 𝓕] in
/-- The increment over `(s, t]` of the elementary integral of an integrable process, integrated over
an event `A` known at time `s`. Each summand pairs a height cut off to `A` with an increment of `X`
inside `(s, t]`. -/
private theorem setIntegral_integral_sub_setIntegral_integral {B : E →L[ℝ] F →L[ℝ] G}
    (V : SimpleProcess E 𝓕) {X : ι → Ω → F} (hX : ∀ t, Integrable (X t) P) {s t : ι} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, (V ●[B] X) t ω ∂P - ∫ ω in A, (V ●[B] X) s ω ∂P =
      ∑ p ∈ V.value.support, ∫ ω, B (A.indicator (V.value p) ω)
        (X (max s (min p.2 t)) ω - X (max s (min p.1 t)) ω) ∂P := by
  obtain ⟨C, hC⟩ := V.exists_norm_value_le
  have hA' : MeasurableSet A := 𝓕.le s A hA
  rw [← integral_sub (V.integrable_integral_apply fun u _ ↦ hX u).integrableOn
    (V.integrable_integral_apply fun u _ ↦ hX u).integrableOn]
  simp only [V.integral_apply_sub_integral_apply_eq_sum X hst]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← integral_indicator hA']
    congr with ω
    by_cases hω : ω ∈ A <;> simp [hω]
  · exact fun p _ ↦ (B.integrable_of_bilin_of_bdd_left C
      ((V.stronglyMeasurable_value p).mono (𝓕.le _)).aestronglyMeasurable (ae_of_all _ (hC p))
      ((hX _).sub (hX _))).integrableOn

omit [SigmaFiniteFiltration P 𝓕] [CompleteSpace F] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The height on `(a, b]`, cut off to an event known at time `s`, is known at time
`s ⊔ (a ⊓ t)` if `a ≤ t`. -/
private theorem stronglyMeasurable_indicator_value (V : SimpleProcess E 𝓕) {s t : ι} {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) {p : ι × ι} (hp : p.1 ≤ t) :
    StronglyMeasurable[𝓕 (max s (min p.1 t))] (A.indicator (V.value p)) :=
  ((V.stronglyMeasurable_value p).mono
    (𝓕.mono ((le_min le_rfl hp).trans (le_max_right _ _)))).indicator
    (𝓕.mono (le_max_left _ _) A hA)

/-- **The elementary integral of a martingale is a martingale**: for a martingale `X` with values
in a Banach space, a simple process `V` and a continuous bilinear map `B` with values in a Banach
space, `V ●[B] X` is a martingale. -/
theorem martingale_integral [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G} (V : SimpleProcess E 𝓕)
    {X : ι → Ω → F} (hX : Martingale X 𝓕 P) : Martingale (V ●[B] X) 𝓕 P := by
  refine ((V.stronglyAdapted_integral hX.stronglyAdapted).martingale_iff_setIntegral_eq
    fun t ↦ V.integrable_integral_apply fun u _ ↦ hX.integrable u).2 fun s t hst A hA ↦ ?_
  rw [eq_comm, ← sub_eq_zero,
    V.setIntegral_integral_sub_setIntegral_integral hX.integrable hst hA]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp12 := V.le_of_mem_support_value p hp
  rcases le_total p.1 t with h | h
  · exact hX.integral_bilin_sub_eq_zero B (max_le_max_left s (min_le_min_right t hp12))
      (V.stronglyMeasurable_indicator_value hA h).aestronglyMeasurable
  · simp [min_eq_right h, min_eq_right (h.trans hp12)]

/-- **The elementary integral of a square-integrable martingale is square integrable**, for values
in Banach spaces. -/
theorem isSquareIntegrable_integral [CompleteSpace G] [TopologicalSpace ι] [OrderClosedTopology ι]
    {B : E →L[ℝ] F →L[ℝ] G} {M : ι → Ω → F} (V : SimpleProcess E 𝓕)
    (hM : IsSquareIntegrable M 𝓕 P) : IsSquareIntegrable (V ●[B] M) 𝓕 P := by
  obtain ⟨C, hC⟩ := V.exists_norm_value_le
  set K := ⨆ t, eLpNorm (M t) 2 P
  have hK (t : ι) : eLpNorm (M t) 2 P ≤ K := le_iSup (fun t ↦ eLpNorm (M t) 2 P) t
  have hKtop : K ≠ ∞ := hM.iSup_eLpNorm_lt_top.ne
  refine (V.martingale_integral hM.martingale).isSquareIntegrable_of_eLpNorm_le
    (C := ∑ _p ∈ V.value.support, ENNReal.ofReal (‖B‖ * C) * (K + K))
    (fun ω ↦ V.isCadlag_integral (hM.isCadlag ω)) (ENNReal.sum_ne_top.2 fun _ _ ↦ by finiteness)
    fun t ↦ ?_
  have hterm (p : ι × ι) : AEStronglyMeasurable
      (fun ω ↦ B (V.value p ω) (M (min p.2 t) ω - M (min p.1 t) ω)) P :=
    B.aestronglyMeasurable_comp₂ ((V.stronglyMeasurable_value p).mono (𝓕.le _)).aestronglyMeasurable
      ((hM.memLp_two _).sub (hM.memLp_two _)).aestronglyMeasurable
  have hsum : (V ●[B] M) t = ∑ p ∈ V.value.support,
      fun ω ↦ B (V.value p ω) (M (min p.2 t) ω - M (min p.1 t) ω) := by
    ext ω
    simp [integral_apply]
  rw [hsum]
  refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  have hbound (ω : Ω) : ‖B (V.value p ω) (M (min p.2 t) ω - M (min p.1 t) ω)‖ ≤
      ‖B‖ * C * ‖(M (min p.2 t) - M (min p.1 t)) ω‖ :=
    (B.le_opNorm₂ _ _).trans (by rw [Pi.sub_apply]; gcongr; exact hC p ω)
  grw [eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hterm p) (.of_forall hbound) 2,
    eLpNorm_sub_le one_le_two, hK, hK]

/-- **The elementary integral of a nonnegative simple process against a submartingale is a
submartingale**: if the heights of the real simple process `V` are almost surely nonnegative and
`Y` is a real submartingale, then `V ● Y` is a submartingale. -/
theorem submartingale_integral (V : SimpleProcess ℝ 𝓕) (hV : ∀ p, 0 ≤ᵐ[P] V.value p)
    {Y : ι → Ω → ℝ} (hY : Submartingale Y 𝓕 P) : Submartingale (V ● Y) 𝓕 P := by
  refine submartingale_of_setIntegral_le (V.stronglyAdapted_integral hY.stronglyAdapted)
    (fun t ↦ V.integrable_integral_apply fun u _ ↦ hY.integrable u) fun s t hst A hA ↦ ?_
  rw [← sub_nonneg, V.setIntegral_integral_sub_setIntegral_integral hY.integrable hst hA]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  have hp12 := V.le_of_mem_support_value p hp
  rcases le_total p.1 t with h | h
  · obtain ⟨C, hC⟩ := V.exists_norm_value_le
    have hv := V.stronglyMeasurable_indicator_value hA h
    have hint (u : ι) : Integrable (A.indicator (V.value p) * Y u) P :=
      (hY.integrable u).bdd_mul (hv.mono (𝓕.le _)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ (norm_indicator_le_norm_self _ ω).trans (hC p ω))
    simp only [ContinuousLinearMap.mul_apply', mul_sub]
    refine (sub_nonneg.2 ?_).trans_eq (integral_sub (hint _) (hint _)).symm
    exact hY.integral_mul_le (max_le_max_left s (min_le_min_right t hp12)) hv
      ((hV p).mono fun ω hω ↦ Set.indicator_apply_nonneg fun _ ↦ hω) (hint _) (hint _)
  · simp [min_eq_right h, min_eq_right (h.trans hp12)]

/-- The elementary integral of a simple process against a martingale has expectation zero. -/
theorem integral_integral_eq_zero_of_martingale {B : E →L[ℝ] F →L[ℝ] G}
    (V : SimpleProcess E 𝓕) {X : ι → Ω → F} (hX : Martingale X 𝓕 P) (t : ι) :
    ∫ ω, (V ●[B] X) t ω ∂P = 0 := by
  by_cases hG : CompleteSpace G
  · simpa using ((V.martingale_integral hX).setIntegral_eq (bot_le : ⊥ ≤ t) MeasurableSet.univ).symm
  · exact integral_of_not_completeSpace hG

end TauCeti.SimpleProcess

namespace MeasureTheory.StronglyAdapted

variable {X : ι → Ω → F}

/-- An adapted integrable process with values in a Banach space is a martingale if and only if, for
all times `s ≤ t` and every event `A` known at time `s`, the elementary integral of the indicator
of `(s, t] × A` has expectation zero at time `t`. -/
theorem martingale_iff_integral_integral_indicator_IocProd_eq_zero (hX : StronglyAdapted 𝓕 X)
    (hint : ∀ t, Integrable (X t) P) :
    Martingale X 𝓕 P ↔ ∀ s t, s ≤ t → ∀ A, ∀ hA : MeasurableSet[𝓕 s] A,
      ∫ ω, ((ElementaryPredictableSet.IocProd s t hA).indicator (1 : ℝ)
        ●[ContinuousLinearMap.lsmul ℝ ℝ] X) t ω ∂P = 0 := by
  rw [hX.martingale_iff_setIntegral_eq hint]
  refine forall₅_congr fun s t hst A hA ↦ ?_
  rw [ElementaryPredictableSet.integral_integral_indicator _ _ fun u _ ↦ hint u,
    ElementaryPredictableSet.I_IocProd, ite_eq_left hst, Finset.sum_singleton]
  simp only [ElementaryPredictableSet.set_IocProd, hst, true_and, ite_true, min_self, min_eq_left,
    ContinuousLinearMap.lsmul_apply, one_smul]
  rw [integral_sub (hint t).integrableOn (hint s).integrableOn, sub_eq_zero, eq_comm]

/-- **Characterization of martingales by elementary integrals**: an adapted integrable process with
values in a Banach space is a martingale if and only if the elementary integrals of all real simple
processes against it have expectation zero at every time. -/
theorem martingale_iff_integral_integral_eq_zero (hX : StronglyAdapted 𝓕 X)
    (hint : ∀ t, Integrable (X t) P) :
    Martingale X 𝓕 P ↔ ∀ (V : SimpleProcess ℝ 𝓕) (t : ι),
      ∫ ω, (V ●[ContinuousLinearMap.lsmul ℝ ℝ] X) t ω ∂P = 0 :=
  ⟨fun h V ↦ V.integral_integral_eq_zero_of_martingale h, fun h ↦
    (hX.martingale_iff_integral_integral_indicator_IocProd_eq_zero hint).2 fun _ t _ _ _ ↦ h _ t⟩

/-- **Characterization of real martingales by elementary integrals**: an adapted integrable real
process is a martingale if and only if the elementary integrals of all real simple processes
against it have expectation zero at every time. -/
theorem martingale_iff_integral_integral_real_eq_zero {Y : ι → Ω → ℝ} (hY : StronglyAdapted 𝓕 Y)
    (hint : ∀ t, Integrable (Y t) P) :
    Martingale Y 𝓕 P ↔ ∀ (V : SimpleProcess ℝ 𝓕) (t : ι), ∫ ω, (V ● Y) t ω ∂P = 0 := by
  simpa only [ContinuousLinearMap.lsmul_eq_mul] using
    hY.martingale_iff_integral_integral_eq_zero hint

end MeasureTheory.StronglyAdapted
