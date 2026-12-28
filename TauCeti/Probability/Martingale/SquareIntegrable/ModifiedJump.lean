/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Centering
public import TauCeti.Probability.Martingale.SquareIntegrable.JumpSeries
public import TauCeti.Probability.Martingale.SquareIntegrable.SingleJump
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Modifying centered jumps from a stopping time on

Let `ξ` be a centered jump at the stopping time `S`, so that `ξ 1_{[[S, ∞[[}` is a square-integrable
martingale, and let `τ` be another stopping time. Stopping this martingale strictly before `τ`, that
is, keeping the jump only on `{S < τ}`, destroys the martingale property: the event `{S < τ}` is
known at time `S`, but not strictly before. Métivier's remedy is to replace the jump on `{τ ≤ S}` by
a random variable known strictly before `S`, chosen so that the modified jump `ξ'` is again
centered. The cost is controlled by what happens strictly before `τ`:

`E‖ξ' 1_{S < ∞}‖² ≤ E[1_{S < τ} (‖ξ‖² + E[‖ξ‖² | 𝓕_{S−}])]`.

Applied to each term of a series of centered jumps at times with disjoint graphs, this gives a
square-integrable martingale which coincides with the series strictly before `τ`, and whose norm
depends only on the jumps strictly before `τ`. This is the main step of the maximal inequality
strictly before a stopping time
(`TauCeti.Probability.Martingale.SquareIntegrable.StrictMaximalInequality`).

When `ξ` is the jump at a predictable time `S` of a square-integrable martingale `M`, the
conditional second moment `E[‖ξ‖² | 𝓕_{S−}]` is the jump at `S` of the predictable quadratic
variation `⟨M⟩`.

## Main statements

* `TauCeti.IsCenteredJump.exists_isCenteredJump_eq_on_lt`: the modification of one jump.
* `TauCeti.IsCenteredJump.setLIntegral_add_condExp_le`: the right side of the inequality above is at
  most `2 E‖ξ 1_{S < ∞}‖²`.
* `TauCeti.SquareIntegrable.eNorm_sq_le_tsum_of_hasSum_toSquareIntegrable`: a bound on the norm of a
  series of centered jumps at times with disjoint graphs, from bounds on its terms.
* `TauCeti.IsCenteredJump.exists_hasSum_toSquareIntegrable_eq_of_lt`: the modification of a series
  of jumps.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 19.5.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/MaximalInequality.lean` by Rémy Degenne, declarations
`IsSquareIntegrable.exists_isCenteredJump_eq_on_lt`, `ae_coe_tsum_toSquareIntegrable_eq_of_lt` and
`IsSquareIntegrable.exists_modified_predictableJumpPart`.
There the first and the last are stated for the jumps of a square-integrable martingale at
predictable times, with the jumps of its predictable quadratic variation in place of the conditional
second moments.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

section OneJump

variable [NormedSpace ℝ E] [CompleteSpace E] [(atTop : Filter ι).IsCountablyGenerated]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {S τ : Ω → WithTop ι} {ξ : Ω → E}

/-- **Modifying a centered jump from a stopping time on** (Métivier 19.5). Let `ξ` be a centered
jump at `S` and let `τ` be a stopping time. There is a centered jump `ξ'` at `S` which coincides
with `ξ` on `{S < τ}` and satisfies
`E‖ξ' 1_{S < ∞}‖² ≤ E[1_{S < τ} (‖ξ‖² + E[‖ξ‖² | 𝓕_{S−}])]`. -/
theorem IsCenteredJump.exists_isCenteredJump_eq_on_lt (h : IsCenteredJump S ξ 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    ∃ ξ' : Ω → E, IsCenteredJump S ξ' 𝓕 P ∧ (∀ ω, S ω < τ ω → ξ' ω = ξ ω) ∧
      eLpNorm ({ω | S ω < ⊤}.indicator ξ') 2 P ^ 2 ≤ ∫⁻ ω in {ω | S ω < τ ω},
        (‖ξ ω‖ₑ ^ 2 +
          ENNReal.ofReal ((P[fun ω ↦ ‖ξ ω‖ ^ 2 | 𝓕.leftMeasurableSpace S]) ω)) ∂P := by
  have hS := h.isStoppingTime
  have hm := hS.leftMeasurableSpace_le_ambient
  set g : Ω → ℝ := P[fun ω ↦ ‖ξ ω‖ ^ 2 | 𝓕.leftMeasurableSpace S]
  set A : Set Ω := {ω | S ω < τ ω}
  set B : Set Ω := {ω | S ω < ⊤}
  have hAB : A ⊆ B := ofPred_subset_ofPred.2 fun _ ↦ lt_top_of_lt
  have hAS : MeasurableSet[hS.measurableSpace] A := by
    simpa only [compl_ofPred, not_le] using (hτ.measurableSet_stopping_time_le hS).compl
  have hA : MeasurableSet A := hS.measurableSpace_le _ hAS
  have hB : MeasurableSet[𝓕.leftMeasurableSpace S] B :=
    𝓕.measurableSet_leftMeasurableSpace_lt_top S
  have hsq : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) P := h.memLp_two.integrable_norm_pow two_ne_zero
  have hg : P[fun ω ↦ ‖B.indicator ξ ω‖ ^ 2 | 𝓕.leftMeasurableSpace S] =ᵐ[P] B.indicator g := by
    refine (condExp_congr_ae (.of_forall fun ω ↦ ?_)).trans (condExp_indicator hsq hB)
    by_cases hω : ω ∈ B <;> simp [hω]
  obtain ⟨ζ, hζm, hζ2, hζ0, hζle⟩ :=
    h.memLp_two_indicator.exists_centered_indicator_add h.condExp_eq_zero hA.nullMeasurableSet hg
  have hA2 : MemLp (A.indicator (B.indicator ξ)) 2 P :=
    h.memLp_two_indicator.indicator hA.nullMeasurableSet
  set ξ' : Ω → E := A.indicator (B.indicator ξ) + Aᶜ.indicator ζ
  have hξ'2 : MemLp ξ' 2 P := hA2.add hζ2
  have hξ'A {ω : Ω} (hω : ω ∈ A) : ξ' ω = ξ ω := by simp [ξ', hω, hAB hω]
  refine ⟨ξ', .of_condExp_eq_zero hS ?_ hξ'2 ?_, fun ω hω ↦ hξ'A hω, ?_⟩
  · exact ((h.stronglyMeasurable.indicator hS.measurableSet_lt_top).indicator hAS).add
      ((hζm.mono hS.leftMeasurableSpace_le).indicator hAS.compl)
  · refine (condExp_indicator (hξ'2.integrable one_le_two) hB).trans ?_
    filter_upwards [hζ0] with ω hω
    simp [indicator, hω]
  · have hle : ∫⁻ ω in Aᶜ, ‖ξ' ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (g ω) ∂P := by
      have hg0 : 0 ≤ᵐ[P] g := condExp_nonneg (.of_forall fun ω ↦ by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
        (ae_restrict_of_ae hg0), ← setIntegral_congr_fun hA fun ω hω ↦
          indicator_of_mem (hAB hω) g]
      refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hζle)
      rw [integral_norm_sq_eq_toReal_eLpNorm_sq hζ2.aestronglyMeasurable, ← ENNReal.toReal_pow,
        ENNReal.ofReal_toReal (ENNReal.pow_ne_top hζ2.eLpNorm_ne_top),
        eLpNorm_two_sq_eq_lintegral hζ2.aestronglyMeasurable, ← lintegral_indicator hA.compl]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ A <;> simp [ξ', hω]
    calc eLpNorm (B.indicator ξ') 2 P ^ 2 ≤ eLpNorm ξ' 2 P ^ 2 := by
          gcongr
          exact eLpNorm_indicator_le ξ' (hm _ hB).nullMeasurableSet
      _ = ∫⁻ ω in A, ‖ξ' ω‖ₑ ^ 2 ∂P + ∫⁻ ω in Aᶜ, ‖ξ' ω‖ₑ ^ 2 ∂P := by
          rw [eLpNorm_two_sq_eq_lintegral hξ'2.aestronglyMeasurable, lintegral_add_compl _ hA]
      _ ≤ ∫⁻ ω in A, ‖ξ ω‖ₑ ^ 2 ∂P + ∫⁻ ω in A, ENNReal.ofReal (g ω) ∂P :=
          add_le_add (setLIntegral_congr_fun hA fun ω hω ↦ by simp only [hξ'A hω]).le hle
      _ = ∫⁻ ω in A, (‖ξ ω‖ₑ ^ 2 + ENNReal.ofReal (g ω)) ∂P :=
          (lintegral_add_left' (h.memLp_two.aestronglyMeasurable.eNorm.pow_const 2).restrict _).symm

omit [CompleteSpace E] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- For a centered jump `ξ` at `S` and any random time `τ`,
`E[1_{S < τ} (‖ξ‖² + E[‖ξ‖² | 𝓕_{S−}])] ≤ 2 E‖ξ 1_{S < ∞}‖²`. In particular, the bound of
`TauCeti.IsCenteredJump.exists_isCenteredJump_eq_on_lt` is finite. -/
theorem IsCenteredJump.setLIntegral_add_condExp_le (h : IsCenteredJump S ξ 𝓕 P)
    (τ : Ω → WithTop ι) :
    ∫⁻ ω in {ω | S ω < τ ω}, (‖ξ ω‖ₑ ^ 2 +
        ENNReal.ofReal ((P[fun ω ↦ ‖ξ ω‖ ^ 2 | 𝓕.leftMeasurableSpace S]) ω)) ∂P ≤
      2 * eLpNorm ({ω | S ω < ⊤}.indicator ξ) 2 P ^ 2 := by
  have hm := h.isStoppingTime.leftMeasurableSpace_le_ambient
  have hB : MeasurableSet[𝓕.leftMeasurableSpace S] {ω | S ω < ⊤} :=
    𝓕.measurableSet_leftMeasurableSpace_lt_top S
  have hsq : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) P := h.memLp_two.integrable_norm_pow two_ne_zero
  have hξ : AEStronglyMeasurable ξ (P.restrict {ω | S ω < ⊤}) :=
    h.memLp_two.aestronglyMeasurable.restrict
  have hcond : ∫⁻ ω in {ω | S ω < ⊤},
      ENNReal.ofReal ((P[fun ω ↦ ‖ξ ω‖ ^ 2 | 𝓕.leftMeasurableSpace S]) ω) ∂P =
        ∫⁻ ω in {ω | S ω < ⊤}, ‖ξ ω‖ₑ ^ 2 ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (condExp_nonneg (.of_forall fun ω ↦ by positivity))),
      setIntegral_condExp hm hsq hB,
      ofReal_integral_eq_lintegral_ofReal hsq.integrableOn (.of_forall fun ω ↦ by positivity)]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsub : {ω | S ω < τ ω} ⊆ {ω | S ω < ⊤} := ofPred_subset_ofPred.2 fun _ ↦ lt_top_of_lt
  refine (lintegral_mono_set hsub).trans ?_
  rw [lintegral_add_left' (hξ.eNorm.pow_const 2), hcond, ← two_mul,
    eLpNorm_indicator_eq_eLpNorm_restrict (hm _ hB).nullMeasurableSet,
    eLpNorm_two_sq_eq_lintegral hξ]

end OneJump

section Series

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [InnerProductSpace ℝ E] [CompleteSpace E] {κ : Type*} {S : κ → Ω → WithTop ι}
  {ξ ξ' : κ → Ω → E} {τ : Ω → WithTop ι} {w w' : SquareIntegrable E P 𝓕}

/-- Let `w` be the sum in `ℳ²(E)` of a series of centered jumps at stopping times with pairwise
disjoint graphs. If `E‖ξ_n 1_{S_n < ∞}‖² ≤ b n` for every `n`, then `‖w‖² ≤ ∑ n, b n`. -/
theorem SquareIntegrable.eNorm_sq_le_tsum_of_hasSum_toSquareIntegrable
    (h : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P)
    (hS : Pairwise fun n m ↦ Disjoint (stochGraph (S n)) (stochGraph (S m)))
    (hw : HasSum (fun n ↦ (h n).toSquareIntegrable) w) {b : κ → ℝ≥0∞}
    (hb : ∀ n, eLpNorm ({ω | S n ω < ⊤}.indicator (ξ n)) 2 P ^ 2 ≤ b n) :
    ‖w‖ₑ ^ 2 ≤ ∑' n, b n := by
  have hsum := hasSum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
    (fun n m hnm ↦ (h n).inner_toSquareIntegrable_eq_zero (h m) (hS hnm)) hw
  have hsq (X : SquareIntegrable E P 𝓕) : ENNReal.ofReal (‖X‖ ^ 2) = ‖X‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← hsq, ← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable]
  exact tsum_le_tsum fun n ↦ by
    simpa only [hsq, (h n).eNorm_toSquareIntegrable] using hb n

/-- Let `w` and `w'` be the sums in `ℳ²(E)` of two series of centered jumps at the same times `S n`.
If the jumps coincide on `{S n < τ}`, then almost surely `w` and `w'` coincide strictly before
`τ`. -/
theorem SquareIntegrable.ae_eq_of_lt_of_hasSum_toSquareIntegrable [Countable κ]
    (h : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P) (h' : ∀ n, IsCenteredJump (S n) (ξ' n) 𝓕 P)
    (hw : HasSum (fun n ↦ (h n).toSquareIntegrable) w)
    (hw' : HasSum (fun n ↦ (h' n).toSquareIntegrable) w')
    (heq : ∀ n ω, S n ω < τ ω → ξ' n ω = ξ n ω) :
    ∀ᵐ ω ∂P, ∀ t : ι, t < τ ω → w' t ω = w t ω := by
  filter_upwards [ae_apply_eq_of_hasSum_of_forall_eq hw' hw,
    ae_all_iff.2 fun n ↦ (h n).coeFn_toSquareIntegrable,
    ae_all_iff.2 fun n ↦ (h' n).coeFn_toSquareIntegrable] with ω hω h₁ h₂ t ht
  refine hω t fun n ↦ ?_
  rw [h₁ n t, h₂ n t]
  rcases le_or_gt (S n ω) t with hn | hn
  · rw [singleJump_of_le hn, singleJump_of_le hn, heq n ω (hn.trans_lt ht)]
  · rw [singleJump_of_lt hn, singleJump_of_lt hn]

/-- **Modifying a series of centered jumps from a stopping time on** (Métivier 19.5). Let `w` be the
sum in `ℳ²(E)` of a series of centered jumps `ξ n` at stopping times `S n` with pairwise disjoint
graphs, and let `τ` be a stopping time. There is a series of centered jumps at the same times, with
a sum `W` in `ℳ²(E)`, which almost surely coincides with `w` strictly before `τ` and satisfies
`‖W‖² ≤ ∑ n, E[1_{S n < τ} (‖ξ n‖² + E[‖ξ n‖² | 𝓕_{S n −}])]`.

Every martingale orthogonal to the centered jumps at the times `S n` is orthogonal to `W`. -/
theorem IsCenteredJump.exists_hasSum_toSquareIntegrable_eq_of_lt [𝓕.IsComplete P] [Countable κ]
    (h : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P)
    (hS : Pairwise fun n m ↦ Disjoint (stochGraph (S n)) (stochGraph (S m)))
    (hw : HasSum (fun n ↦ (h n).toSquareIntegrable) w) (hτ : IsStoppingTime 𝓕 τ) :
    ∃ (ξ' : κ → Ω → E) (h' : ∀ n, IsCenteredJump (S n) (ξ' n) 𝓕 P) (W : SquareIntegrable E P 𝓕),
      HasSum (fun n ↦ (h' n).toSquareIntegrable) W ∧
      (∀ᵐ ω ∂P, ∀ t : ι, t < τ ω → W t ω = w t ω) ∧
      ‖W‖ₑ ^ 2 ≤ ∑' n, ∫⁻ ω in {ω | S n ω < τ ω}, (‖ξ n ω‖ₑ ^ 2 +
        ENNReal.ofReal ((P[fun ω ↦ ‖ξ n ω‖ ^ 2 | 𝓕.leftMeasurableSpace (S n)]) ω)) ∂P := by
  choose ξ' h' heq hle using fun n ↦ (h n).exists_isCenteredJump_eq_on_lt hτ
  have hterm (n : κ) : ‖(h' n).toSquareIntegrable‖ ^ 2 ≤ 2 * ‖(h n).toSquareIntegrable‖ ^ 2 := by
    have hn := (hle n).trans ((h n).setLIntegral_add_condExp_le τ)
    rw [← (h' n).eNorm_toSquareIntegrable, ← (h n).eNorm_toSquareIntegrable] at hn
    simpa using ENNReal.toReal_mono (by finiteness) hn
  have horth {ζ : κ → Ω → E} (hζ : ∀ n, IsCenteredJump (S n) (ζ n) 𝓕 P) : Pairwise fun n m ↦
      ⟪(hζ n).toSquareIntegrable, (hζ m).toSquareIntegrable⟫_ℝ = 0 := fun n m hnm ↦
    (hζ n).inner_toSquareIntegrable_eq_zero (hζ m) (hS hnm)
  have hsum : Summable fun n ↦ (h' n).toSquareIntegrable :=
    (summable_iff_summable_norm_sq_of_pairwise_inner_eq_zero (horth h')).2 <|
      .of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm
        ((hasSum_norm_sq_of_pairwise_inner_eq_zero (horth h) hw).summable.mul_left 2)
  exact ⟨ξ', h', _, hsum.hasSum,
    SquareIntegrable.ae_eq_of_lt_of_hasSum_toSquareIntegrable h h' hw hsum.hasSum heq,
    SquareIntegrable.eNorm_sq_le_tsum_of_hasSum_toSquareIntegrable h' hS hsum.hasSum hle⟩

end Series

end TauCeti
