/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SDE.StrongSolution.Basic
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.EquivalentMeasure
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Process.Predictable.L2
import TauCeti.Probability.Process.TimeIntegral
import TauCeti.Probability.Process.TimeMeasure.Weight
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Existence of strong solutions for Lipschitz coefficients

Let `W` be a pre-Brownian motion relative to a filtration `ℱ`.
Suppose that the coefficients `b` and `σ` are jointly measurable and that, over each finite time
horizon, they are Lipschitz in space uniformly in time and bounded at `x = 0`. Then
`dX = b(t, X) dt + σ(t, X) dW` has a strong solution for every `ℱ 0`-measurable initial value `ξ`.
No moment of `ξ` is needed, the constants may grow with the horizon, the filtration need not be
complete, and nothing is assumed on the paths of `W`.

## Main results

* `TauCeti.Probability.exists_isStrongSolution`: existence of a strong solution. Its uniqueness is
  `TauCeti.Probability.IsStrongSolution.indist_of_lipschitz`.

## Implementation notes

Karatzas and Shreve iterate the Picard map `Y ↦ ξ + ∫ b(s, Y) ds + ∫ σ(s, Y) dW` on one finite
horizon after the other, first for square integrable `ξ`, and then truncate `ξ`. Here both
reductions are avoided.

* The measure `P` is replaced by an equivalent probability measure with `ℱ 0`-measurable density,
  under which `ξ` is square integrable. The process `W` is still a filtered pre-Brownian motion for
  this measure (`TauCeti.Probability.IsFilteredPreBrownianReal.withDensity`), and strong solutions
  are the same for both measures (`TauCeti.Probability.IsStrongSolution.mono_ac`).
* The process `W` is replaced by a predictable modification with almost surely continuous paths,
  which has the same Itô integrals. It is given by
  `TauCeti.Probability.IsFilteredPreBrownianReal.exists_isStronglyPredictable_isBrownianReal_ae_eq`.
* Time is weighted by a density `w` on `[0, ∞)` adapted to the constants of the coefficients
  (`TauCeti.Probability.exists_weight_lintegral_Ioi_le`). By the Itô isometry the Picard map
  contracts the `L²` space of predictable processes for the weighted time measure
  (`TauCeti.L2Predictable`) by the factor `1 / 2`, on all of `[0, ∞)` at once.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.2.B, Theorem 2.9.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H H' K X X' J β : ℝ≥0 → Ω → ℝ} {b σ f : ℝ≥0 → ℝ → ℝ} {ξ : Ω → ℝ} {M : ℝ≥0 → ℝ≥0}
  {w : ℝ≥0 → ℝ≥0∞}

/-! ### The weight -/

/-- A weight `w` on the half-line which makes the Picard map with constants `M t` on `[0, t]`
contract by the factor `1 / 2`. -/
private structure IsPicardWeight (M : ℝ≥0 → ℝ≥0) (w : ℝ≥0 → ℝ≥0∞) : Prop where
  measurable : Measurable w
  lintegral_ne_top : ∫⁻ t, w t ∂nnvolume ≠ ∞
  exists_le : ∀ T, ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ t ≤ T, c ≤ w t
  setLIntegral_Ioi_le :
    ∀ s, ∫⁻ t in Ioi s, (8 * (t + 1) * M t ^ 2 : ℝ≥0) * w t ∂nnvolume ≤ w s

private theorem exists_isPicardWeight (hM : Monotone M) : ∃ w, IsPicardWeight M w := by
  obtain ⟨w, hw, hw2, hwpos, hCw⟩ := exists_weight_lintegral_Ioi_le
    (C := fun t ↦ 8 * (t + 1) * M t ^ 2 + 1) fun s t hst ↦ by
      have := hM hst
      dsimp only
      gcongr
  refine ⟨w, hw, ?_, hwpos, fun s ↦
    (lintegral_mono fun t ↦ by gcongr; exact le_self_add).trans (hCw s)⟩
  refine ne_top_of_le_ne_top ENNReal.ofNat_ne_top (le_trans ?_ ((hCw 0).trans (hw2 0)))
  rw [setLIntegral_congr Ioi_ae_eq_Ici, ← bot_eq_zero, Ici_bot, Measure.restrict_univ]
  exact lintegral_mono fun t ↦ le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 le_add_self)

/-- If `β` and `K` are bounded on `[0, t]` by `M t` times `h`, then the weighted energy of
`∫ β ds + ∫ K dW` is at most a quarter of that of `h`. -/
private theorem four_mul_lintegral_weight_le (hJ : IsItoIntegral ℱ P W K J)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hβ : Measurable (Function.uncurry β))
    (hM : Monotone M) (hw : IsPicardWeight M w)
    {h : ℝ≥0 × Ω → ℝ} (hh : Measurable h)
    (hβh : ∀ t, ∀ s ≤ t, ∀ ω, |β s ω| ≤ M t * h (s, ω))
    (hKh : ∀ t, ∀ s ≤ t, ∀ ω, |K s ω| ≤ M t * h (s, ω)) :
    4 * ∫⁻ t, w t * ∫⁻ ω, ‖(∫ s, β s ω ∂timeMeasure t) + J t ω‖ₑ ^ 2 ∂P ∂nnvolume ≤
      ∫⁻ t, w t * ∫⁻ ω, ‖h (t, ω)‖ₑ ^ 2 ∂P ∂nnvolume := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hh2 : Measurable fun p ↦ ‖h p‖ₑ ^ 2 := hh.eNorm.pow_const 2
  have key (t : ℝ≥0) : 4 * ∫⁻ ω, ‖(∫ s, β s ω ∂timeMeasure t) + J t ω‖ₑ ^ 2 ∂P ≤
      (8 * (t + 1) * M t ^ 2 : ℝ≥0) * ∫⁻ s, ∫⁻ ω, ‖h (s, ω)‖ₑ ^ 2 ∂P ∂timeMeasure t := by
    have hb {f : ℝ≥0 → Ω → ℝ} (hf : ∀ t, ∀ s ≤ t, ∀ ω, |f s ω| ≤ M t * h (s, ω)) :
        ∫⁻ p, ‖f p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P ≤
          M t ^ 2 * ∫⁻ s, ∫⁻ ω, ‖h (s, ω)‖ₑ ^ 2 ∂P ∂timeMeasure t := by
      rw [← lintegral_prod _ hh2.aemeasurable, ← lintegral_const_mul _ hh2]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_mem_Ioc_timeMeasure_prod P t] with p hp
      rw [← mul_pow]
      refine pow_le_pow_left ?_ 2
      have h1 : ‖f p.1 p.2‖ₑ ≤ ‖(M t : ℝ) * h p‖ₑ :=
        eNorm_le_iff_norm_le.2 ((hf t p.1 hp.2 p.2).trans (le_abs_self _))
      simpa [eNorm_mul] using h1
    calc _ ≤ 4 * (2 * (t * (M t ^ 2 * ∫⁻ s, ∫⁻ ω, ‖h (s, ω)‖ₑ ^ 2 ∂P ∂timeMeasure t) +
          M t ^ 2 * ∫⁻ s, ∫⁻ ω, ‖h (s, ω)‖ₑ ^ 2 ∂P ∂timeMeasure t)) := by
          refine mul_le_mul_right ((hJ.lintegral_eNorm_integral_add_sq_le hW t
            hβ.aemeasurable).trans ?_) _
          gcongr
          exacts [hb hβh, hb hKh]
      _ = _ := by push_cast; ring
  have hD : Measurable fun t : ℝ≥0 ↦ ((8 * (t + 1) * M t ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    have := hM.measurable
    fun_prop
  calc _ = ∫⁻ t, w t * (4 * ∫⁻ ω, ‖(∫ s, β s ω ∂timeMeasure t) + J t ω‖ₑ ^ 2 ∂P) ∂nnvolume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        exact lintegral_congr fun t ↦ by ring
    _ ≤ _ := lintegral_mono fun t ↦ mul_le_mul_right (key t) _
    _ ≤ _ := lintegral_mul_lintegral_timeMeasure_le (hw.measurable.mul hD).aemeasurable
        (.of_forall hw.setLIntegral_Ioi_le)

/-! ### The Picard map -/

/-- The conditions on a coefficient `f` with constants `M t` on `[0, t]`. -/
private structure IsPicardCoeff (M : ℝ≥0 → ℝ≥0) (f : ℝ≥0 → ℝ → ℝ) : Prop where
  measurable : Measurable (Function.uncurry f)
  abs_sub_le : ∀ t, ∀ s ≤ t, ∀ x y, |f s x - f s y| ≤ M t * |x - y|
  abs_le : ∀ t, ∀ s ≤ t, ∀ x, |f s x| ≤ M t * (1 + |x|)

/-- `X` is a predictable process with almost surely continuous paths which is almost surely equal to
`ξ + ∫ b(s, H) ds + ∫ σ(s, H) dW`. -/
private structure IsPicardStep (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (b σ : ℝ≥0 → ℝ → ℝ) (ξ : Ω → ℝ) (H X : ℝ≥0 → Ω → ℝ) : Prop where
  ae_integrable : ∀ᵐ ω ∂P, ∀ T, Integrable (fun s ↦ b s (H s ω)) (timeMeasure T)
  isStronglyPredictable : IsStronglyPredictable ℱ X
  ae_continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω
  exists_isItoIntegral : ∃ J, IsItoIntegral ℱ P W (fun t ω ↦ σ t (H t ω)) J ∧
    ∀ᵐ ω ∂P, ∀ t, X t ω = ξ ω + (∫ s, b s (H s ω) ∂timeMeasure t) + J t ω

/-- A coefficient along a process of finite weighted energy is square integrable on finite
horizons. -/
private theorem IsPicardCoeff.memLp [IsFiniteMeasure P] (hf : IsPicardCoeff M f)
    (hw : IsPicardWeight M w) (hH : IsStronglyPredictable ℱ H)
    (hH2 : MemLp (Function.uncurry H) 2 ((nnvolume.withDensity w).prod P)) (T : ℝ≥0) :
    MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 (H p.1 p.2)) 2 ((timeMeasure T).prod P) := by
  have hHm := (hH.mono ℱ.predictable_le_prod).measurable
  obtain ⟨c, hc, hcw⟩ := hw.exists_le T
  obtain ⟨C, hC, hCw⟩ := exists_timeMeasure_le_smul_withDensity hc
    ((ae_mem_Ioc_timeMeasure T).mono fun t ht ↦ hcw t ht.2)
  have hle : (timeMeasure T).prod P ≤ C • (nnvolume.withDensity w).prod P := by
    rw [← Measure.prod_smul_left]
    exact Measure.prod_mono hCw le_rfl
  have h1 : MemLp (fun p : ℝ≥0 × Ω ↦ (M T : ℝ) * (1 + ‖Function.uncurry H p‖)) 2
      ((timeMeasure T).prod P) :=
    ((memLp_const 1).add (hH2.of_measure_le_smul hC hle).norm).const_mul _
  refine h1.mono (hf.measurable.comp (measurable_fst.prodMk hHm)).aestronglyMeasurable ?_
  filter_upwards [ae_mem_Ioc_timeMeasure_prod P T] with p hp
  exact (hf.abs_le T p.1 hp.2 _).trans (le_abs_self _)

/-- The Picard map is defined on predictable processes of finite weighted energy. -/
private theorem exists_isPicardStep (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (hb : IsPicardCoeff M b) (hσ : IsPicardCoeff M σ)
    (hξ : StronglyMeasurable[ℱ 0] ξ) (hw : IsPicardWeight M w) (hH : IsStronglyPredictable ℱ H)
    (hH2 : MemLp (Function.uncurry H) 2 ((nnvolume.withDensity w).prod P)) :
    ∃ X, IsPicardStep ℱ P W b σ ξ H X := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hBf {f : ℝ≥0 → ℝ → ℝ} (hf : IsPicardCoeff M f) :
      BrownianIntegrable ℱ P fun t ω ↦ f t (H t ω) := by
    refine ⟨?_, fun T ↦ ?_⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (hf.measurable.comp
        (ℱ.measurable_fst_predictable.prodMk hH.measurable)).stronglyMeasurable
    · simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, timeMeasure_def,
        Function.uncurry_def] using hf.memLp hw hH hH2 T
  have hB := hBf hσ
  obtain ⟨J, hJ, hJp, -⟩ := hB.locallyBrownianIntegrable.exists_isItoIntegral hW hWc
  have hi : ∀ᵐ ω ∂P, ∀ T, Integrable (fun s ↦ b s (H s ω)) (timeMeasure T) :=
    (hBf hb).locallyBrownianIntegrable.ae_memLp_timeMeasure.mono fun ω hω T ↦
      (hω T).integrable one_le_two
  have hξp : IsStronglyProgressive ℱ fun (_ : ℝ≥0) ↦ ξ :=
    (isStronglyPredictable_const_bot (by rwa [bot_eq_zero])).isStronglyProgressive
  have hbp := (hBf hb).isStronglyPredictable.isStronglyProgressive.integral_Ioc nnvolume 0
  simp only [← timeMeasure_eq_nnvolume_restrict] at hbp
  have hYc : ∀ᵐ ω ∂P, Continuous fun t ↦
      ξ ω + (∫ s, b s (H s ω) ∂timeMeasure t) + J t ω := by
    filter_upwards [hi, hJ.ae_continuous] with ω h1 h2
    exact (continuous_const.add (continuous_integral_timeMeasure h1)).add h2
  obtain ⟨X, hX, hXc, hXY⟩ := ((hξp.add hbp).add hJp).stronglyAdapted
    |>.exists_isStronglyPredictable_indist_of_ae_continuous hYc
  exact ⟨X, hi, hX, hXc, J, hJ, hXY⟩

/-- For a square integrable initial value the Picard map preserves finite weighted energy. -/
private theorem IsPicardStep.memLp (hX : IsPicardStep ℱ P W b σ ξ H X)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hM : Monotone M) (hb : IsPicardCoeff M b)
    (hσ : IsPicardCoeff M σ) (hξ : StronglyMeasurable ξ) (hξ2 : MemLp ξ 2 P)
    (hw : IsPicardWeight M w) (hH : IsStronglyPredictable ℱ H)
    (hH2 : MemLp (Function.uncurry H) 2 ((nnvolume.withDensity w).prod P)) :
    MemLp (Function.uncurry X) 2 ((nnvolume.withDensity w).prod P) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsFiniteMeasure (nnvolume.withDensity w) :=
    isFiniteMeasure_withDensity hw.lintegral_ne_top
  have hHm := (hH.mono ℱ.predictable_le_prod).measurable
  obtain ⟨J, hJ, heq⟩ := hX.exists_isItoIntegral
  have hZm : Measurable fun p : ℝ≥0 × Ω ↦ Function.uncurry X p - ξ p.2 :=
    (hX.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.sub
      (hξ.measurable.comp measurable_snd)
  have hZ2 : MemLp (fun p : ℝ≥0 × Ω ↦ Function.uncurry X p - ξ p.2) 2
      ((nnvolume.withDensity w).prod P) := by
    have hh : Measurable fun p : ℝ≥0 × Ω ↦ 1 + |Function.uncurry H p| := hHm.norm.const_add 1
    have h := four_mul_lintegral_weight_le (β := fun s ω ↦ b s (H s ω)) hJ hW
      (hb.measurable.comp (measurable_fst.prodMk hHm)) hM hw hh
      (fun t s hs ω ↦ hb.abs_le t s hs _) (fun t s hs ω ↦ hσ.abs_le t s hs _)
    have h1 : MemLp (fun p ↦ 1 + |Function.uncurry H p|) 2 ((nnvolume.withDensity w).prod P) :=
      (memLp_const 1).add hH2.abs
    rw [← lintegral_prod_withDensity_left hw.measurable.aemeasurable
        (hh.eNorm.pow_const 2).aemeasurable,
      ← eLpNorm_two_sq_eq_lintegral hh.aestronglyMeasurable] at h
    rw [hZm.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top,
      lintegral_prod_withDensity_left hw.measurable.aemeasurable
        (hZm.eNorm.pow_const 2).aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun t ↦ congrArg (w t * ·) (lintegral_congr_ae ?_))
      (((le_mul_of_one_le_left' (by norm_num)).trans h).trans_lt
        (ENNReal.pow_lt_top h1.eLpNorm_lt_top))
    filter_upwards [heq] with ω hω
    simp only [Function.uncurry, hω t]
    ring_nf
  refine (hZ2.add (hξ2.comp_snd (nnvolume.withDensity w))).ae_eq (.of_forall fun p ↦ ?_)
  simp

/-- The Picard map contracts the weighted energy of differences by the factor `1 / 4`. -/
private theorem IsPicardStep.four_mul_lintegral_sub_le (hX : IsPicardStep ℱ P W b σ ξ H X)
    (hX' : IsPicardStep ℱ P W b σ ξ H' X') (hW : IsFilteredPreBrownianReal ℱ W P)
    (hM : Monotone M) (hb : IsPicardCoeff M b) (hσ : IsPicardCoeff M σ) (hw : IsPicardWeight M w)
    (hH : IsStronglyPredictable ℱ H) (hH' : IsStronglyPredictable ℱ H') :
    4 * ∫⁻ p, ‖(Function.uncurry X - Function.uncurry X') p‖ₑ ^ 2
        ∂(nnvolume.withDensity w).prod P ≤
      ∫⁻ p, ‖(Function.uncurry H - Function.uncurry H') p‖ₑ ^ 2
        ∂(nnvolume.withDensity w).prod P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hHm := (hH.mono ℱ.predictable_le_prod).measurable
  have hHm' := (hH'.mono ℱ.predictable_le_prod).measurable
  have hXm := (hX.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.sub
    ((hX'.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable)
  obtain ⟨J, hJ, heq⟩ := hX.exists_isItoIntegral
  obtain ⟨J', hJ', heq'⟩ := hX'.exists_isItoIntegral
  have h := four_mul_lintegral_weight_le (β := fun s ω ↦ b s (H s ω) - b s (H' s ω))
    (h := fun p ↦ |(Function.uncurry H - Function.uncurry H') p|) (hJ.sub hJ') hW
    ((hb.measurable.comp (measurable_fst.prodMk hHm)).sub
      (hb.measurable.comp (measurable_fst.prodMk hHm')))
    hM hw (hHm.sub hHm').norm
    (fun t s hs ω ↦ hb.abs_sub_le t s hs _ _) (fun t s hs ω ↦ hσ.abs_sub_le t s hs _ _)
  rw [lintegral_prod_withDensity_left hw.measurable.aemeasurable
      (hXm.eNorm.pow_const 2).aemeasurable,
    lintegral_prod_withDensity_left hw.measurable.aemeasurable
      ((hHm.sub hHm').eNorm.pow_const 2).aemeasurable]
  simp only [← Real.norm_eq_abs, eNorm_norm] at h
  refine le_of_eq_of_le (congrArg (4 * ·) ?_) h
  refine lintegral_congr fun t ↦ congrArg (w t * ·) (lintegral_congr_ae ?_)
  filter_upwards [heq, heq', hX.ae_integrable, hX'.ae_integrable] with ω h1 h2 h3 h4
  simp only [Function.uncurry, h1 t, h2 t, Pi.sub_apply, integral_sub (h3 t) (h4 t)]
  ring_nf

/-! ### The fixed point -/

/-- For a square integrable initial value the Picard map has a fixed point, up to equality almost
everywhere for the weighted time measure. -/
private theorem exists_isPicardStep_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (hM : Monotone M) (hb : IsPicardCoeff M b)
    (hσ : IsPicardCoeff M σ) (hξ : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (hw : IsPicardWeight M w) :
    ∃ H X, IsPicardStep ℱ P W b σ ξ H X ∧
      Function.uncurry X =ᵐ[(nnvolume.withDensity w).prod P] Function.uncurry H := by
  set ν := (nnvolume.withDensity w).prod P
  choose H hHp hH2 hHf using L2Predictable.exists_toL2Predictable_eq (E := ℝ) (𝓕 := ℱ) (ν := ν)
  choose X hX using fun f ↦ exists_isPicardStep hW hWc hb hσ hξ hw (hHp f) (hH2 f)
  have hX2 (f : L2Predictable ℝ ℱ ν) : MemLp (Function.uncurry (X f)) 2 ν :=
    (hX f).memLp hW hM hb hσ (hξ.mono (ℱ.le 0)) hξ2 hw (hHp f) (hH2 f)
  let Φ (f : L2Predictable ℝ ℱ ν) : L2Predictable ℝ ℱ ν :=
    (hX f).isStronglyPredictable.toL2Predictable (hX2 f)
  -- By definition, `Φ f` is the class of `X f`.
  have hΦv (f : L2Predictable ℝ ℱ ν) :
      Φ f = (hX f).isStronglyPredictable.toL2Predictable (hX2 f) := rfl
  have hdist {U V : ℝ≥0 → Ω → ℝ} (hU : IsStronglyPredictable ℱ U)
      (hU2 : MemLp (Function.uncurry U) 2 ν) (hV : IsStronglyPredictable ℱ V)
      (hV2 : MemLp (Function.uncurry V) 2 ν) :
      edist (hU.toL2Predictable hU2) (hV.toL2Predictable hV2) ^ 2 =
        ∫⁻ p, ‖(Function.uncurry U - Function.uncurry V) p‖ₑ ^ 2 ∂ν := by
    rw [eDist_eq_eNorm_sub, ← hU.toL2Predictable_sub hU2 hV hV2,
      IsStronglyPredictable.eNorm_toL2Predictable, Function.uncurry_sub,
      eLpNorm_two_sq_eq_lintegral (hU2.sub hV2).aestronglyMeasurable]
  have hΦ : ContractingWith 2⁻¹ Φ := by
    refine ⟨by norm_num, fun f g ↦ ?_⟩
    have h2 : edist f g ^ 2 =
        ∫⁻ p, ‖(Function.uncurry (H f) - Function.uncurry (H g)) p‖ₑ ^ 2 ∂ν := by
      rw [← hdist (hHp f) (hH2 f) (hHp g) (hH2 g), hHf, hHf]
    have h3 : (2 * edist (Φ f) (Φ g)) ^ 2 ≤ edist f g ^ 2 := by
      rw [mul_pow, hΦv, hΦv, hdist, h2, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
      exact (hX f).four_mul_lintegral_sub_le (hX g) hW hM hb hσ hw (hHp f) (hHp g)
    rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_comm]
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h3
  set f := hΦ.fixedPoint
  refine ⟨H f, X f, hX f, ((hX f).isStronglyPredictable.toL2Predictable_eq_toL2Predictable_iff
    (hX2 f) (hHp f) (hH2 f)).1 ?_⟩
  rw [← hΦv, hΦ.fixedPoint_isFixedPt.eq, hHf]

/-- A fixed point of the Picard map is a strong solution. -/
private theorem IsPicardStep.isStrongSolution [SFinite P] (hX : IsPicardStep ℱ P W b σ ξ H X)
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (hXH : Function.uncurry X =ᵐ[nnvolume.prod P] Function.uncurry H) :
    IsStrongSolution ℱ P W b σ ξ X := by
  have hle (T : ℝ≥0) : timeMeasure T ≤ nnvolume := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact Measure.restrict_le_self
  have hω : ∀ᵐ ω ∂P, ∀ T, (fun s ↦ X s ω) =ᵐ[timeMeasure T] fun s ↦ H s ω :=
    (Measure.ae_ae_snd_of_ae_prod _ _ hXH).mono fun ω hω T ↦ ae_mono (hle T) hω
  obtain ⟨J, hJ, heq⟩ := hX.exists_isItoIntegral
  refine ⟨hb, hσ, hX.isStronglyPredictable.isStronglyProgressive, hX.ae_continuous, ?_, _, J, hJ,
    fun T ↦ ?_, ?_⟩
  · filter_upwards [hX.ae_integrable, hω] with ω h1 h2 T
    exact (h1 T).congr ((h2 T).mono fun s hs ↦ (congrArg (b s) hs).symm)
  · filter_upwards [ae_mono (Measure.prod_mono (hle T) le_rfl) hXH] with p hp
      using congrArg (σ p.1) hp
  · filter_upwards [heq, hω] with ω h1 h2 t
    rw [h1 t, integral_congr_ae ((h2 t).mono fun s hs ↦ congrArg (b s) hs)]

/-- Constants which bound the coefficients on every finite horizon can be chosen monotone. -/
private theorem exists_monotone_isPicardCoeff (hb : Measurable (Function.uncurry b))
    (hσ : Measurable (Function.uncurry σ))
    (hLip : ∀ T : ℝ≥0, ∃ L : ℝ≥0, ∀ t ≤ T, ∀ x y,
      |b t x - b t y| + |σ t x - σ t y| ≤ L * |x - y|)
    (hBound : ∀ T : ℝ≥0, ∃ K : ℝ≥0, ∀ t ≤ T, |b t 0| + |σ t 0| ≤ K) :
    ∃ M, Monotone M ∧ IsPicardCoeff M b ∧ IsPicardCoeff M σ := by
  choose L hL using hLip
  choose K hK using hBound
  let M (t : ℝ≥0) : ℝ≥0 := partialSups (fun n : ℕ ↦ L n + K n) ⌈t⌉₊
  have hM : Monotone M := (partialSups _).monotone.comp Nat.ceil_mono
  have hLM (t : ℝ≥0) : (L ⌈t⌉₊ : ℝ) + K ⌈t⌉₊ ≤ M t := by
    exact_mod_cast le_partialSups (fun n : ℕ ↦ L n + K n) ⌈t⌉₊
  have hLip' (t s : ℝ≥0) (hs : s ≤ t) (x y : ℝ) :
      |b s x - b s y| + |σ s x - σ s y| ≤ M t * |x - y| := by
    refine (hL ⌈t⌉₊ s (hs.trans (Nat.le_ceil t)) x y).trans ?_
    gcongr
    exact (le_add_of_nonneg_right (K _).coe_nonneg).trans (hLM t)
  have hgr (t s : ℝ≥0) (hs : s ≤ t) (x : ℝ) : |b s x| + |σ s x| ≤ M t * (1 + |x|) := by
    have h1 := hL ⌈t⌉₊ s (hs.trans (Nat.le_ceil t)) x 0
    have h2 := hK ⌈t⌉₊ s (hs.trans (Nat.le_ceil t))
    have h3 := abs_sub_abs_le_abs_sub (b s x) (b s 0)
    have h4 := abs_sub_abs_le_abs_sub (σ s x) (σ s 0)
    rw [sub_zero] at h1
    have h5 := mul_le_mul_of_nonneg_right (hLM t) (add_nonneg zero_le_one (abs_nonneg x))
    nlinarith [(L ⌈t⌉₊).coe_nonneg, mul_nonneg (K ⌈t⌉₊).coe_nonneg (abs_nonneg x)]
  exact ⟨M, hM,
    ⟨hb, fun t s hs x y ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hLip' t s hs x y),
      fun t s hs x ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hgr t s hs x)⟩,
    ⟨hσ, fun t s hs x y ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hLip' t s hs x y),
      fun t s hs x ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hgr t s hs x)⟩⟩

/-- **Existence of strong solutions.** Let `W` be a filtered pre-Brownian motion, and let `b` and
`σ` be jointly measurable coefficients which on every finite horizon are Lipschitz in space,
uniformly in time, and bounded at `x = 0`. Then for every `ℱ 0`-measurable `ξ`, with no condition
on its moments, there is a strong solution of `dX = b(t, X) dt + σ(t, X) dW` with initial value
`ξ`. -/
theorem exists_isStrongSolution (hW : IsFilteredPreBrownianReal ℱ W P)
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ))
    (hLip : ∀ T : ℝ≥0, ∃ L : ℝ≥0, ∀ t ≤ T, ∀ x y,
      |b t x - b t y| + |σ t x - σ t y| ≤ L * |x - y|)
    (hBound : ∀ T : ℝ≥0, ∃ K : ℝ≥0, ∀ t ≤ T, |b t 0| + |σ t 0| ≤ K)
    (hξ : StronglyMeasurable[ℱ 0] ξ) : ∃ X, IsStrongSolution ℱ P W b σ ξ X := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨V, -, hVB, hV, hVW⟩ := hW.exists_isStronglyPredictable_isBrownianReal_ae_eq
  obtain ⟨M, hM, hb', hσ'⟩ := exists_monotone_isPicardCoeff hb hσ hLip hBound
  obtain ⟨w, hw⟩ := exists_isPicardWeight hM
  obtain ⟨g, hg, hQ, hPQ, hξ2⟩ := hξ.exists_withDensity_memLp (P := P) (ℱ.le 0) (p := 2)
    ENNReal.ofNat_ne_top
  obtain ⟨H, X, hX, hXH⟩ := exists_isPicardStep_ae_eq (hV.withDensity hg)
    ((withDensity_absolutelyContinuous P g).ae_le hVB.cont) hM hb' hσ' hξ hξ2 hw
  have hac : nnvolume ≪ nnvolume.withDensity w := by
    refine withDensity_absolutelyContinuous' hw.measurable.aemeasurable (.of_forall fun t ↦ ?_)
    obtain ⟨c, hc, h⟩ := hw.exists_le t
    exact ne_bot_of_le_ne_bot hc (h t le_rfl)
  exact ⟨X,
    ((hX.isStrongSolution hb hσ ((hac.prod .rfl).ae_le hXH)).mono_ac hPQ).congr_driver hVW⟩

end TauCeti.Probability
