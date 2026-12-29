/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.Duality
public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.Probability.Distributions.Steinhaus.InfinitePi
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Multiplier.LowFrequency
import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic

/-!
# Sharp Littlewood–Paley series on Bochner spaces

A measurable frequency partition that meets only finitely many bands on each compact
set away from zero admits a two-sided randomized series estimate as soon as the finite
upper estimates hold on the inverse Fourier core and on the reflected dual core.
The series converges over finite subsets in the product space, for every spatial input.
The two bounds may have different constants.

The partial sums stabilize on the dense set of inputs with compact frequency support
away from zero. On these inputs the lower bound is the finite synthesis estimate
of `eLpNorm_sum_fourierInv_le_of_dual_randomized_bound`. Uniform boundedness extends
convergence and both estimates to the entire space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§5.3 and 5.5.
-/

public noncomputable section

open Filter MeasureTheory Function Set
open scoped ENNReal NNReal FourierTransform Pointwise Topology

namespace TauCeti

variable {ι Ω V X : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {ν : Measure Ω} {r : ι → Ω → Circle} {B : ι → Set V}

/-- The sharp Littlewood–Paley estimate with upper constant `C` and synthesis constant `D`.
The operators realize the band indicators on all integrable frequency data with inverse
transform in `Lᵖ`. Their randomized sum converges unconditionally in the joint `Lᵖ` space
to a bounded linear operator. For independent phases use, for example,
`independentPhases_infinitePi_addCircle`. -/
structure SharpLittlewoodPaleyEstimate (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (B : ι → Set V) (ν : Measure Ω) (r : ι → Ω → Circle)
    (C D : ℝ≥0∞) : Prop where
  /-- All partial sums use the same independent uniform phases. -/
  independentPhases : IndependentPhases ν r
  /-- The band projections and their bounded randomized sum on the entire space. -/
  exists_operators :
    ∃ T : ι → Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V),
      (∀ i (a : V → X), Integrable a → ∀ ha : MemLp (𝓕⁻ a) p volume,
        (T i (ha.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ ((B i).indicator a)) ∧
      ∃ R : Lp X p (volume : Measure V) →L[ℂ] Lp X p (ν.prod (volume : Measure V)),
        ∀ f, Tendsto (fun s : Finset ι ↦ eLpNorm (fun z : Ω × V ↦
          (∑ i ∈ s, (r i z.1 : ℂ) • T i f z.2) - R f z) p (ν.prod volume)) atTop (𝓝 0) ∧
          ‖R f‖ₑ ≤ C * ‖f‖ₑ ∧ ‖f‖ₑ ≤ D * ‖R f‖ₑ

namespace SharpLittlewoodPaleyEstimate

/-- Enlarge the two constants independently, keeping the projections and sum operator. -/
theorem mono {p C D C' D' : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : SharpLittlewoodPaleyEstimate X p B ν r C D) (hC : C ≤ C') (hD : D ≤ D') :
    SharpLittlewoodPaleyEstimate X p B ν r C' D' := by
  obtain ⟨T, hT, R, hR⟩ := h.exists_operators
  refine ⟨h.independentPhases, T, hT, R, fun f ↦ ?_⟩
  obtain ⟨ht, hu, hl⟩ := hR f
  exact ⟨ht, hu.trans (mul_le_mul_left hC _), hl.trans (mul_le_mul_left hD _)⟩

variable {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {C D : ℝ≥0}

private theorem exists_phase_maps (hr : IndependentPhases ν r)
    (T : ι → Lp X (.ofReal p) (volume : Measure V) →L[ℂ] Lp X (.ofReal p) (volume : Measure V)) :
    ∃ U : ι → Lp X (.ofReal p) (volume : Measure V) →L[ℂ]
        Lp X (.ofReal p) (ν.prod (volume : Measure V)),
      ∀ i f, (U i f : Ω × V → X) =ᵐ[ν.prod volume] fun z ↦ (r i z.1 : ℂ) • T i f z.2 := by
  have := hr.independent.isProbabilityMeasure
  let a (i : ι) (z : Ω × V) := (r i z.1 : ℂ)
  have ha (i : ι) : MemLp (a i) ∞ (ν.prod volume) :=
    memLp_top_of_bound (Circle.measurable_coe.comp ((hr.measurable i).comp measurable_fst)
      |>.aestronglyMeasurable) 1 (.of_forall fun z ↦ by simp [a])
  let J := Lp.compMeasurePreservingₗᵢ (E := X) (p := ENNReal.ofReal p) ℂ Prod.snd
    (measurePreserving_snd (μ := ν) (ν := (volume : Measure V)))
  refine ⟨fun i ↦ (Lp.multiplicationOperator ((ha i).toLp (a i))).comp
    (J.toContinuousLinearMap.comp (T i)), fun i f ↦ ?_⟩
  refine (Lp.multiplicationOperator_ae _ (J (T i f))).trans ?_
  have hJ : (J (T i f) : Ω × V → X) =ᵐ[ν.prod volume] (T i f) ∘ Prod.snd :=
    Lp.coeFn_compMeasurePreserving _ _
  filter_upwards [(ha i).coeFn_toLp, hJ] with z hz hj
  rw [hz, hj]
  rfl

variable (hB : ∀ i, MeasurableSet (B i))
  (hu : ∀ {n : ℕ} (b : Fin n → ι), Injective b → ∀ a : V → X, Integrable a →
    MemLp (𝓕⁻ a) (.ofReal p) volume →
    eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ ((B (b j)).indicator a) x))
      (.ofReal p) volume ≤ C * eLpNorm (𝓕⁻ a) (.ofReal p) volume)
  (hd : ∀ {n : ℕ} (b : Fin n → ι), Injective b → ∀ a : V → StrongDual ℂ X,
    Integrable a → Integrable (𝓕⁻ a) → MemLp (𝓕⁻ a) (.ofReal q) volume →
    eLpNorm (fun x ↦ steinhausMoment q (fun j ↦ 𝓕⁻ ((-B (b j)).indicator a) x))
      (.ofReal q) volume ≤ D * eLpNorm (𝓕⁻ a) (.ofReal q) volume)

variable [CompleteSpace X]

include hB hu in
private theorem exists_projections (i : ι) :
    ∃ T : Lp X (.ofReal p) (volume : Measure V) →L[ℂ] Lp X (.ofReal p) (volume : Measure V),
      ∀ a : V → X, Integrable a → ∀ ha : MemLp (𝓕⁻ a) (.ofReal p) volume,
        (T (ha.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ ((B i).indicator a) := by
  let m := (B i).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X)
  have he (a : V → X) : (fun ξ ↦ m ξ (a ξ)) = (B i).indicator a := by
    funext ξ
    by_cases h : ξ ∈ B i <;> simp [m, h]
  have hbound (a : V → X) (ha : Integrable a) (hap : MemLp (𝓕⁻ a) (.ofReal p) volume) :
      eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) (.ofReal p) volume ≤
        C * eLpNorm (𝓕⁻ a) (.ofReal p) volume := by
    rw [he]
    refine le_trans ?_ (hu (fun _ : Fin 1 ↦ i) (injective_of_subsingleton _) a ha hap)
    exact eLpNorm_le_eLpNorm_steinhausMoment (ENNReal.one_le_ofReal.mp Fact.out)
      (g := fun _ : Fin 1 ↦ 𝓕⁻ ((B i).indicator a)) (j := 0)
      (ha.indicator (hB i)).continuous_fourierInv.aestronglyMeasurable _
  obtain ⟨T, _, hT, _⟩ := exists_fourierMultiplier_extension ENNReal.ofReal_ne_top
    (m := m) (fun a ha _ ↦ by rw [he]; exact ha.indicator (hB i)) hbound
  exact ⟨T, fun a ha hap ↦ by simpa only [he] using hT a ha hap⟩

variable {U : ι → Lp X (.ofReal p) (volume : Measure V) →L[ℂ]
    Lp X (.ofReal p) (ν.prod (volume : Measure V))}
  (hU : ∀ i (a : fourierInvLpDomain V X (.ofReal p)),
    (U i (fourierInvLpDomain.toLp a) : Ω × V → X) =ᵐ[ν.prod volume]
      fun z ↦ (r i z.1 : ℂ) • 𝓕⁻ ((B i).indicator (a : V → X)) z.2)

omit [CompleteSpace X] in
include hU hB in
private theorem eNorm_partialSum (hr : IndependentPhases ν r)
    (a : fourierInvLpDomain V X (.ofReal p)) (s : Finset ι) {n : ℕ} (e : s ≃ Fin n) :
    ‖∑ i ∈ s, U i (fourierInvLpDomain.toLp a)‖ₑ =
      eLpNorm (fun x ↦ steinhausMoment p (fun j ↦
        𝓕⁻ ((B (e.symm j)).indicator (a : V → X)) x)) (.ofReal p) volume := by
  have := hr.independent.isProbabilityMeasure
  let F (i : ι) := 𝓕⁻ ((B i).indicator (a : V → X))
  have hm : AEStronglyMeasurable (fun z : Ω × V ↦ ∑ i ∈ s, (r i z.1 : ℂ) • F i z.2)
      (ν.prod volume) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (Circle.measurable_coe.comp (hr.measurable i)).aestronglyMeasurable.comp_fst.smul
        (((fourierInvLpDomain.integrable a).indicator (hB i)).continuous_fourierInv
          |>.aestronglyMeasurable.comp_snd)
  have he := (Lp.coeFn_finsetSum s (fun i ↦ U i (fourierInvLpDomain.toLp a))).trans
    (eventuallyEq_sum fun i _ ↦ hU i a)
  simp only [Finset.sum_fn] at he
  rw [Lp.eNorm_def, eLpNorm_congr_ae he, eLpNorm_prod_eq_eLpNorm_eLpNorm_left hm,
    ← eLpNorm_ofReal _ (.of_forall fun _ ↦ steinhausMoment_nonneg _)]
  refine eLpNorm_congr_ae (.of_forall fun x ↦ ?_)
  have hsum (ω : Ω) := s.sum_coe_sort (fun i ↦ (r i ω : ℂ) • F i x)
  simp_rw [← hsum]
  exact (hr.precomp (g := fun i : s ↦ i.val) Subtype.val_injective)
    |>.eLpNorm_sum_smul_eq_ofReal_steinhausMoment e (fun i ↦ F i x) p

include hU hu hB in
private theorem norm_partialSum_le (hr : IndependentPhases ν r) (s : Finset ι) :
    ‖∑ i ∈ s, U i‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg fun f ↦ ?_
  refine (fourierInvLpDomain.denseRange_toLp ENNReal.ofReal_ne_top).induction_on f
    (isClosed_le (ContinuousLinearMap.continuous _).norm
      (continuous_const.mul continuous_norm)) fun a ↦ ?_
  let e := s.equivFin
  have h := hu (fun j ↦ (e.symm j).val) (Subtype.val_injective.comp e.symm.injective)
    a (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a)
  rw [sum_apply, ← toReal_eNorm, eNorm_partialSum hB hU hr a s e,
    ← toReal_eNorm (fourierInvLpDomain.toLp a), Lp.eNorm_def,
    eLpNorm_congr_ae (fourierInvLpDomain.toLp_ae a)]
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (fourierInvLpDomain.memLp a).eLpNorm_ne_top) h

variable (hcover : ∀ᵐ ξ, ∃! i, ξ ∈ B i)
  (hfin : ∀ K : Set V, IsCompact K → 0 ∉ K → {i | (K ∩ B i).Nonempty}.Finite)

omit [CompleteSpace X] in
include hU in
private theorem partialSum_stabilizes (a : fourierInvLpDomain V X (.ofReal p))
    (s : Finset ι) (hs : ∀ ξ, (a : V → X) ξ ≠ 0 → ∀ i, ξ ∈ B i → i ∈ s) :
    ∀ᶠ t : Finset ι in atTop, (∑ i ∈ t, U i) (fourierInvLpDomain.toLp a) =
      ∑ i ∈ s, U i (fourierInvLpDomain.toLp a) := by
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [sum_apply]
  refine (Finset.sum_subset ht fun i _ hi ↦ ?_).symm
  have hz : (B i).indicator (a : V → X) = 0 := by
    funext ξ
    by_cases h : ξ ∈ B i
    · exact (indicator_of_mem h _).trans (not_ne_iff.mp fun hn ↦ hi (hs ξ hn i h))
    · exact indicator_of_notMem h _
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ((hU i a).trans ?_)
  filter_upwards with z
  simp [hz, Real.fourierInv_eq]

include hB hcover hd in
private theorem synthesis_le (hpq : p.HolderConjugate q)
    (a : fourierInvLpDomain V X (.ofReal p)) {n : ℕ} (b : Fin n → ι) (hb : Injective b)
    (hs : ∀ ξ, (a : V → X) ξ ≠ 0 → ∀ i, ξ ∈ B i → i ∈ range b)
    (hm : ∀ j, MemLp (𝓕⁻ ((B (b j)).indicator (a : V → X))) (.ofReal p) volume) :
    ‖fourierInvLpDomain.toLp a‖ₑ ≤ D * eLpNorm (fun x ↦ steinhausMoment p
      (fun j ↦ 𝓕⁻ ((B (b j)).indicator (a : V → X)) x)) (.ofReal p) volume := by
  let g (j : Fin n) := (B (b j)).indicator (a : V → X)
  have hg (j) : Integrable (g j) := (fourierInvLpDomain.integrable a).indicator (hB _)
  have he : (a : V → X) =ᵐ[volume] ∑ j, g j := by
    filter_upwards [hcover] with ξ hξ
    rw [Finset.sum_apply]
    by_cases hz : (a : V → X) ξ = 0
    · simp [g, indicator, hz]
    obtain ⟨i, hi, hi'⟩ := hξ
    obtain ⟨k, rfl⟩ := hs ξ hz i hi
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · exact (indicator_of_mem hi _).symm
    · exact fun j _ hj ↦ indicator_of_notMem (fun hj' ↦ hj (hb (hi' _ hj'))) _
  rw [Lp.eNorm_def, eLpNorm_congr_ae (fourierInvLpDomain.toLp_ae a),
    funext (Real.fourierInv_congr_ae he), Real.fourierInv_finsetSum _ (fun j _ ↦ hg j),
    Finset.sum_fn]
  exact eLpNorm_sum_fourierInv_le_of_dual_randomized_bound hpq (fun j ↦ hB (b j))
    (hd b hb) hg (fun j ↦ .of_forall fun _ h ↦ indicator_of_notMem h _) hm

include hB hU hu hd hcover hfin in
private theorem exists_limit [Nontrivial V] (hpq : p.HolderConjugate q)
    (hr : IndependentPhases ν r)
    (hm : ∀ i (a : fourierInvLpDomain V X (.ofReal p)),
      MemLp (𝓕⁻ ((B i).indicator (a : V → X))) (.ofReal p) volume) :
    ∃ R : Lp X (.ofReal p) (volume : Measure V) →L[ℂ]
        Lp X (.ofReal p) (ν.prod (volume : Measure V)),
      ∀ f, Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, U i) f) atTop (𝓝 (R f)) ∧
        ‖R f‖ₑ ≤ C * ‖f‖ₑ ∧ ‖f‖ₑ ≤ D * ‖R f‖ₑ := by
  classical
  have hDense := fourierInvLpDomain.dense_image_toLp_hasCompactSupport_zero_notMem_tsupport
    (V := V) (X := X) (ENNReal.one_lt_ofReal.mpr hpq.lt) ENNReal.ofReal_ne_top
  have hbound := norm_partialSum_le hB hu hU hr
  have hcore (a : fourierInvLpDomain V X (.ofReal p))
      (ha : HasCompactSupport (a : V → X) ∧ 0 ∉ tsupport (a : V → X)) :
      ∃ y, Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, U i) (fourierInvLpDomain.toLp a))
        atTop (𝓝 y) ∧ ‖fourierInvLpDomain.toLp a‖ₑ ≤ D * ‖y‖ₑ := by
    let H := hfin _ ha.1 ha.2
    let s := H.toFinset
    have hs (ξ) (hξ : (a : V → X) ξ ≠ 0) (i) (hi : ξ ∈ B i) : i ∈ s :=
      H.mem_toFinset.mpr ⟨ξ, subset_tsupport _ hξ, hi⟩
    refine ⟨_, tendsto_const_nhds.congr' (EventuallyEq.symm (partialSum_stabilizes hU a s hs)), ?_⟩
    let e := s.equivFin
    rw [eNorm_partialSum hB hU hr a s e]
    apply synthesis_le hB hd hcover hpq a (fun j ↦ (e.symm j).val)
      (Subtype.val_injective.comp e.symm.injective) _ (fun j ↦ hm _ a)
    exact fun ξ hξ i hi ↦ ⟨e ⟨i, hs ξ hξ i hi⟩, by simp⟩
  obtain ⟨R, hR⟩ := ContinuousLinearMap.exists_tendsto_apply_of_dense hDense
    (l := atTop) (.of_forall hbound) (by
      rintro _ ⟨a, ha, rfl⟩
      exact (hcore a ha).imp fun _ h ↦ h.1)
  refine ⟨R, fun f ↦ ⟨hR f, ?_, ?_⟩⟩
  · have h := le_of_tendsto (hR f).norm (.of_forall fun s ↦
      (∑ i ∈ s, U i).le_of_opNorm_le (hbound s) f)
    simpa only [ofReal_norm, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      using ENNReal.ofReal_le_ofReal h
  · refine closure_minimal ?_ (isClosed_le continuous_eNorm
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp R.continuous.eNorm)) (hDense f)
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨y, hy, hle⟩ := hcore a ha
    rw [tendsto_nhds_unique hy (hR _)] at hle
    exact hle

include hB hu hd hcover hfin in
/-- **Passage from finite upper estimates to randomized series.** For an a.e. partition
locally finite away from zero, the primal and reflected dual upper bounds on finite
families of bands give convergence and two-sided bounds on all Bochner inputs. -/
theorem of_dual_bounds [Nontrivial V] (hpq : p.HolderConjugate q)
    (hr : IndependentPhases ν r) :
    SharpLittlewoodPaleyEstimate X (.ofReal p) B ν r C D := by
  have := hr.independent.isProbabilityMeasure
  choose T hT using exists_projections hB hu
  obtain ⟨U, hU⟩ := exists_phase_maps hr T
  have he (i) (a : fourierInvLpDomain V X (.ofReal p)) :
      (T i (fourierInvLpDomain.toLp a) : V → X) =ᵐ[volume]
        𝓕⁻ ((B i).indicator (a : V → X)) := by
    rw [fourierInvLpDomain.toLp_def]
    exact hT i _ (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a)
  obtain ⟨R, hR⟩ := exists_limit hB hu hd (U := U) (fun i a ↦ by
    refine (hU i _).trans ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν)).ae (he i a)] with z hz
    exact congrArg ((r i z.1 : ℂ) • ·) hz) hcover hfin hpq hr
      (fun i a ↦ MemLp.ae_eq (he i a) (Lp.memLp _))
  refine ⟨hr, T, hT, R, fun f ↦ ⟨?_, (hR f).2⟩⟩
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (hR f).1).congr'
  filter_upwards with s
  rw [sum_apply]
  have hs := (Lp.coeFn_finsetSum s (fun i ↦ U i f)).trans (eventuallyEq_sum fun i _ ↦ hU i f)
  simp only [Finset.sum_fn] at hs
  exact eLpNorm_congr_ae (hs.sub .rfl)

end SharpLittlewoodPaleyEstimate

end TauCeti
