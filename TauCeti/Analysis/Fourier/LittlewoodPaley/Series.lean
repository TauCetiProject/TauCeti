/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.Duality.Weighted
public import TauCeti.Analysis.Fourier.Multiplier.Extension
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Multiplier.LowFrequency
import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.Analysis.Normed.Operator.Dense.Range
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Randomized

/-!
# Littlewood–Paley series on Bochner spaces

Let `mᵢ` be essentially bounded scalar cutoffs, locally finite away from zero, and let
`wᵢ` be essentially bounded companion weights with `∑ᵢ wᵢ mᵢ = 1` almost everywhere.
Finite upper estimates for the cutoffs on the inverse Fourier core and the reflected
weights on the dual core give a two-sided randomized series estimate.
For a measurable partition, take both families to be the band indicators.
The series converges over finite subsets in the product space, for every spatial input.
The two bounds may have different constants.

The partial sums stabilize on the dense set of inputs with compact frequency support
away from zero. On these inputs the lower bound is the finite synthesis estimate
of `eLpNorm_sum_fourierInv_smul_le_of_dual_randomized_bound`. Uniform boundedness extends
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
  {ν : Measure Ω} {r : ι → Ω → Circle} {m w : ι → V → ℂ}

/-- The Littlewood–Paley estimate with upper constant `C` and synthesis constant `D`.
The operators realize the scalar symbols on all integrable frequency data with inverse
transform in `Lᵖ`. Their randomized sum converges unconditionally in the joint `Lᵖ` space
to the value of a bounded linear operator. -/
structure LittlewoodPaleyEstimate (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ι → V → ℂ) (ν : Measure Ω)
    (r : ι → Ω → Circle) (C D : ℝ≥0∞) : Prop where
  /-- All partial sums use the same independent uniform phases. -/
  independentPhases : IndependentPhases ν r
  /-- Each symbol is measurable up to a null set and essentially bounded for Lebesgue measure. -/
  memLp_symbol : ∀ i, MemLp (m i) ∞ volume
  /-- The Fourier multipliers and their bounded randomized sum on the entire space. -/
  exists_operators :
    ∃ T : ι → Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V),
      (∀ i (a : V → X), Integrable a → ∀ ha : MemLp (𝓕⁻ a) p volume,
        (T i (ha.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m i ξ • a ξ)) ∧
      ∃ R : Lp X p (volume : Measure V) →L[ℂ] Lp X p (ν.prod (volume : Measure V)),
        ∀ f, Tendsto (fun s : Finset ι ↦ eLpNorm (fun z : Ω × V ↦
          (∑ i ∈ s, (r i z.1 : ℂ) • T i f z.2) - R f z) p (ν.prod volume)) atTop (𝓝 0) ∧
          ‖R f‖ₑ ≤ C * ‖f‖ₑ ∧ ‖f‖ₑ ≤ D * ‖R f‖ₑ

namespace LittlewoodPaleyEstimate

variable [CompleteSpace X]

/-- Enlarge the two constants independently, keeping the multipliers and sum operator. -/
theorem mono {p C D C' D' : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : LittlewoodPaleyEstimate X p m ν r C D) (hC : C ≤ C') (hD : D ≤ D') :
    LittlewoodPaleyEstimate X p m ν r C' D' := by
  obtain ⟨T, hT, R, hR⟩ := h.exists_operators
  refine ⟨h.independentPhases, h.memLp_symbol, T, hT, R, fun f ↦ ?_⟩
  obtain ⟨ht, hu, hl⟩ := hR f
  exact ⟨ht, hu.trans (mul_le_mul_left hC _), hl.trans (mul_le_mul_left hD _)⟩

variable {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {C D : ℝ≥0}

variable (hsym : ∀ i, MemLp (m i) ∞ volume) (hw : ∀ i, MemLp (w i) ∞ volume)
  (hu : ∀ {n : ℕ} (b : Fin n → ι), Injective b → ∀ a : V → X, Integrable a →
    MemLp (𝓕⁻ a) (.ofReal p) volume →
    eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ (fun ξ ↦ m (b j) ξ • a ξ) x))
      (.ofReal p) volume ≤ C * eLpNorm (𝓕⁻ a) (.ofReal p) volume)
  (hd : ∀ {n : ℕ} (b : Fin n → ι), Injective b → ∀ a : V → StrongDual ℂ X,
    Integrable a → Integrable (𝓕⁻ a) → MemLp (𝓕⁻ a) (.ofReal q) volume →
    eLpNorm (fun x ↦ steinhausMoment q (fun j ↦ 𝓕⁻ (fun ξ ↦ w (b j) (-ξ) • a ξ) x))
      (.ofReal q) volume ≤ D * eLpNorm (𝓕⁻ a) (.ofReal q) volume)

include hsym hu in
private theorem exists_multiplier (i : ι) :
    ∃ T : Lp X (.ofReal p) (volume : Measure V) →L[ℂ] Lp X (.ofReal p) (volume : Measure V),
      ∀ a : V → X, Integrable a → ∀ ha : MemLp (𝓕⁻ a) (.ofReal p) volume,
        (T (ha.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m i ξ • a ξ) := by
  have hbound (a : V → X) (ha : Integrable a) (hap : MemLp (𝓕⁻ a) (.ofReal p) volume) :
      eLpNorm (𝓕⁻ (fun ξ ↦ m i ξ • a ξ)) (.ofReal p) volume ≤
        C * eLpNorm (𝓕⁻ a) (.ofReal p) volume := by
    refine le_trans ?_ (hu (fun _ : Fin 1 ↦ i) (injective_of_subsingleton _) a ha hap)
    exact eLpNorm_le_eLpNorm_steinhausMoment (ENNReal.one_le_ofReal.mp Fact.out)
      (g := fun _ : Fin 1 ↦ 𝓕⁻ (fun ξ ↦ m i ξ • a ξ)) (j := 0)
      (ha.smul_of_top_right (hsym i)).continuous_fourierInv.aestronglyMeasurable _
  obtain ⟨T, _, hT, _⟩ := exists_fourierMultiplier_extension ENNReal.ofReal_ne_top
    (m := fun ξ ↦ m i ξ • ContinuousLinearMap.id ℂ X)
    (fun a ha _ ↦ ha.smul_of_top_right (hsym i)) hbound
  exact ⟨T, hT⟩

variable {U : ι → Lp X (.ofReal p) (volume : Measure V) →L[ℂ]
    Lp X (.ofReal p) (ν.prod (volume : Measure V))}
  (hU : ∀ i (a : fourierInvLpDomain V X (.ofReal p)),
    (U i (fourierInvLpDomain.toLp a) : Ω × V → X) =ᵐ[ν.prod volume]
      fun z ↦ (r i z.1 : ℂ) • 𝓕⁻ (fun ξ ↦ m i ξ • (a : V → X) ξ) z.2)

omit [CompleteSpace X] in
include hU in
private theorem eNorm_partialSum (hr : IndependentPhases ν r)
    (a : fourierInvLpDomain V X (.ofReal p)) (s : Finset ι) {n : ℕ} (e : s ≃ Fin n) :
    ‖∑ i ∈ s, U i (fourierInvLpDomain.toLp a)‖ₑ =
      eLpNorm (fun x ↦ steinhausMoment p (fun j ↦
        𝓕⁻ (fun ξ ↦ m (e.symm j) ξ • (a : V → X) ξ) x)) (.ofReal p) volume := by
  have := hr.independent.isProbabilityMeasure
  let F (i : ι) := 𝓕⁻ (fun ξ ↦ m i ξ • (a : V → X) ξ)
  have he := (Lp.coeFn_finsetSum s (fun i ↦ U i (fourierInvLpDomain.toLp a))).trans
    (eventuallyEq_sum fun i _ ↦ hU i a)
  simp only [Finset.sum_fn] at he
  have hm : AEStronglyMeasurable (fun z : Ω × V ↦ ∑ i ∈ s, (r i z.1 : ℂ) • F i z.2)
      (ν.prod volume) := (Lp.aestronglyMeasurable _).congr he
  rw [Lp.eNorm_def, eLpNorm_congr_ae he, eLpNorm_prod_eq_eLpNorm_eLpNorm_left hm,
    ← eLpNorm_ofReal _ (.of_forall fun _ ↦ steinhausMoment_nonneg _)]
  refine eLpNorm_congr_ae (.of_forall fun x ↦ ?_)
  have hsum (ω : Ω) := s.sum_coe_sort (fun i ↦ (r i ω : ℂ) • F i x)
  simp_rw [← hsum]
  exact (hr.precomp (g := fun i : s ↦ i.val) Subtype.val_injective)
    |>.eLpNorm_sum_smul_eq_ofReal_steinhausMoment e (fun i ↦ F i x) p

include hU hu in
private theorem norm_partialSum_le (hr : IndependentPhases ν r) (s : Finset ι) :
    ‖∑ i ∈ s, U i‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_of_denseRange _
    (fourierInvLpDomain.denseRange_toLp ENNReal.ofReal_ne_top) C.coe_nonneg fun a ↦ ?_
  rw [sum_apply]
  refine Lp.norm_le_mul_norm_of_eLpNorm_le .rfl (fourierInvLpDomain.toLp_ae a) ?_
  let e := s.equivFin
  rw [← Lp.eNorm_def, eNorm_partialSum hU hr a s e]
  exact hu (fun j ↦ (e.symm j).val) (Subtype.val_injective.comp e.symm.injective)
    a (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a)

variable (hcover : ∀ᵐ ξ, HasSum (fun i ↦ w i ξ * m i ξ) 1)
  (hfin : ∀ K : Set V, IsCompact K → 0 ∉ K → {i | ∃ ξ ∈ K, m i ξ ≠ 0}.Finite)

include hsym hw hcover hd in
private theorem synthesis_le (hpq : p.HolderConjugate q)
    (a : fourierInvLpDomain V X (.ofReal p)) {n : ℕ} (b : Fin n → ι) (hb : Injective b)
    (hs : ∀ ξ, (a : V → X) ξ ≠ 0 → ∀ i, m i ξ ≠ 0 → i ∈ range b)
    (hm : ∀ j, MemLp (𝓕⁻ (fun ξ ↦ m (b j) ξ • (a : V → X) ξ)) (.ofReal p) volume) :
    ‖fourierInvLpDomain.toLp a‖ₑ ≤ D * eLpNorm (fun x ↦ steinhausMoment p
      (fun j ↦ 𝓕⁻ (fun ξ ↦ m (b j) ξ • (a : V → X) ξ) x)) (.ofReal p) volume := by
  let g (j : Fin n) (ξ : V) := m (b j) ξ • (a : V → X) ξ
  have hg (j) : Integrable (g j) := (fourierInvLpDomain.integrable a).smul_of_top_right (hsym _)
  have hwg (j) : Integrable (fun ξ ↦ w (b j) ξ • g j ξ) := (hg j).smul_of_top_right (hw _)
  have he : (a : V → X) =ᵐ[volume] ∑ j, fun ξ ↦ w (b j) ξ • g j ξ := by
    filter_upwards [hcover] with ξ hξ
    rw [Finset.sum_apply]
    by_cases hz : (a : V → X) ξ = 0
    · simp [g, hz]
    have hsum : HasSum (fun j ↦ w (b j) ξ * m (b j) ξ) 1 :=
      (hb.hasSum_iff (f := fun i ↦ w i ξ * m i ξ) fun i hi ↦
        mul_eq_zero_of_right _ (not_ne_iff.mp (mt (hs ξ hz i) hi))).mpr hξ
    simp only [g, smul_smul, ← Finset.sum_smul, (hasSum_fintype _).unique hsum, one_smul]
  rw [Lp.eNorm_def, eLpNorm_congr_ae (fourierInvLpDomain.toLp_ae a),
    funext (Real.fourierInv_congr_ae he),
    Real.fourierInv_finsetSum _ (fun j _ ↦ hwg j), Finset.sum_fn]
  exact eLpNorm_sum_fourierInv_smul_le_of_dual_randomized_bound hpq (fun j ↦ hw (b j))
    (hd b hb) hg hm

include hsym hw hU hu hd hcover hfin in
private theorem exists_limit [Nontrivial V] (hpq : p.HolderConjugate q)
    (hr : IndependentPhases ν r)
    (hm : ∀ i (a : fourierInvLpDomain V X (.ofReal p)),
      MemLp (𝓕⁻ (fun ξ ↦ m i ξ • (a : V → X) ξ)) (.ofReal p) volume) :
    ∃ R : Lp X (.ofReal p) (volume : Measure V) →L[ℂ]
        Lp X (.ofReal p) (ν.prod (volume : Measure V)),
      ∀ f, Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, U i) f) atTop (𝓝 (R f)) ∧
        ‖R f‖ₑ ≤ C * ‖f‖ₑ ∧ ‖f‖ₑ ≤ D * ‖R f‖ₑ := by
  classical
  have hDense := fourierInvLpDomain.dense_image_toLp_hasCompactSupport_zero_notMem_tsupport
    (V := V) (X := X) (ENNReal.one_lt_ofReal.mpr hpq.lt) ENNReal.ofReal_ne_top
  have hbound := norm_partialSum_le hu hU hr
  have hcore (a : fourierInvLpDomain V X (.ofReal p))
      (ha : HasCompactSupport (a : V → X) ∧ 0 ∉ tsupport (a : V → X)) :
      ∃ y, Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, U i) (fourierInvLpDomain.toLp a))
        atTop (𝓝 y) ∧ ‖fourierInvLpDomain.toLp a‖ₑ ≤ D * ‖y‖ₑ := by
    let H := hfin _ ha.1 ha.2
    let s := H.toFinset
    have hs (ξ) (hξ : (a : V → X) ξ ≠ 0) (i) (hi : m i ξ ≠ 0) : i ∈ s :=
      H.mem_toFinset.mpr ⟨ξ, subset_tsupport _ hξ, hi⟩
    have hzero (i : ι) (hi : i ∉ s) : U i (fourierInvLpDomain.toLp a) = 0 := by
      have hz : (fun ξ ↦ m i ξ • (a : V → X) ξ) = 0 := by
        funext ξ
        by_cases hξ : (a : V → X) ξ = 0
        · simp [hξ]
        · simp [not_ne_iff.mp (mt (hs ξ hξ i) hi)]
      refine Lp.eq_zero_iff_ae_eq_zero.mpr ((hU i a).trans ?_)
      filter_upwards with z
      simp [hz, Real.fourierInv_eq]
    refine ⟨∑ i ∈ s, U i (fourierInvLpDomain.toLp a), ?_, ?_⟩
    · simp only [sum_apply]
      exact hasSum_sum_of_ne_finset_zero (L := .unconditional _) hzero
    let e := s.equivFin
    rw [eNorm_partialSum hU hr a s e]
    apply synthesis_le hsym hw hd hcover hpq a (fun j ↦ (e.symm j).val)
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

include hsym hw hu hd hcover hfin in
/-- **Passage from finite upper estimates to randomized series.** Suppose the cutoffs
`m i` are locally finite away from zero and their products with companion weights `w i`
sum to one almost everywhere. Finite upper bounds for `m` and the reflected dual weights
give convergence and two-sided bounds on all Bochner inputs. -/
theorem of_dual_bounds [Nontrivial V] (hpq : p.HolderConjugate q)
    (hr : IndependentPhases ν r) :
    LittlewoodPaleyEstimate X (.ofReal p) m ν r C D := by
  have := hr.independent.isProbabilityMeasure
  choose T hT using exists_multiplier hsym hu
  obtain ⟨U, hU⟩ := exists_continuousLinearMap_apply_ae_eq_phase_smul (μ := ν) hr.measurable T
  have he (i) (a : fourierInvLpDomain V X (.ofReal p)) :
      (T i (fourierInvLpDomain.toLp a) : V → X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ m i ξ • (a : V → X) ξ) := by
    rw [fourierInvLpDomain.toLp_def]
    exact hT i _ (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a)
  obtain ⟨R, hR⟩ := exists_limit hsym hw hu hd (U := U) (fun i a ↦ by
    refine (hU i _).trans ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν)).ae (he i a)] with z hz
    exact congrArg ((r i z.1 : ℂ) • ·) hz) hcover hfin hpq hr
      (fun i a ↦ MemLp.ae_eq (he i a) (Lp.memLp _))
  refine ⟨hr, hsym, T, hT, R, fun f ↦ ⟨?_, (hR f).2⟩⟩
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (hR f).1).congr'
  filter_upwards with s
  rw [sum_apply]
  have hs := (Lp.coeFn_finsetSum s (fun i ↦ U i f)).trans (eventuallyEq_sum fun i _ ↦ hU i f)
  simp only [Finset.sum_fn] at hs
  exact eLpNorm_congr_ae (hs.sub .rfl)

/-- **Sharp frequency projections.** For a null-measurable partition locally finite
away from zero, the band indicators serve as their own companion weights. The two
finite estimates therefore give the full series estimate. -/
theorem of_indicator [Nontrivial V] {B : ι → Set V}
    (hB : ∀ i, NullMeasurableSet (B i) volume)
    (hu : ∀ {n : ℕ} (b : Fin n → ι), Injective b → ∀ a : V → X, Integrable a →
      MemLp (𝓕⁻ a) (.ofReal p) volume →
      eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ ((B (b j)).indicator a) x))
        (.ofReal p) volume ≤ C * eLpNorm (𝓕⁻ a) (.ofReal p) volume)
    (hd : ∀ {n : ℕ} (b : Fin n → ι), Injective b → ∀ a : V → StrongDual ℂ X,
      Integrable a → Integrable (𝓕⁻ a) → MemLp (𝓕⁻ a) (.ofReal q) volume →
      eLpNorm (fun x ↦ steinhausMoment q (fun j ↦ 𝓕⁻ ((-B (b j)).indicator a) x))
        (.ofReal q) volume ≤ D * eLpNorm (𝓕⁻ a) (.ofReal q) volume)
    (hcover : ∀ᵐ ξ, ∃! i, ξ ∈ B i)
    (hfin : ∀ K : Set V, IsCompact K → 0 ∉ K → {i | (K ∩ B i).Nonempty}.Finite)
    (hpq : p.HolderConjugate q) (hr : IndependentPhases ν r) :
    LittlewoodPaleyEstimate X (.ofReal p) (fun i ↦ (B i).indicator (fun _ ↦ 1)) ν r C D := by
  have hm (i) := (memLp_top_const (μ := (volume : Measure V)) (1 : ℂ)).indicator (hB i)
  refine of_dual_bounds hm hm ?_ ?_ ?_ ?_ hpq hr
  · intro n b hb a ha hap
    simp only [← indicator_smul_left, one_smul]
    exact hu b hb a ha hap
  · intro n b hb a ha hai haq
    have he (i) : (fun ξ ↦ (B i).indicator (fun _ ↦ (1 : ℂ)) (-ξ) • a ξ) =
        (-B i).indicator a := by
      funext ξ
      by_cases h : -ξ ∈ B i
      · rw [indicator_of_mem h, indicator_of_mem (Set.mem_neg.mpr h), one_smul]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt Set.mem_neg.mp h)]
        exact zero_smul ℂ (a ξ)
    simp_rw [he]
    exact hd b hb a ha hai haq
  · filter_upwards [hcover] with ξ hξ
    obtain ⟨i, hi, huniq⟩ := hξ
    simpa only [indicator_of_mem hi, one_mul] using
      hasSum_single (f := fun j ↦ (B j).indicator (fun _ ↦ (1 : ℂ)) ξ *
        (B j).indicator (fun _ ↦ (1 : ℂ)) ξ) i (fun j hj ↦ by
          simp [indicator_of_notMem (mt (huniq j) hj)]) (L := .unconditional _)
  · intro K hK h0
    refine (hfin K hK h0).subset ?_
    rintro i ⟨ξ, hξ, hi⟩
    exact ⟨ξ, hξ, mem_of_indicator_ne_zero hi⟩

end LittlewoodPaleyEstimate

end TauCeti
