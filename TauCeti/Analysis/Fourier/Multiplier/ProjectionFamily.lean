/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
import TauCeti.Analysis.Fourier.Partition
import TauCeti.Analysis.Fourier.Multiplier.LowFrequency
import TauCeti.Analysis.Fourier.Multiplier.OperatorNorm

/-!
# Orthogonal projections from Fourier symbols

Full-core Fourier multiplier realizations inherit orthogonal idempotence from their
symbols, even when the symbol identities hold only almost everywhere. The proof uses
composition on the inverse Fourier core and its density at finite exponents. This gives
the algebraic projection identities needed for sharp frequency decompositions without
a uniform bound on the family or any particular geometry of its frequency sets.

For almost disjoint bands the individual multiplier bounds give a projection family.
If each compact frequency set avoiding zero is covered up to a null set by finitely many
bands, finite sums of ranges are dense for `1 < p < ∞`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1 and 5.3.
-/

public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

open fourierInvLpDomain

variable {V X ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Bounded full-core realizations of almost-everywhere orthogonal idempotent Fourier
symbols are orthogonal idempotents at every finite exponent `p ≥ 1`. The index type is
arbitrary, and no uniform bound on the realizations is required. -/
theorem orthogonalIdempotents_of_fourier [DecidableEq ι] (hp : p ≠ ∞)
    {m : ι → V → X →L[ℂ] X} (hm : ∀ i, IsFourierSymbol volume (m i))
    (hcomp : ∀ i j, ∀ᵐ ξ ∂volume,
      (m i ξ).comp (m j ξ) = if i = j then m i ξ else 0)
    (D : ι → Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V))
    (hD : ∀ i (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (D i (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m i ξ (a ξ))) :
    OrthogonalIdempotents D := by
  apply OrthogonalIdempotents.iff_mul_eq.mpr
  intro j k
  apply DFunLike.coe_injective
  refine (fourierInvLpDomain.denseRange_toLp (V := V) (X := X) hp).equalizer
    (D j * D k).continuous (if j = k then D j else 0).continuous ?_
  funext a
  have hint := (hm k).integrable_apply (integrable a)
  have hDjDk := (D j).comp_apply_of_fourier (D k) (hD k) (hD j)
    a (integrable a) (memLp a) hint
  rw [← fourierInvLpDomain.toLp_def a] at hDjDk
  have heq : (fun ξ ↦ m j ξ (m k ξ ((a : V → X) ξ))) =ᵐ[volume]
      if j = k then (fun ξ ↦ m j ξ ((a : V → X) ξ)) else 0 := by
    filter_upwards [hcomp j k] with ξ hξ
    have hid := congrArg (fun T : X →L[ℂ] X ↦ T ((a : V → X) ξ)) hξ
    split_ifs at * <;> simpa only [ContinuousLinearMap.comp_apply, zero_apply, Pi.zero_apply]
      using hid
  have hfourier := funext (Real.fourierInv_congr_ae heq)
  rw [hfourier] at hDjDk
  by_cases hjk : j = k
  · apply Lp.ext
    rw [ite_eq_left hjk] at hDjDk
    simpa only [Function.comp_apply, mul_apply_eq_comp, ite_eq_left hjk,
      fourierInvLpDomain.toLp_def] using
      hDjDk.trans (hD j a (integrable a) (memLp a)).symm
  · simp only [ite_eq_right hjk]
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hz : 𝓕⁻ (0 : V → X) = 0 := by
      ext x
      simp [Real.fourierInv_eq]
    simpa only [Function.comp_apply, mul_apply_eq_comp, ite_eq_right hjk, hz] using hDjDk

/-- Almost disjoint frequency projections with individual multiplier bounds give a
projection family with the same component bounds. -/
theorem exists_projectionFamily_of_fourierMultiplierBound_indicator (hp : p ≠ ∞)
    {S : ι → Set V} (hd : Pairwise (AEDisjoint volume on S)) {C : ι → ℝ≥0}
    (h : ∀ i, FourierMultiplierBound p
      ((S i).indicator fun _ ↦ ContinuousLinearMap.id ℂ X) (C i)) :
    ∃ D : ProjectionFamily ι ℂ (Lp X p (volume : Measure V)),
      (∀ i, ‖D.component i‖ ≤ C i) ∧
      ∀ i (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
        (D.component i (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ ((S i).indicator a) := by
  classical
  choose T hnorm hT _ using fun i ↦ (h i).exists_continuousLinearMap hp
  have horth : OrthogonalIdempotents T := by
    apply orthogonalIdempotents_of_fourier hp (fun i ↦ (h i).isFourierSymbol) _ T hT
    intro i j
    by_cases hij : i = j
    · subst j
      exact .of_forall fun ξ ↦ by by_cases hξ : ξ ∈ S i <;> simp [hξ]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hd hij).eq] with ξ hξ
    by_cases hi : ξ ∈ S i
    · have hj : ξ ∉ S j := fun hj ↦ hξ ⟨hi, hj⟩
      simp [hij, hj]
    · simp [hij, hi]
  refine ⟨⟨T, horth⟩, hnorm, fun i a ha hap ↦ ?_⟩
  refine (hT i a ha hap).trans (.of_forall (Real.fourierInv_congr_ae ?_))
  exact .of_forall fun ξ ↦ by by_cases hξ : ξ ∈ S i <;> simp [hξ]

/-- A Fourier projection family has dense finite sums of ranges if every compact set
away from zero is covered almost everywhere by finitely many of the almost disjoint bands. -/
theorem ProjectionFamily.dense_finiteSumsOfRanges_of_fourier [Nontrivial V]
    (D : ProjectionFamily ι ℂ (Lp X p (volume : Measure V))) (hp : 1 < p) (ht : p ≠ ∞)
    {S : ι → Set V} (hm : ∀ i, NullMeasurableSet (S i) volume)
    (hd : Pairwise (AEDisjoint volume on S))
    (hD : ∀ i (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (D.component i (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ ((S i).indicator a))
    (hcov : ∀ K : Set V, IsCompact K → 0 ∉ K →
      ∃ s : Finset ι, ∀ᵐ ξ, ξ ∈ K → ∃ i ∈ s, ξ ∈ S i) :
    Dense D.finiteSumsOfRanges := by
  refine (dense_image_toLp_hasCompactSupport_zero_notMem_tsupport hp ht).mono ?_
  rintro _ ⟨a, ⟨hc, h0⟩, rfl⟩
  obtain ⟨s, hs⟩ := hcov _ hc h0
  have hzero : ∀ᵐ ξ, ξ ∉ (⋃ i : s, S i) → (a : V → X) ξ = 0 := by
    filter_upwards [hs] with ξ hξ
    intro hn
    apply image_eq_zero_of_notMem_tsupport
    intro hk
    obtain ⟨i, hi, hmem⟩ := hξ hk
    exact hn (mem_iUnion.mpr ⟨⟨i, hi⟩, hmem⟩)
  have hf : (∑ i ∈ s, 𝓕⁻ ((S i).indicator (a : V → X))) = 𝓕⁻ (a : V → X) := by
    funext x
    rw [Finset.sum_apply, ← s.sum_coe_sort]
    exact (hasSum_fintype _).unique ((integrable a).hasSum_fourierInv_indicator
      (S := fun i : s ↦ S i) (fun i ↦ hm i) (hd.comp_of_injective Subtype.val_injective) hzero x)
  refine (D.mem_finiteSumsOfRanges_iff _).mpr ⟨s, toLp a, ?_⟩
  rw [D.partialSum_apply, toLp_def]
  apply Lp.ext
  refine (memLp a).coeFn_toLp.trans ?_
  symm
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  exact (eventuallyEq_sum fun i _ ↦ hD i a (integrable a) (memLp a)).trans hf.eventuallyEq

/-- A frequency projection fixes the range of every projection onto a smaller band,
even when the inclusion only holds almost everywhere. -/
theorem _root_.ContinuousLinearMap.apply_apply_eq_of_fourier_indicator
    (P Q : Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V))
    (ht : p ≠ ∞) {S T : Set V} (hT : NullMeasurableSet T volume) (hsub : T ≤ᵐ[volume] S)
    (hP : ∀ (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (P (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ (S.indicator a))
    (hQ : ∀ (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (Q (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ (T.indicator a))
    (x : Lp X p (volume : Measure V)) :
    P (Q x) = Q x := by
  refine (denseRange_toLp (V := V) (X := X) ht).induction_on x
    (isClosed_eq (P.continuous.comp Q.continuous) Q.continuous) fun a ↦ ?_
  rw [toLp_def]
  have happ (U : Set V) (f : V → X) :
      (fun ξ ↦ (U.indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) ξ) (f ξ)) = U.indicator f := by
    funext ξ
    by_cases hξ : ξ ∈ U <;> simp [hξ]
  have hcomp := P.comp_apply_of_fourier Q
    (m := T.indicator fun _ ↦ ContinuousLinearMap.id ℂ X)
    (n := S.indicator fun _ ↦ ContinuousLinearMap.id ℂ X)
    (by simpa only [happ] using hQ) (by simpa only [happ] using hP)
    a (integrable a) (memLp a) (by simpa only [happ] using (integrable a).indicator₀ hT)
  simp only [happ] at hcomp
  refine Lp.ext (hcomp.trans (.trans (.of_forall (Real.fourierInv_congr_ae ?_))
    (hQ a (integrable a) (memLp a)).symm))
  filter_upwards [hsub] with ξ hξ
  by_cases ht : ξ ∈ T
  · simp [ht, hξ ht]
  · simp [ht]

end TauCeti
