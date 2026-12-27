/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
import TauCeti.Analysis.Fourier.Multiplier.LowFrequency
import TauCeti.Analysis.Fourier.Partition

/-!
# Orthogonal projections from Fourier symbols

Full-core Fourier multiplier realizations inherit orthogonal idempotence from their
symbols, even when the symbol identities hold only almost everywhere. The proof uses
composition on the inverse Fourier core and its density at finite exponents. This gives
the algebraic projection identities needed for sharp frequency decompositions without
a uniform bound on the family or any particular geometry of its frequency sets.
For almost disjoint bands covering compact sets away from zero up to null sets with finitely
many members, finite sums of ranges are dense at finite exponents above one.
Bounds for the individual indicator multipliers therefore give a dense projection family.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1 and 5.3.
-/

public noncomputable section

open MeasureTheory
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

open Set Function in
/-- Density of finite sums of frequency projections for an almost disjoint cover that
admits finite subcovers almost everywhere on compact sets away from zero. -/
theorem ProjectionFamily.dense_finiteSumsOfRanges_of_fourier_indicator
    [Nontrivial V] (D : ProjectionFamily ι ℂ (Lp X p (volume : Measure V)))
    (hp : 1 < p) (ht : p ≠ ∞)
    {S : ι → Set V} (hm : ∀ i, NullMeasurableSet (S i) volume)
    (hd : Pairwise (AEDisjoint volume on S))
    (hc : ∀ K : Set V, IsCompact K → 0 ∉ K →
      ∃ s : Finset ι, ∀ᵐ ξ, ξ ∈ K → ξ ∈ ⋃ i ∈ s, S i)
    (hD : ∀ i (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (D.component i (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ ((S i).indicator a)) :
    Dense D.finiteSumsOfRanges := by
  refine (dense_image_toLp_hasCompactSupport_zero_notMem_tsupport hp ht).mono ?_
  rintro _ ⟨a, ⟨ha, ha0⟩, rfl⟩
  obtain ⟨s, hs⟩ := hc _ ha ha0
  have hcov : ∀ᵐ ξ, ξ ∉ (⋃ i : s, S i) → (a : V → X) ξ = 0 := by
    filter_upwards [hs] with ξ hξ h
    rw [iUnion_subtype (· ∈ s) fun i ↦ S i] at h
    exact image_eq_zero_of_notMem_tsupport (mt hξ h)
  refine (D.mem_finiteSumsOfRanges_iff _).mpr ⟨s, toLp a, ?_⟩
  rw [D.partialSum_apply]
  apply Lp.ext
  refine (toLp_ae a).trans ?_
  rw [toLp_def]
  refine Filter.EventuallyEq.trans ?_ ((Lp.coeFn_finsetSum s _).trans
    (eventuallyEq_sum fun i _ ↦ hD i a (integrable a) (memLp a))).symm
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Finset.sum_apply, ← Finset.sum_coe_sort]
  exact ((integrable a).hasSum_fourierInv_indicator (S := fun i : s ↦ S i)
    (fun i ↦ hm i) (fun _ _ h ↦ hd (Subtype.val_injective.ne h)) hcov x).unique
      (hasSum_fintype _)

open Set Function in
/-- Indicator multipliers of almost disjoint frequency sets give a projection family
with the prescribed component bounds. Finite covers of compact sets away from zero
up to null sets ensure density of the finite sums of ranges. -/
theorem exists_projectionFamily_of_fourierMultiplierBound_indicator [Nontrivial V]
    {C : ι → ℝ≥0} (hp : 1 < p) (ht : p ≠ ∞)
    {S : ι → Set V} (hm : ∀ i, NullMeasurableSet (S i) volume)
    (hd : Pairwise (AEDisjoint volume on S))
    (hc : ∀ K : Set V, IsCompact K → 0 ∉ K →
      ∃ s : Finset ι, ∀ᵐ ξ, ξ ∈ K → ξ ∈ ⋃ i ∈ s, S i)
    (hb : ∀ i, FourierMultiplierBound p
      ((S i).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X)) (C i)) :
    ∃ D : ProjectionFamily ι ℂ (Lp X p (volume : Measure V)),
      (∀ i, ‖D.component i‖ ≤ C i) ∧ Dense D.finiteSumsOfRanges ∧
      ∀ i (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
        (D.component i (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ ((S i).indicator a) := by
  classical
  have he (i) := exists_fourierMultiplier_extension ht
    (fun _ ha _ ↦ (hb i).isFourierSymbol.integrable_apply ha)
    (fun _ ha hap ↦ ((hb i).memLp_and_eLpNorm_le ha hap).2)
  choose P hPnorm hP _ using he
  have ho : OrthogonalIdempotents P := by
    refine orthogonalIdempotents_of_fourier ht (fun i ↦ (hb i).isFourierSymbol) ?_ P hP
    intro i j
    by_cases hij : i = j
    · subst j
      filter_upwards with ξ
      by_cases hx : ξ ∈ S i <;> simp [hx]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hd hij).eq] with ξ hξ
    by_cases hx : ξ ∈ S i
    · have hy : ξ ∉ S j := fun hy ↦ hξ ⟨hx, hy⟩
      simp [hij, hy]
    · simp [hij, hx]
  let D : ProjectionFamily ι ℂ (Lp X p (volume : Measure V)) := ⟨P, ho⟩
  have hD (i) (a : V → X) (ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume) :
      (D.component i (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ ((S i).indicator a) := by
    have heq : (fun ξ ↦ (S i).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) ξ (a ξ)) =
        (S i).indicator a := by
      funext ξ
      by_cases hx : ξ ∈ S i <;> simp [hx]
    rw [← heq]
    exact hP i a ha hap
  exact ⟨D, hPnorm, D.dense_finiteSumsOfRanges_of_fourier_indicator hp ht hm hd hc hD, hD⟩

end TauCeti
