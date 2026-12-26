/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import TauCeti.Probability.RandomMeasure.Palm
import TauCeti.MeasureTheory.Function.Floor

/-!
# Window form of reduced Palm kernels

Let `N : Ω → PointMeasure S` be a point process on a standard Borel space and let
`Q : Kernel S (PointMeasure S)` be a kernel into point measures whose image in measures is a
reduced Palm kernel of `N`. Then for a measurable set `A` and measurable windows `Bⱼ`, disjoint or
not, the expected sum over the points `x ∈ A` of `N` of the factorial count moment
`∏ⱼ (N(Bⱼ) - 1_{Bⱼ}(x))^{(nⱼ)}` of `N` with the point `x` removed equals
`∫_A ∫ ∏ⱼ ξ(Bⱼ)^{(nⱼ)} Q(x, dξ) intensity(dx)`
(`MeasureTheory.Measure.IsReducedPalmKernel.lintegral_factorialCountMoment`).

This is the defining identity of a reduced Palm kernel tested against the functions
`g(x, μ) = 1_A(x) ∏ⱼ μ(Bⱼ)^{(nⱼ)}`. On a standard Borel space, removing a point `x` of `N`
subtracts `1_{Bⱼ}(x)` from each count for `N`-almost every `x`
(`MeasureTheory.Measure.IsIntegerValued.ae_sub_dirac_apply`). The identity expresses the
factorial count moments of the reduced Palm distributions through the process itself; these are
the quantities to compare with the factorial count moments of a candidate process when
identifying reduced Palm distributions.

## Main results

* `MeasureTheory.Measure.IsReducedPalmKernel.lintegral_factorialCountMoment`: the window form of
  the Campbell–Little–Mecke formula for a reduced Palm kernel.

## References

* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, 2024, Definition 3.1.13.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  (4.6)–(4.7) for factorial count moments.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function TauCeti
open scoped ENNReal Finset

namespace MeasureTheory.Measure

variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  [StandardBorelSpace S] {P : Measure Ω} {N : Ω → PointMeasure S}
  {Q : Kernel S (PointMeasure S)} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Window form of reduced Palm kernels.** Let `Q` be a kernel into point measures whose image
in measures is a reduced Palm kernel of the point process `N` on a standard Borel space. For a
measurable set `A`, measurable windows `B j` and an assignment `c` of indices to windows, with
`nⱼ = #{i | c i = j}`,
`𝔼 ∫_A ∏ⱼ (N(Bⱼ) - 1_{Bⱼ}(x))^{(nⱼ)} N(dx) = ∫_A ∫ ∏ⱼ ξ(Bⱼ)^{(nⱼ)} Q(x, dξ) intensity(dx)`,
where `N(Bⱼ) - 1_{Bⱼ}(x)` is the count of `Bⱼ` once the point `x` is removed. The windows need
not be disjoint. Infinite counts are read as `0`, as in
`TauCeti.PointMeasure.factorialCountMoment`; on relatively compact windows every count is
finite. -/
theorem IsReducedPalmKernel.lintegral_factorialCountMoment
    (hQ : IsReducedPalmKernel P (fun ω ↦ (N ω : Measure S)) (Q.map PointMeasure.toMeasure))
    {A : Set S} (hA : MeasurableSet A) {B : κ → Set S} (hB : ∀ j, MeasurableSet (B j))
    (c : ι → κ) :
    ∫⁻ ω, ∫⁻ x in A, ∏ j, ((((N ω).count (B j) - (B j).indicator 1 x).toNat.descFactorial
        #{i | c i = j} : ℕ) : ℝ≥0∞) ∂(N ω : Measure S) ∂P =
      ∫⁻ x in A, ∫⁻ ξ, ξ.factorialCountMoment B c ∂Q x ∂intensity P fun ω ↦ (N ω : Measure S) := by
  -- The factorial count moment `∏ⱼ ⌊μ(Bⱼ)⌋ₑ^{(nⱼ)}` as a measurable function of a measure `μ`.
  set F : Measure S → ℝ≥0∞ := fun μ ↦
    ∏ j, ((⌊μ (B j)⌋ₑ.toNat.descFactorial #{i | c i = j} : ℕ) : ℝ≥0∞)
  have hF : Measurable F := Finset.measurable_prod _ fun j _ ↦
    (Measurable.of_discrete (f := fun a : ℕ∞ ↦
      ((a.toNat.descFactorial #{i | c i = j} : ℕ) : ℝ≥0∞))).comp
      (ENat.measurable_floor.comp (measurable_coe (hB j)))
  have hg : Measurable (uncurry fun x μ ↦ A.indicator (fun _ ↦ F μ) x) :=
    (hF.comp measurable_snd).indicator (measurable_fst hA)
  -- Left side: removing the point `x` lowers each count by `1_{Bⱼ}(x)`, for `N ω`-a.e. `x`.
  have hL (ω : Ω) : ∫⁻ x, A.indicator (fun _ ↦ F ((N ω : Measure S) - dirac x)) x
      ∂(N ω : Measure S) = ∫⁻ x in A, ∏ j, ((((N ω).count (B j) -
        (B j).indicator 1 x).toNat.descFactorial #{i | c i = j} : ℕ) : ℝ≥0∞)
      ∂(N ω : Measure S) := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun j ↦ (N ω).isIntegerValued.ae_sub_dirac_apply (hB j)]
      with x hx
    by_cases hxA : x ∈ A
    · simp only [indicator_of_mem hxA, F]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hind : (B j).indicator (1 : S → ℝ≥0∞) x =
          (((B j).indicator (1 : S → ℕ∞) x : ℕ∞) : ℝ≥0∞) := by
        by_cases hxB : x ∈ B j <;> simp [hxB]
      rw [hx j, ← PointMeasure.coe_count, hind, ← ENat.toENNReal_sub, ENat.floor_natCast]
    · simp [indicator_of_notMem hxA]
  -- Right side: integrating against the image of `Q` integrates the counts of point measures.
  have hR (x : S) : ∫⁻ μ, A.indicator (fun _ ↦ F μ) x ∂(Q.map PointMeasure.toMeasure) x =
      A.indicator (fun x ↦ ∫⁻ ξ, ξ.factorialCountMoment B c ∂Q x) x := by
    by_cases hxA : x ∈ A
    · simp only [indicator_of_mem hxA]
      rw [Kernel.lintegral_map _ PointMeasure.measurable_toMeasure _ hF]
      simp only [F, PointMeasure.factorialCountMoment_def, PointMeasure.count_def]
    · simp [indicator_of_notMem hxA]
  have h := (isReducedPalmKernel_iff.1 hQ).2 _ hg
  simp_rw [hL, hR] at h
  rwa [lintegral_indicator hA] at h

end MeasureTheory.Measure
