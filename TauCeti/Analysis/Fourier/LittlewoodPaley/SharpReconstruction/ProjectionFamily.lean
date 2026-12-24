/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.SharpReconstruction
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic

/-!
# Sharp dyadic shells as a projection family

The sharp cubic frequency shells give pairwise annihilating projections on Banach-valued
`Lᵖ` whenever the line Hilbert transform is bounded. For `1 < p < ∞` in positive dimension,
their finite sums of ranges are dense. This makes the sharp homogeneous decomposition
available to the abstract theory of projection families: two-sided finite randomized
estimates then imply unconditional convergence, and the Bochner series theorem applies
to randomizations of the components.

The algebraic projection identities hold for every bounded realization of the shell
symbols on the full inverse Fourier core. Density follows from reconstruction with
independent lower and upper cutoffs; no unconditional estimate is presumed here.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1, 5.3 and 5.5.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

open fourierInvLpDomain

variable {d X : Type*} [Fintype d]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

variable [CompleteSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Any bounded full-core realizations of the sharp shell symbols are orthogonal
idempotents. No uniform bound on the realizations or Hilbert-transform hypothesis is
needed for this algebraic identity. -/
theorem orthogonalIdempotents_of_dyadicFrequencyShell (hp : p ≠ ∞)
    (D : ℤ → Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
      Lp X p (volume : Measure (EuclideanSpace ℝ d)))
    (hD : ∀ k (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) p volume),
      (D k (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X k ξ (a ξ))) :
    OrthogonalIdempotents D := by
  classical
  apply OrthogonalIdempotents.iff_mul_eq.mpr
  intro j k
  apply DFunLike.coe_injective
  refine (fourierInvLpDomain.denseRange_toLp (V := EuclideanSpace ℝ d) (X := X) hp).equalizer
    (D j * D k).continuous (if j = k then D j else 0).continuous ?_
  funext a
  have hcube (r : ℤ) : IsFourierSymbol (volume : Measure (EuclideanSpace ℝ d))
      (dyadicFrequencyCubeProjectionSymbol X r) :=
    (isFourierSymbol_rectangleProjectionSymbol _ _).congr
      (dyadicFrequencyCubeProjectionSymbol_ae_eq_rectangleProjectionSymbol r).symm
  have hsymbol : IsFourierSymbol (volume : Measure (EuclideanSpace ℝ d))
      (dyadicFrequencyShellProjectionSymbol X k) := by
    rw [dyadicFrequencyShellProjectionSymbol_eq_sub]
    exact (hcube (k + 1)).sub (hcube k)
  have hint := hsymbol.integrable_apply (integrable a)
  have hcomp := (D j).comp_apply_of_fourier (D k) (hD k) (hD j)
    a (integrable a) (memLp a) hint
  rw [← fourierInvLpDomain.toLp_def a] at hcomp
  have heq : (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X j ξ
      (dyadicFrequencyShellProjectionSymbol X k ξ ((a : EuclideanSpace ℝ d → X) ξ))) =
      if j = k then (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X j ξ
        ((a : EuclideanSpace ℝ d → X) ξ)) else 0 := by
    ext ξ
    have hid := congrArg (fun T : X →L[ℂ] X ↦ T ((a : EuclideanSpace ℝ d → X) ξ))
      (dyadicFrequencyShellProjectionSymbol_comp (X := X) j k ξ)
    split_ifs at * <;> simpa only [ContinuousLinearMap.comp_apply, zero_apply, Pi.zero_apply]
      using hid
  rw [heq] at hcomp
  by_cases hjk : j = k
  · apply Lp.ext
    rw [ite_eq_left hjk] at hcomp
    simpa only [Function.comp_apply, mul_apply_eq_comp, ite_eq_left hjk,
      fourierInvLpDomain.toLp_def] using
      hcomp.trans (hD j a (integrable a) (memLp a)).symm
  · simp only [ite_eq_right hjk]
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hz : 𝓕⁻ (0 : EuclideanSpace ℝ d → X) = 0 := by
      ext x
      simp [Real.fourierInv_eq]
    simpa only [Function.comp_apply, mul_apply_eq_comp, ite_eq_right hjk, hz] using hcomp

/-- A line Hilbert multiplier bound yields a sharp homogeneous shell projection family
with dense finite sums of ranges. Each component has norm at most `2 C^d` and acts by
the prescribed half-open shell symbol on every integrable frequency datum in the core. -/
theorem exists_dyadicFrequencyShellProjectionFamily [Nonempty d] {C : ℝ≥0}
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ D : ProjectionFamily ℤ ℂ (Lp X p (volume : Measure (EuclideanSpace ℝ d))),
      (∀ k, ‖D.component k‖ ≤ 2 * C ^ Fintype.card d) ∧
      (∀ k (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
        (hap : MemLp (𝓕⁻ a) p volume),
        (D.component k (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X) =ᵐ[volume]
          𝓕⁻ (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X k ξ (a ξ))) ∧
      Dense D.finiteSumsOfRanges := by
  obtain ⟨P, hnorm, hP, hlim⟩ :=
    exists_homogeneous_sharp_dyadic_reconstruction (d := d) h hp hp_top
  let D : ProjectionFamily ℤ ℂ (Lp X p (volume : Measure (EuclideanSpace ℝ d))) :=
    ⟨P, orthogonalIdempotents_of_dyadicFrequencyShell hp_top P hP⟩
  refine ⟨D, hnorm, hP, fun f ↦ ?_⟩
  apply mem_closure_of_tendsto (hlim f)
  exact .of_forall fun mn ↦ (D.mem_finiteSumsOfRanges_iff _).mpr
    ⟨Finset.Ico mn.1 mn.2, f, (D.partialSum_apply _ f).symm⟩

end TauCeti
