/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.SharpReconstruction.ProjectionFamily
import TauCeti.Analysis.Fourier.Multiplier.ProjectionFamily

/-!
# Sharp Whitney cube projections on Bochner spaces

A bound for the line Hilbert transform gives a projection family indexed by scale
and noncentral Whitney shape. The half-open cubes are disjoint even across scales.
Summing the projections at a fixed scale gives the sharp shell projection. In positive
dimension and for `1 < p < ∞`, the finite sums of cube ranges are therefore dense.
This supplies the reconstruction step for
Littlewood–Paley estimates with a separate random phase on every cube.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1 and 5.5.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

variable {d X : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

/-- At each scale the sum over all Whitney shapes is the sharp shell projection.
The identity holds on the entire Bochner space for any bounded realizations of
the indicated frequency cutoffs. -/
theorem sum_dyadicWhitney_eq_dyadicFrequencyShell (hp : p ≠ ∞) (k : ℤ)
    (P : ↥(dyadicWhitneyShapes (ι := d)) → Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
      Lp X p (volume : Measure (EuclideanSpace ℝ d)))
    (Q : Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
      Lp X p (volume : Measure (EuclideanSpace ℝ d)))
    (hP : ∀ s (a : EuclideanSpace ℝ d → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      ⇑(P s (hap.toLp (𝓕⁻ a))) =ᵐ[volume]
        𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube k (dyadicWhitneyPosition s)).indicator a))
    (hQ : ∀ (a : EuclideanSpace ℝ d → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      ⇑(Q (hap.toLp (𝓕⁻ a))) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X k ξ (a ξ)))
    (f : Lp X p (volume : Measure (EuclideanSpace ℝ d))) :
    ∑ s, P s f = Q f := by
  let A (s : ↥(dyadicWhitneyShapes (ι := d))) : Set (EuclideanSpace ℝ d) :=
    WithLp.ofLp ⁻¹' dyadicCube k (dyadicWhitneyPosition s)
  have hd : Pairwise (Function.onFun Disjoint A) := fun _ _ h ↦
    Disjoint.preimage _ (disjoint_dyadicCube.mpr
      (dyadicWhitneyPosition_injective.ne (Subtype.val_injective.ne h)))
  refine sum_eq_of_fourier_indicator_biUnion hp Finset.univ (S := A) ?_
    (fun _ _ _ _ h ↦ hd.aedisjoint h) P Q (fun s _ ↦ hP s) ?_ f
  · exact fun _ _ ↦ ((measurableSet_dyadicCube _ _).preimage
      (PiLp.continuous_ofLp 2 _).measurable).nullMeasurableSet
  · simpa only [dyadicFrequencyShellProjectionSymbol_apply_eq_indicator,
      dyadicFrequencyShell_eq_biUnion, preimage_iUnion, Finset.mem_univ, iUnion_true,
      iUnion_subtype, A] using hQ

/-- In positive dimension and for `1 < p < ∞`, the sharp Whitney cubes give orthogonal
idempotents with dense finite sums of ranges. Each projection has norm at most the dimension-th
power of the line Hilbert bound and acts on the full inverse Fourier core. -/
theorem exists_dyadicWhitneyProjectionFamily [Nonempty d]
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 < p) (ht : p ≠ ∞) :
    ∃ D : ProjectionFamily (ℤ × ↥(dyadicWhitneyShapes (ι := d))) ℂ
        (Lp X p (volume : Measure (EuclideanSpace ℝ d))),
      (∀ i, ‖D.component i‖ ≤ C ^ Fintype.card d) ∧
      (∀ i (a : EuclideanSpace ℝ d → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
        ⇑(D.component i (hap.toLp (𝓕⁻ a))) =ᵐ[volume]
          𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube i.1 (dyadicWhitneyPosition i.2.val)).indicator a)) ∧
      Dense D.finiteSumsOfRanges := by
  classical
  let I := ℤ × ↥(dyadicWhitneyShapes (ι := d))
  let A (i : I) : Set (EuclideanSpace ℝ d) :=
    WithLp.ofLp ⁻¹' dyadicCube i.1 (dyadicWhitneyPosition i.2.val)
  have hdis : Pairwise (Function.onFun Disjoint A) := fun _ _ h ↦
    Disjoint.preimage _ (pairwise_disjoint_dyadicWhitney h)
  obtain ⟨D, hnorm, hD⟩ := exists_projectionFamily_of_fourierMultiplierBound_indicator
    (C := fun _ ↦ C ^ Fintype.card d) ht hdis.aedisjoint
    (fun i ↦ h.dyadicCube_of_hilbert hp.le i.1 (dyadicWhitneyPosition i.2.val))
  refine ⟨D, ?_, hD, ?_⟩
  · simpa only [NNReal.coe_pow] using hnorm
  obtain ⟨Q, -, hQ, hd⟩ := exists_dyadicFrequencyShellProjectionFamily (d := d) h hp ht
  apply hd.mono
  intro x hx
  obtain ⟨t, f, rfl⟩ := (Q.mem_finiteSumsOfRanges_iff x).mp hx
  refine (D.mem_finiteSumsOfRanges_iff _).mpr ⟨t ×ˢ Finset.univ, f, ?_⟩
  rw [D.partialSum_apply, Q.partialSum_apply, Finset.sum_product]
  exact Finset.sum_congr rfl fun k _ ↦ (sum_dyadicWhitney_eq_dyadicFrequencyShell ht k
    (fun s ↦ D.component (k, s)) (Q.component k) (fun s ↦ hD (k, s)) (hQ k) f).symm

end TauCeti
