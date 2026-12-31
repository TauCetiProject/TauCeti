/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.SharpReconstruction.ProjectionFamily
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Analysis.Fourier.Multiplier.ProjectionFamily
import TauCeti.Analysis.Fourier.Multiplier.Whitney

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

open MeasureTheory Set Filter
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

variable {d X : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

/-- Bounded realizations of the Whitney cube cutoffs on the full inverse Fourier core
are orthogonal idempotents at every finite exponent `p ≥ 1`. No Hilbert bound is needed. -/
theorem orthogonalIdempotents_of_dyadicWhitney (hp : p ≠ ∞)
    (D : ℤ × ↥(dyadicWhitneyShapes (ι := d)) → Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
      Lp X p (volume : Measure (EuclideanSpace ℝ d)))
    (hD : ∀ i (a : EuclideanSpace ℝ d → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      ⇑(D i (hap.toLp (𝓕⁻ a))) =ᵐ[volume]
        𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube i.1 (dyadicWhitneyPosition i.2.val)).indicator a)) :
    OrthogonalIdempotents D := by
  let A (i : ℤ × ↥(dyadicWhitneyShapes (ι := d))) : Set (EuclideanSpace ℝ d) :=
    WithLp.ofLp ⁻¹' dyadicCube i.1 (dyadicWhitneyPosition i.2.val)
  have hd : Pairwise (Function.onFun Disjoint A) := fun _ _ h ↦
    Disjoint.preimage _ (pairwise_disjoint_dyadicWhitney h)
  refine orthogonalIdempotents_of_fourier hp
    (m := fun i ↦ (A i).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X)) ?_ ?_ D ?_
  · intro i
    dsimp only [A]
    rw [dyadicCube_eq_pi]
    exact (isFourierSymbol_rectangleProjectionSymbol _ _).congr
      (rectangleProjectionSymbol_ae_eq_indicator_pi_Ico _ _)
  · intro i j
    refine .of_forall fun ξ ↦ ?_
    simpa only [Pi.one_def, ContinuousLinearMap.one_def, ContinuousLinearMap.mul_def] using
      hd.indicator_one_mul_indicator_one (M₀ := X →L[ℂ] X) i j ξ
  · intro i a ha hap
    refine (hD i a ha hap).trans (.of_eq ?_)
    congr 1
    funext ξ
    by_cases hξ : WithLp.ofLp ξ ∈ dyadicCube i.1 (dyadicWhitneyPosition i.2.val) <;> simp [A, hξ]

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
  refine (fourierInvLpDomain.denseRange_toLp hp).induction_on f
    (isClosed_eq (continuous_finsetSum _ fun s _ ↦ (P s).continuous) Q.continuous) ?_
  intro a
  have ha := fourierInvLpDomain.integrable a
  have hap := fourierInvLpDomain.memLp a
  rw [fourierInvLpDomain.toLp_def]
  apply Lp.ext
  refine (Lp.coeFn_fun_finsetSum _ _).trans (EventuallyEq.trans ?_ (hQ a ha hap).symm)
  rw [dyadicFrequencyShellProjectionSymbol_apply_eq_indicator, dyadicFrequencyShell_eq_biUnion]
  filter_upwards [ae_all_iff.mpr (fun s ↦ hP s a ha hap)] with x hx
  rw [fourierInv_biUnion_dyadicWhitney k _ ha,
    ← Finset.sum_coe_sort (dyadicWhitneyShapes (ι := d))]
  exact Finset.sum_congr rfl fun s _ ↦ hx s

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
