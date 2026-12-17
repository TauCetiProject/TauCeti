/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.FirstChaos.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Diagonal maps between completed coefficient spaces

A family of operators on the vector coefficients induces a bounded operator between
coefficient spaces exactly when it satisfies the corresponding bound on all finite sums.
The operator is unique and preserves the bound. The scalar coordinates can be dependent,
can vanish and can live on different measure spaces, with different integrability exponents.

The construction uses Mathlib's `LinearMap.extendOfNorm`: a finite-sum bound forces
the proposed image to vanish on the kernel of synthesis. It therefore respects every
linear relation between the elementary tensors before extending by density. This criterion
allows comparisons between random sums to pass to their completed coefficient spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.3, pp. 26–28.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω Ω' ι 𝕜 E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {μ : Measure Ω} {ν : Measure Ω'}

/-- A bound on all finite coefficient sums is equivalent to a unique continuous linear
map on the completed coefficient spaces, with the same operator-norm bound and the
prescribed action on every elementary tensor. No independence or nondegeneracy of the
scalar coordinates is required. -/
theorem firstChaos_diagonal_iff (a : ι → Lp 𝕜 p μ) (b : ι → Lp 𝕜 q ν)
    (T : ι → E →L[𝕜] F) {K : ℝ} (hK : 0 ≤ K) :
    (∀ (s : Finset ι) (x : ι → E),
      ‖∑ i ∈ s, chaosTerm b i (T i (x i))‖ ≤ K * ‖∑ i ∈ s, chaosTerm a i (x i)‖) ↔
    ∃! A : firstChaos a E →L[𝕜] firstChaos b F,
      ‖A‖ ≤ K ∧ ∀ i x, A (firstChaos.term a i x) = firstChaos.term b i (T i x) := by
  classical
  let e := firstChaos.synthesis a (E := E)
  let f : (ι →₀ E) →ₗ[𝕜] firstChaos b F :=
    Finsupp.lsum 𝕜 fun i ↦ ((firstChaos.term b i).comp (T i)).toLinearMap
  have hd : DenseRange e := firstChaos.denseRange_synthesis a
  have hf_single (i : ι) (x : E) :
      f (Finsupp.single i x) = firstChaos.term b i (T i x) :=
    Finsupp.lsum_single 𝕜 _ i x
  constructor
  · intro h
    have hf : ∀ c, ‖f c‖ ≤ K * ‖e c‖ := by
      intro c
      simpa only [f, Finsupp.lsum_apply, Finsupp.sum,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, ← Submodule.norm_coe,
        Submodule.coe_sum, firstChaos.coe_term, e, firstChaos.coe_synthesis] using
        h c.support (fun i ↦ c i)
    let A := f.extendOfNorm e
    have hA (i : ι) (x : E) :
        A (firstChaos.term a i x) = firstChaos.term b i (T i x) := by
      rw [← firstChaos.synthesis_single a i x,
        LinearMap.extendOfNorm_eq hd ⟨K, hf⟩, hf_single]
    refine ⟨A, ⟨LinearMap.opNorm_extendOfNorm_le hd hK hf, hA⟩, ?_⟩
    intro B hB
    exact firstChaos.continuousLinearMap_ext fun i x ↦ (hB.2 i x).trans (hA i x).symm
  · rintro ⟨A, ⟨hA, hAT⟩, _⟩ s x
    let z := ∑ i ∈ s, firstChaos.term a i (x i)
    have hz : A z = ∑ i ∈ s, firstChaos.term b i (T i (x i)) := by
      simp [z, hAT]
    have h := (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg z))
    simpa only [hz, z, ← Submodule.norm_coe, Submodule.coe_sum,
      firstChaos.coe_term] using h

end TauCeti
