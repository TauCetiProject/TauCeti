/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin

/-!
# Gluing Mihlin symbols from pieces on the Whitney cubes

A symbol `m : ℝᵈ → 𝓛(X, Y)` is often described separately on each open dyadic Whitney cube:
on the cube of scale `2 ^ k` and shape `s`, off finitely many coordinate cuts of that cube, it
agrees with the order-zero member of a family `D k s` of mixed coordinate derivatives, and the
pieces need not fit together across the faces of the cubes. This file glues such pieces into a
single Mihlin family. If for every set `A` of coordinates the weighted derivatives
`‖ξ‖∞ ^ |A| • D k s A ξ` of all pieces lie in one family `S A` with Rademacher `p`-bound `C A`,
then `m` has isotropic Mihlin bound `∑ A, C A` (`TauCeti.mihlinBound_of_forall_mem_interior`).
The bound is taken uniformly across the pieces before summing over the coordinate sets.

For scalar symbols acting on any complex normed space, scalar phase contraction turns uniform
bounds `‖ξ‖∞ ^ |A| ‖D k s A ξ‖ ≤ C A` into such Rademacher bounds, giving the Mihlin bound
`∑ A, C A` (`TauCeti.mihlinBound_smul_id_of_forall_mem_interior`). In both statements the
Fourier symbol condition is not assumed: it follows from the order-zero bound and the continuity
of the pieces (`TauCeti.MihlinBound.of_isMihlinFamily`).

## Main results

* `TauCeti.mihlinBound_of_forall_mem_interior`: gluing operator-valued pieces whose weighted
  derivatives lie in Rademacher-bounded families.
* `TauCeti.mihlinBound_smul_id_of_forall_mem_interior`: gluing scalar pieces with uniform bounds
  on their weighted derivatives.
* `TauCeti.mihlinBound_of_constant_on_whitneyCubes`: step symbols with Rademacher-bounded
  coefficients on the Whitney cubes, with no derivative loss.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Definition 5.5.9 and Theorem 5.5.10.
-/

public noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Topology Pointwise

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] {p : ℝ} {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ}

/-- **Gluing Mihlin pieces.** Let `m` be continuous on each open Whitney cube. Suppose that on the
open cube of scale `2 ^ k` and shape `s`, at the points none of whose coordinates is one of the
cuts `cuts k s`, the family `D k s` of mixed coordinate derivatives has order-zero member `m`,
is continuous, satisfies `∂ᵢ D k s A = D k s (insert i A)` for `i ∉ A`, and has weighted values
`‖ξ‖∞ ^ |A| • D k s A ξ` in a family `S A` with Rademacher `p`-bound `C A`, where `S A` does not
depend on the cube. Then `m` has Mihlin bound `∑ A, C A`, for every `0 < p`. -/
theorem mihlinBound_of_forall_mem_interior (hp : 0 < p) {m : EuclideanSpace ℝ ι → X →L[ℂ] Y}
    {D : ℤ → (ι → Fin 4) → Finset ι → EuclideanSpace ℝ ι → X →L[ℂ] Y}
    {S : Finset ι → Set (X →L[ℂ] Y)} {C : Finset ι → ℝ≥0}
    (hmc : ∀ k, ∀ s ∈ dyadicWhitneyShapes,
      ContinuousOn m (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s))))
    (hm : ∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ ξ : EuclideanSpace ℝ ι,
      WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
        (∀ i, ξ i ∉ cuts k s i) → D k s ∅ ξ = m ξ)
    (hcont : ∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ ξ : EuclideanSpace ℝ ι,
      WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
        (∀ i, ξ i ∉ cuts k s i) → ∀ A, ContinuousAt (D k s A) ξ)
    (hderiv : ∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ ξ : EuclideanSpace ℝ ι,
      WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
        (∀ i, ξ i ∉ cuts k s i) → ∀ A, ∀ i ∉ A,
          HasDerivAt (fun t : ℝ ↦ D k s A (ξ + t • EuclideanSpace.single i 1))
            (D k s (insert i A) ξ) 0)
    (hmem : ∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ ξ : EuclideanSpace ℝ ι,
      WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
        (∀ i, ξ i ∉ cuts k s i) → ∀ A, ‖WithLp.ofLp ξ‖ ^ A.card • D k s A ξ ∈ S A)
    (hS : ∀ A, RadBound p (S A) (C A)) :
    MihlinBound p m (∑ A, C A) := by
  classical
  -- The glued family: `m` at order zero, and elsewhere the piece of the cube containing `ξ`.
  let E : Finset ι → EuclideanSpace ℝ ι → X →L[ℂ] Y := fun A ξ ↦
    if A = ∅ then m ξ else
      if h : ∃ q : ℤ × (ι → Fin 4), q.2 ∈ dyadicWhitneyShapes ∧
          WithLp.ofLp ξ ∈ dyadicCube q.1 (dyadicWhitneyPosition q.2)
        then D h.choose.1 h.choose.2 A ξ else 0
  -- Near a regular point of a cube, the glued family agrees with the piece of that cube.
  have hloc : ∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ ξ : EuclideanSpace ℝ ι,
      WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
        (∀ i, ξ i ∉ cuts k s i) → ∀ A, E A =ᶠ[𝓝 ξ] D k s A := by
    intro k s hs ξ hξ hcut A
    filter_upwards [(isOpen_setOf_mem_interior_and_forall_notMem k s (cuts k s)).mem_nhds
      ⟨hξ, hcut⟩] with η ⟨hη, hηc⟩
    simp only [E]
    split_ifs with hA h
    · subst hA
      exact (hm k s hs η hη hηc).symm
    · obtain ⟨h1, h2⟩ := eq_and_eq_of_mem_dyadicCube_whitneyPosition h.choose_spec.1 hs
        h.choose_spec.2 (interior_subset hη)
      rw [h1, h2]
    · exact absurd ⟨(k, s), hs, interior_subset hη⟩ h
  have hfam : IsMihlinFamily p cuts E C :=
    { continuousOn := fun A ξ hξ ↦ by
        obtain ⟨k, s, hs, hint, hcut⟩ := mem_mihlinRegularSet.mp hξ
        exact ((hcont k s hs ξ hint hcut A).congr
          (hloc k s hs ξ hint hcut A).symm).continuousWithinAt
      hasDerivAt := fun A i hi ξ hξ ↦ by
        obtain ⟨k, s, hs, hint, hcut⟩ := mem_mihlinRegularSet.mp hξ
        have hline : Tendsto (fun t : ℝ ↦ ξ + t • EuclideanSpace.single i (1 : ℝ)) (𝓝 0)
            (𝓝 ξ) := by
          have hc : Continuous fun t : ℝ ↦ ξ + t • EuclideanSpace.single i (1 : ℝ) := by
            fun_prop
          simpa using hc.tendsto 0
        rw [(hloc k s hs ξ hint hcut (insert i A)).eq_of_nhds]
        exact (hderiv k s hs ξ hint hcut A i hi).congr_of_eventuallyEq
          ((hloc k s hs ξ hint hcut A).comp_tendsto hline)
      radBound := fun A ξ ↦ (hS A).mono (by
        rintro _ ⟨j, hj, rfl⟩
        obtain ⟨k, s, hs, hint, hcut⟩ := mem_mihlinRegularSet.mp hj
        rw [(hloc k s hs _ hint hcut A).eq_of_nhds]
        exact hmem k s hs _ hint hcut A) le_rfl }
  exact MihlinBound.of_isMihlinFamily hp hmc hfam (funext fun ξ ↦ by simp [E]) le_rfl

/-- **Gluing scalar Mihlin pieces.** Let `m` be a scalar symbol, continuous on each open Whitney
cube. Suppose that on the open cube of scale `2 ^ k` and shape `s`, at the points none of whose
coordinates is one of the cuts `cuts k s`, the family `D k s` of scalar mixed coordinate
derivatives has order-zero member `m`, is continuous, satisfies
`∂ᵢ D k s A = D k s (insert i A)` for `i ∉ A`, and obeys the bounds
`‖ξ‖∞ ^ |A| ‖D k s A ξ‖ ≤ C A`, uniformly over the cubes. Then `m` acting on any complex normed
space has Mihlin bound `∑ A, C A`, for every `1 ≤ p`. -/
theorem mihlinBound_smul_id_of_forall_mem_interior (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hp : 1 ≤ p) {m : EuclideanSpace ℝ ι → ℂ}
    {D : ℤ → (ι → Fin 4) → Finset ι → EuclideanSpace ℝ ι → ℂ} {C : Finset ι → ℝ≥0}
    (hmc : ∀ k, ∀ s ∈ dyadicWhitneyShapes,
      ContinuousOn m (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s))))
    (hm : ∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ ξ : EuclideanSpace ℝ ι,
      WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
        (∀ i, ξ i ∉ cuts k s i) → D k s ∅ ξ = m ξ)
    (hcont : ∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ ξ : EuclideanSpace ℝ ι,
      WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
        (∀ i, ξ i ∉ cuts k s i) → ∀ A, ContinuousAt (D k s A) ξ)
    (hderiv : ∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ ξ : EuclideanSpace ℝ ι,
      WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
        (∀ i, ξ i ∉ cuts k s i) → ∀ A, ∀ i ∉ A,
          HasDerivAt (fun t : ℝ ↦ D k s A (ξ + t • EuclideanSpace.single i 1))
            (D k s (insert i A) ξ) 0)
    (hbound : ∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ ξ : EuclideanSpace ℝ ι,
      WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
        (∀ i, ξ i ∉ cuts k s i) → ∀ A, ‖WithLp.ofLp ξ‖ ^ A.card * ‖D k s A ξ‖ ≤ C A) :
    MihlinBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) (∑ A, C A) := by
  refine mihlinBound_of_forall_mem_interior (cuts := cuts)
    (D := fun k s A ξ ↦ D k s A ξ • ContinuousLinearMap.id ℂ X)
    (S := fun A ↦ Metric.closedBall (0 : ℂ) (C A) • {ContinuousLinearMap.id ℂ X})
    (by linarith) (fun k s hs ↦ (hmc k s hs).smul continuousOn_const)
    (fun k s hs ξ hξ hcut ↦ by rw [hm k s hs ξ hξ hcut])
    (fun k s hs ξ hξ hcut A ↦ (hcont k s hs ξ hξ hcut A).smul continuousAt_const)
    (fun k s hs ξ hξ hcut A i hi ↦ (hderiv k s hs ξ hξ hcut A i hi).smul_const
      (ContinuousLinearMap.id ℂ X))
    (fun k s hs ξ hξ hcut A ↦ ?_)
    (fun A ↦ (radBound_closedBall_smul_singleton hp (C A) _).mono Subset.rfl
      (mul_le_of_le_one_right zero_le (ContinuousLinearMap.nnNorm_id_le (𝕜 := ℂ) (E := X))))
  refine ⟨((‖WithLp.ofLp ξ‖ ^ A.card : ℝ) : ℂ) * D k s A ξ, ?_, _, rfl, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hbound k s hs ξ hξ hcut A
  · simp only [mul_smul, Complex.coe_smul]

/-- A symbol constant on each open Whitney cube has Mihlin bound given by any common
Rademacher bound of its cube coefficients. Values on the faces are unrestricted. -/
theorem mihlinBound_of_constant_on_whitneyCubes (hp : 0 < p)
    {m : EuclideanSpace ℝ ι → X →L[ℂ] Y} (T : ℤ → (ι → Fin 4) → X →L[ℂ] Y)
    {B : ℝ≥0} (hT : RadBound p {A | ∃ k, ∃ s ∈ dyadicWhitneyShapes, A = T k s} B)
    (hm : ∀ k, ∀ s ∈ dyadicWhitneyShapes,
      EqOn m (fun _ ↦ T k s)
        (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s)))) :
    MihlinBound p m B := by
  classical
  have hsum : (∑ A : Finset ι, if A = ∅ then B else 0) = B := by simp
  rw [← hsum]
  refine mihlinBound_of_forall_mem_interior (cuts := fun _ _ _ ↦ ∅)
    (D := fun k s A _ ↦ if A = ∅ then T k s else 0)
    (S := fun A ↦ if A = ∅ then
      {M | ∃ k, ∃ s ∈ dyadicWhitneyShapes, M = T k s} else {0}) hp
    (fun k s hs ↦ continuousOn_const.congr (hm k s hs))
    (fun k s hs ξ hξ _ ↦ by simpa using (hm k s hs hξ).symm)
    (fun _ _ _ _ _ _ _ ↦ continuousAt_const)
    (fun _ _ _ _ _ _ A i _ ↦ by
      simpa only [(Finset.insert_nonempty i A).ne_empty, ↓reduceIte] using
        hasDerivAt_const (0 : ℝ) (if A = ∅ then T _ _ else 0))
    (fun k s hs ξ _ _ A ↦ ?_) (fun A ↦ ?_)
  · by_cases hA : A = ∅
    · simp only [hA, Finset.card_empty, pow_zero, one_smul, ↓reduceIte, mem_ofPred_eq]
      exact ⟨k, s, hs, rfl⟩
    · simp [hA]
  · split_ifs
    · exact hT
    · simpa using radBound_singleton p (0 : X →L[ℂ] Y)

end TauCeti
