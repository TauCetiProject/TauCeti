/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin
public import TauCeti.Analysis.SpecialFunctions.Pow.Norm
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.MixedDeriv
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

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

As an example on the line, the symbol equal to `1` on `[1, 2)` and to `|ξ| ^ i / 2` elsewhere jumps
at the endpoints of `[1, 2)`; its supremum is `1` and its weighted derivative `ξ m'(ξ)` has modulus
`1 / 2` off `[1, 2)`, so it has Mihlin bound `3 / 2`.

## Main results

* `TauCeti.mihlinBound_of_forall_mem_interior`: gluing operator-valued pieces whose weighted
  derivatives lie in Rademacher-bounded families.
* `TauCeti.mihlinBound_smul_id_of_forall_mem_interior`: gluing scalar pieces with uniform bounds
  on their weighted derivatives.
* `TauCeti.mihlinBound_ite_mem_Ico_one_two_normCpow_I`: on the line, the constant `1` on `[1, 2)`
  glued to `|ξ| ^ i / 2` elsewhere has Mihlin bound `3 / 2`.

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

/-- On the line, a point of an open Whitney cube lies in `[1, 2)` exactly when the cube is
`[1, 2)` itself, the cube of scale `1` and shape `3`. -/
private theorem mem_Ico_one_two_iff_of_mem_interior {k : ℤ} {s : Fin 1 → Fin 4}
    (hs : s ∈ dyadicWhitneyShapes) {η : EuclideanSpace ℝ (Fin 1)}
    (hη : WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s))) :
    η 0 ∈ Ico (1 : ℝ) 2 ↔ k = 0 ∧ s = fun _ ↦ 3 := by
  constructor
  · intro h
    have hmem : WithLp.ofLp η ∈
        dyadicCube 0 (dyadicWhitneyPosition fun _ : Fin 1 ↦ (3 : Fin 4)) := by
      refine mem_dyadicCube_whitneyPosition.mpr fun i ↦ ?_
      obtain rfl := Subsingleton.elim i 0
      norm_num
      exact h
    obtain ⟨h1, h2⟩ := eq_and_eq_of_mem_dyadicCube_whitneyPosition
      (mem_dyadicWhitneyShapes.mpr ⟨0, Or.inr rfl⟩) hs hmem (interior_subset hη)
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    have h := div_mem_Ioo_of_mem_interior_dyadicCube_whitneyPosition (i := 0) hη
    norm_num at h
    exact Ioo_subset_Ico_self h

/-- On the line, the weighted mixed derivatives of `|ξ| ^ i / 2` are bounded by `1 / 2`, which
is at most `1` at order zero. -/
private theorem norm_pow_mul_norm_addNormSqCpowMixedDeriv_I_div_two_le (A : Finset (Fin 1))
    (η : EuclideanSpace ℝ (Fin 1)) :
    ‖WithLp.ofLp η‖ ^ A.card * ‖addNormSqCpowMixedDeriv 0 Complex.I A η / 2‖ ≤
      ((if A = ∅ then 1 else 1 / 2 : ℝ≥0) : ℝ) := by
  have hw : ‖WithLp.ofLp η‖ ^ A.card ≤ ‖η‖ ^ A.card :=
    pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_ofLp_le η) _
  have hb := norm_pow_mul_norm_addNormSqCpowMixedDeriv_mul_I_le (ι := Fin 1) le_rfl 1 A η
  simp only [Complex.ofReal_one, one_mul] at hb
  have hb' : ‖WithLp.ofLp η‖ ^ A.card * ‖addNormSqCpowMixedDeriv 0 Complex.I A η / 2‖ ≤
      (∏ j ∈ Finset.range A.card, ‖Complex.I - 2 * j‖) / 2 := by
    rw [norm_div, Complex.norm_ofNat, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans hb) zero_le_two
  refine hb'.trans ?_
  rcases A.eq_empty_or_nonempty with rfl | hA
  · norm_num
  · have hcard : A.card = 1 :=
      le_antisymm (by simpa using A.card_le_univ) (Finset.card_pos.mpr hA)
    simp [hcard, hA.ne_empty]

/-- On the line, the symbol equal to `1` on `[1, 2)` and to `|ξ| ^ i / 2` elsewhere has Mihlin bound
`3 / 2` on every complex normed space, for every `1 ≤ p`. The two scalar pieces are glued
across the jumps at `1` and `2`: the supremum of the symbol is `1` and its weighted derivative
`ξ m'(ξ)` has modulus `1 / 2` off `[1, 2)` and vanishes on `(1, 2)`. -/
theorem mihlinBound_ite_mem_Ico_one_two_normCpow_I (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hp : 1 ≤ p) :
    MihlinBound p (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      (if ξ 0 ∈ Ico (1 : ℝ) 2 then 1 else normCpow Complex.I ξ / 2) •
        ContinuousLinearMap.id ℂ X) (3 / 2) := by
  -- The pieces: constant on `[1, 2)`, the closed-form derivatives of `|ξ| ^ i / 2` elsewhere.
  let D : ℤ → (Fin 1 → Fin 4) → Finset (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℂ :=
    fun k s A ξ ↦ if k = 0 ∧ s = fun _ ↦ 3 then (if A = ∅ then 1 else 0)
      else addNormSqCpowMixedDeriv 0 Complex.I A ξ / 2
  have hpos : ∀ k s, ∀ η : EuclideanSpace ℝ (Fin 1),
      WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) → 0 < 0 + ‖η‖ ^ 2 := by
    intro k s η hη
    have h0 : η 0 ≠ 0 := apply_ne_zero_of_mem_interior_dyadicCube hη 0
    have : η ≠ 0 := fun h ↦ h0 (by simp [h])
    positivity
  have hDm : ∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ η : EuclideanSpace ℝ (Fin 1),
      WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
        D k s ∅ η = if η 0 ∈ Ico (1 : ℝ) 2 then 1 else normCpow Complex.I η / 2 := by
    intro k s hs η hη
    simp only [D, mem_Ico_one_two_iff_of_mem_interior hs hη, addNormSqCpowMixedDeriv_zero_empty,
      ↓reduceIte]
  have hDc : ∀ k s, ∀ η : EuclideanSpace ℝ (Fin 1),
      WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
        ∀ A, ContinuousAt (D k s A) η := by
    intro k s η hη A
    by_cases hks : k = 0 ∧ s = fun _ ↦ 3
    · simp only [D, hks, and_self, ↓reduceIte]
      exact continuousAt_const
    · simp only [D, hks, ↓reduceIte]
      exact (continuousAt_addNormSqCpowMixedDeriv _ A (hpos k s η hη)).div_const 2
  have hC : ∑ A : Finset (Fin 1), (if A = ∅ then (1 : ℝ≥0) else 1 / 2) = 3 / 2 := by
    have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    rw [hu, Finset.sum_pair (by decide)]
    norm_num
  rw [← hC]
  refine mihlinBound_smul_id_of_forall_mem_interior X hp (cuts := fun _ _ _ ↦ ∅) (D := D)
    (fun k s hs ↦ ?_) (fun k s hs η hη _ ↦ hDm k s hs η hη)
    (fun k s _ η hη _ ↦ hDc k s η hη) (fun k s _ η hη _ A i hi ↦ ?_)
    (fun k s _ η _ _ A ↦ ?_)
  · exact fun η hη ↦ ((hDc k s η hη ∅).continuousWithinAt).congr
      (fun ζ hζ ↦ (hDm k s hs ζ hζ).symm) (hDm k s hs η hη).symm
  · by_cases hks : k = 0 ∧ s = fun _ ↦ 3
    · simp only [D, hks, and_self, (Finset.insert_nonempty i A).ne_empty, ↓reduceIte]
      exact hasDerivAt_const _ _
    · simp only [D, hks, ↓reduceIte]
      exact (hasDerivAt_addNormSqCpowMixedDeriv _ hi (hpos k s η hη)).div_const 2
  · by_cases hks : k = 0 ∧ s = fun _ ↦ 3
    · by_cases hA : A = ∅ <;> simp [D, hks, hA]
    · simpa only [D, hks, ↓reduceIte] using
        norm_pow_mul_norm_addNormSqCpowMixedDeriv_I_div_two_le A η

end TauCeti
