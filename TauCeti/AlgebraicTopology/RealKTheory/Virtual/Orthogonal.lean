/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RealKTheory.Virtual.Rank
public import Mathlib.Algebra.Star.Orthogonal

/-!
# Orthogonal sums of operators

For a family of projections orthogonal on a finite set of labels, a product
of sums of operators supported on matching sides is the sum of the diagonal
products. No hypothesis is needed outside the chosen labels.
-/

@[expose] public section
noncomputable section

namespace TauCeti.RealKTheory.Virtual

variable {I R : Type*} {s t : Finset I}

/-- In a product of sums, matching orthogonal supports remove all off-diagonal terms. -/
theorem mul_sum_of_support [NonUnitalSemiring R] {p a b : I → R}
    (hp : (s : Set I).Pairwise fun i j ↦ p i * p j = 0)
    (ha : ∀ i ∈ s, a i * p i = a i) (hb : ∀ i ∈ s, p i * b i = b i) :
    (∑ i ∈ s, a i) * (∑ i ∈ s, b i) = ∑ i ∈ s, a i * b i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_single i (fun j hj h ↦ ?_) (fun h ↦ (h hi).elim)
  calc
    _ = a i * p i * (p j * b j) := by rw [ha i hi, hb j hj]
    _ = 0 := by rw [mul_assoc, ← mul_assoc (p i), hp hi hj h.symm, zero_mul, mul_zero]

/-- The sum of orthogonal supports still acts as a right identity on the sum. -/
theorem sum_right_support [NonUnitalSemiring R] {p a : I → R}
    (hp : (s : Set I).Pairwise fun i j ↦ p i * p j = 0)
    (ha : ∀ i ∈ s, a i * p i = a i) :
    (∑ i ∈ s, a i) * (∑ i ∈ s, p i) = ∑ i ∈ s, a i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi, ha i hi]
  intro j hj h
  rw [← ha i hi, mul_assoc, hp hi hj h.symm, mul_zero]

/-- The sum of orthogonal supports still acts as a left identity on the sum. -/
theorem sum_left_support [NonUnitalSemiring R] {p a : I → R}
    (hp : (s : Set I).Pairwise fun i j ↦ p i * p j = 0)
    (ha : ∀ i ∈ s, p i * a i = a i) :
    (∑ i ∈ s, p i) * (∑ i ∈ s, a i) = ∑ i ∈ s, a i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi, ha i hi]
  intro j hj h
  rw [← ha i hi, ← mul_assoc, hp hj hi h, zero_mul]

/-- Sums annihilate one another when all cross terms vanish. -/
theorem mul_sum_eq_zero [NonUnitalNonAssocSemiring R] {a b : I → R}
    (h : ∀ i ∈ s, ∀ j ∈ t, a i * b j = 0) :
    (∑ i ∈ s, a i) * (∑ j ∈ t, b j) = 0 := by
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero (h i hi)

/-- Self-adjoint entries with vanishing pairwise products are star-orthogonal. -/
theorem starOrtho_of_mul_eq_zero [NonUnitalSemiring R] [StarRing R] {p : I → R}
    (h : ∀ i ∈ s, IsSelfAdjoint (p i))
    (hp : (s : Set I).Pairwise fun i j ↦ p i * p j = 0) :
    (s : Set I).Pairwise fun i j ↦ IsStarOrtho (p i) (p j) :=
  fun i hi j hj hij ↦ ((h i hi).isStarOrtho_iff_mul_eq_zero (h j hj)).mpr (hp hi hj hij)

/-- Finite sums of finite-rank operators have finite rank. -/
theorem finiteDimensional_sum {𝕜 E F : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {p : I → E →L[𝕜] F} (s : Finset I) (h : ∀ i ∈ s, FiniteDimensional 𝕜 (p i).toLinearMap.range) :
    FiniteDimensional 𝕜 (∑ i ∈ s, p i).toLinearMap.range := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change FiniteDimensional 𝕜 (LinearMap.range (0 : E →ₗ[𝕜] F))
    rw [LinearMap.range_zero]
    infer_instance
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact finiteDimensional_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end TauCeti.RealKTheory.Virtual
end
end
