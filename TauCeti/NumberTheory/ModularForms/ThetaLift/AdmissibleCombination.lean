/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Admissible linear combinations for theta lifts

Finite combinations of translates of a vacuum vector must control two quantities:
a common denominator at the primes away from the twist modulus, and, when required,
the sum of absolute values of the coefficients under every complex automorphism.
Substitution and multilinear maps multiply these bounds. Local integrality of the
family then gives local integrality of the combination after clearing the denominator.

The definition and closure statements follow `New.Seesaw.IsAdmissibleCombination` in
`grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

open Finset

namespace TauCeti

variable {ι κ E F : Type*} [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F]

/-- A vector is an admissible combination of `v` if it is a finite linear combination whose
coefficients, multiplied by `d`, are integral at all pairs away from `q`, and whose sum of
coefficient norms is at most `B` under every complex automorphism when `P` holds. To restrict
the allowed translates, index `v` by the subtype of allowed parameters. -/
def IsAdmissibleCombination (v : ι → E) (q d : ℕ) (P : Prop) (B : ℝ) (z : E) : Prop :=
  ∃ (s : Finset ι) (c : ι → ℂ), z = ∑ i ∈ s, c i • v i ∧
    (∀ i ∈ s, ∀ η : PrimePadicIso, ¬η.prime ∣ q → (d : ℂ) * c i ∈ η.integers) ∧
    (P → ∀ σ : ℂ ≃+* ℂ, ∑ i ∈ s, ‖σ (c i)‖ ≤ B)

/-- The finite coefficient witness for an admissible combination. -/
theorem isAdmissibleCombination_iff {v : ι → E} {q d : ℕ} {P : Prop} {B : ℝ} {z : E} :
    IsAdmissibleCombination v q d P B z ↔
      ∃ (s : Finset ι) (c : ι → ℂ), z = ∑ i ∈ s, c i • v i ∧
        (∀ i ∈ s, ∀ η : PrimePadicIso, ¬η.prime ∣ q → (d : ℂ) * c i ∈ η.integers) ∧
        (P → ∀ σ : ℂ ≃+* ℂ, ∑ i ∈ s, ‖σ (c i)‖ ≤ B) := Iff.rfl

namespace IsAdmissibleCombination

variable {v : ι → E} {q d e : ℕ} {P : Prop} {B C : ℝ} {z : E}

/-- A finite sum with the required coefficient bounds is admissible, even if its enumeration
visits the same family index more than once. -/
theorem of_sum (s : Finset κ) (f : κ → ι) (c : κ → ℂ)
    (hint : ∀ i ∈ s, ∀ η : PrimePadicIso, ¬η.prime ∣ q → (d : ℂ) * c i ∈ η.integers)
    (hsize : P → ∀ σ : ℂ ≃+* ℂ, ∑ i ∈ s, ‖σ (c i)‖ ≤ B) :
    IsAdmissibleCombination v q d P B (∑ i ∈ s, c i • v (f i)) := by
  classical
  have hf : ∀ i ∈ s, f i ∈ s.image f := fun i hi ↦ mem_image_of_mem f hi
  refine isAdmissibleCombination_iff.mpr ⟨s.image f, fun j ↦ ∑ i ∈ s with f i = j, c i,
    ?_, ?_, ?_⟩
  · rw [← sum_fiberwise_of_maps_to hf (fun i ↦ c i • v (f i))]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_smul]
    exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
  · intro j _ η hη
    rw [mul_sum]
    exact sum_mem fun i hi ↦ hint i (mem_filter.mp hi).1 η hη
  · intro hP σ
    simp only [map_sum]
    refine (sum_le_sum fun j _ ↦ norm_sum_le _ _).trans ?_
    rw [sum_fiberwise_of_maps_to hf]
    exact hsize hP σ

/-- A family element is admissible with denominator and size one. -/
theorem of_apply (i : ι) : IsAdmissibleCombination v q 1 P 1 (v i) := by
  refine isAdmissibleCombination_iff.mpr ⟨{i}, fun _ ↦ 1, by simp, ?_, by simp⟩
  intro j _ η _
  simp

/-- Increasing the size bound and taking a multiple of the denominator preserves
admissibility. -/
theorem mono (h : IsAdmissibleCombination v q d P B z) (hde : d ∣ e) (hBC : P → B ≤ C) :
    IsAdmissibleCombination v q e P C z := by
  obtain ⟨s, c, hz, hi, hs⟩ := isAdmissibleCombination_iff.mp h
  obtain ⟨k, rfl⟩ := hde
  refine isAdmissibleCombination_iff.mpr ⟨s, c, hz, ?_, fun hp σ ↦ (hs hp σ).trans (hBC hp)⟩
  intro i his η hη
  rw [Nat.cast_mul, mul_comm (d : ℂ), mul_assoc]
  exact mul_mem (natCast_mem η.integers k) (hi i his η hη)

/-- A linear map sends an admissible combination to a combination of the images with the
same bounds. -/
theorem map (h : IsAdmissibleCombination v q d P B z) (L : E →ₗ[ℂ] F) :
    IsAdmissibleCombination (L ∘ v) q d P B (L z) := by
  obtain ⟨s, c, hz, hi, hs⟩ := isAdmissibleCombination_iff.mp h
  exact isAdmissibleCombination_iff.mpr ⟨s, c, by simp [hz], hi, hs⟩

/-- Substituting an admissible expansion for each family element multiplies the common
denominators and bounds the new size by `B * |C|`. -/
theorem bind {w : κ → E} (h : IsAdmissibleCombination v q d P B z)
    (hw : ∀ i, IsAdmissibleCombination w q e P C (v i)) :
    IsAdmissibleCombination w q (d * e) P (B * |C|) z := by
  classical
  obtain ⟨s, c, hz, hi, hs⟩ := isAdmissibleCombination_iff.mp h
  choose t a hsum hint hsize using fun i ↦ isAdmissibleCombination_iff.mp (hw i)
  have hz' : z = ∑ p ∈ s.sigma t, (c p.1 * a p.1 p.2) • w p.2 := by
    rw [sum_sigma, hz]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [hsum i, smul_sum, mul_smul]
  rw [hz']
  apply of_sum (s.sigma t) Sigma.snd (fun p ↦ c p.1 * a p.1 p.2)
  · intro p hp η hη
    obtain ⟨hp₁, hp₂⟩ := mem_sigma.mp hp
    rw [Nat.cast_mul, mul_mul_mul_comm]
    exact mul_mem (hi p.1 hp₁ η hη) (hint p.1 p.2 hp₂ η hη)
  · intro hP σ
    simp only [sum_sigma, map_mul, norm_mul, ← mul_sum]
    calc
      _ ≤ ∑ i ∈ s, ‖σ (c i)‖ * |C| :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          ((hsize i hP σ).trans (le_abs_self C)) (norm_nonneg _)
      _ ≤ B * |C| := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hs hP σ) (abs_nonneg _)

/-- A bilinear map takes admissible inputs to an admissible combination of pairwise images,
with the product of the denominators and the corresponding product size bound. -/
theorem map_bilinear {G : Type*} [AddCommMonoid G] [Module ℂ G] {w : κ → F} {y : F}
    (h : IsAdmissibleCombination v q d P B z) (hy : IsAdmissibleCombination w q e P C y)
    (L : E →ₗ[ℂ] F →ₗ[ℂ] G) :
    IsAdmissibleCombination (fun p : ι × κ ↦ L (v p.1) (w p.2)) q (d * e) P (B * |C|)
      (L z y) := by
  refine (h.map (L.flip y)).bind fun i ↦ ?_
  obtain ⟨s, c, hz, hi, hs⟩ := isAdmissibleCombination_iff.mp (hy.map (L (v i)))
  rw [Function.comp_apply, LinearMap.flip_apply, hz]
  exact of_sum s (i, ·) c hi hs

/-- A multilinear map takes admissible inputs to a combination of the images of all tuples.
Both bounds multiply, including for an empty family, where the products are `1`. Applying this
to the canonical pure-tensor map controls the denominator and size of a tensor of translates. -/
theorem map_multilinear {ι' : Type*} [Fintype ι'] {κ' M : ι' → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)] {w : ∀ i, κ' i → M i}
    {y : ∀ i, M i} {d' : ι' → ℕ} {B' : ι' → ℝ}
    (h : ∀ i, IsAdmissibleCombination (w i) q (d' i) P (B' i) (y i))
    (L : (∀ i, M i) →ₘₗ[ℂ] E) :
    IsAdmissibleCombination (fun f : ∀ i, κ' i ↦ L (fun i ↦ w i (f i))) q (∏ i, d' i) P
      (∏ i, B' i) (L y) := by
  classical
  choose s c heq hi hs using fun i ↦ isAdmissibleCombination_iff.mp (h i)
  rw [funext heq, L.map_sum_finset]
  simp_rw [L.map_smul_univ]
  apply of_sum (Fintype.piFinset s) id (fun p ↦ ∏ i, c i (p i))
  · intro p hp η hη
    rw [Nat.cast_prod, ← prod_mul_distrib]
    exact prod_mem fun i _ ↦ hi i (p i) (Fintype.mem_piFinset.mp hp i) η hη
  · intro hP σ
    simp only [map_prod, norm_prod]
    rw [← prod_univ_sum s (fun i k ↦ ‖σ (c i k)‖)]
    exact prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hs i hP σ)

/-- Replace each family element by a scalar multiple of an element of another family.
If the scalars are integral away from `q` and have conjugate norm at most one when `P`
holds, the combination is admissible over the new family with the same bounds. -/
theorem of_eq_smul {w : κ → E} (h : IsAdmissibleCombination v q d P B z) (f : ι → κ) (a : ι → ℂ)
    (hv : ∀ i, v i = a i • w (f i))
    (hi : ∀ i (η : PrimePadicIso), ¬η.prime ∣ q → a i ∈ η.integers)
    (hs : P → ∀ i (σ : ℂ ≃+* ℂ), ‖σ (a i)‖ ≤ 1) :
    IsAdmissibleCombination w q d P B z := by
  obtain ⟨s, c, hz, hc, hB⟩ := isAdmissibleCombination_iff.mp h
  rw [hz]
  simp only [hv, ← mul_smul]
  apply of_sum s f (fun i ↦ c i * a i)
  · intro i his η hη
    rw [← mul_assoc]
    exact mul_mem (hc i his η hη) (hi i η hη)
  · intro hP σ
    simp only [map_mul, norm_mul]
    exact (sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (norm_nonneg _) (hs hP i σ)).trans (hB hP σ)

/-- Multiplication by a scalar integral away from `q` whose conjugates, when `P` holds,
have norm at most one preserves admissibility. -/
theorem smul (h : IsAdmissibleCombination v q d P B z) {a : ℂ}
    (hi : ∀ η : PrimePadicIso, ¬η.prime ∣ q → a ∈ η.integers)
    (hs : P → ∀ σ : ℂ ≃+* ℂ, ‖σ a‖ ≤ 1) : IsAdmissibleCombination v q d P B (a • z) :=
  (h.map (a • LinearMap.id)).of_eq_smul id (fun _ ↦ a) (by simp) (fun _ ↦ hi) (fun hp _ ↦ hs hp)

/-- Multiplication by a root of unity (or by zero) preserves admissibility. -/
theorem smul_of_eq_zero_or_isOfFinOrder (h : IsAdmissibleCombination v q d P B z)
    {a : ℂ} (ha : a = 0 ∨ IsOfFinOrder a) : IsAdmissibleCombination v q d P B (a • z) := by
  apply h.smul
  · intro η _
    rw [PrimePadicIso.mem_integers]
    rcases ha with rfl | ha
    · simp
    · exact (η.iso.toMonoidHom.isOfFinOrder ha).norm_eq_one.le
  · intro _ σ
    rcases ha with rfl | ha
    · simp
    · exact (σ.toMonoidHom.isOfFinOrder ha).norm_eq_one.le

/-- At a prime not dividing `q`, the denominator clears an admissible combination into any
local integral submodule containing the family. -/
theorem natCast_smul_mem (h : IsAdmissibleCombination v q d P B z) (η : PrimePadicIso)
    (hη : ¬η.prime ∣ q) (L : Submodule η.integers E) (hv : ∀ i, v i ∈ L) : (d : ℂ) • z ∈ L := by
  obtain ⟨s, c, hz, hi, _⟩ := isAdmissibleCombination_iff.mp h
  rw [hz, smul_sum]
  refine L.sum_mem fun i his ↦ ?_
  rw [← mul_smul]
  exact L.smul_mem (⟨_, hi i his η hη⟩ : η.integers) (hv i)

end IsAdmissibleCombination

end TauCeti
