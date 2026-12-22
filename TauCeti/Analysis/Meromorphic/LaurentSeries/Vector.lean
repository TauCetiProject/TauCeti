/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.LaurentSeries
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Laurent coefficients of meromorphic vector germs

Laurent expansion at zero of a vector of meromorphic germs is taken coordinate by coordinate.
A vector germ is determined by its sequence of Laurent coefficient vectors, has finitely many
negative-degree coefficients, and satisfies a geometric growth bound on its nonnegative-degree
coefficients. Over a complete nontrivially normed field, any coefficient sequence with finite
principal part and a geometric bound is realized by a meromorphic vector germ.
-/

public noncomputable section

open Function HahnSeries
open scoped NNReal

namespace TauCeti.meromorphicGerms

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]

local notation "K" => meromorphicGerms 𝕜 0

/-- The vector of Laurent coefficients in degree `m` of a vector of meromorphic germs at zero. -/
def vectorLaurentCoeff (m : ℤ) : (ι → K) →ₗ[𝕜] (ι → 𝕜) :=
  LinearMap.pi fun i ↦
    { toFun := fun x ↦ (laurentSeries 0 (x i)).coeff m
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }

/-- Laurent coefficients of a vector germ are taken coordinate by coordinate. -/
@[simp]
theorem vectorLaurentCoeff_apply (m : ℤ) (x : ι → K) (i : ι) :
    vectorLaurentCoeff m x i = (laurentSeries 0 (x i)).coeff m := (rfl)

/-- A meromorphic vector germ is determined by all of its Laurent coefficient vectors. -/
theorem vectorLaurentCoeff_injective :
    Injective (fun x : ι → K ↦ fun m : ℤ ↦ vectorLaurentCoeff m x) := by
  intro x y h
  funext i
  apply laurentSeries_injective
  ext m
  simpa only [vectorLaurentCoeff_apply] using congrArg (fun c : ℤ → ι → 𝕜 ↦ c m i) h

/-- Embed a constant vector as a Laurent monomial germ of degree `m` at zero. -/
def vectorLaurentMonomial (m : ℤ) : (ι → 𝕜) →ₗ[𝕜] (ι → K) :=
  LinearMap.pi fun i ↦ (LinearMap.proj i).smulRight (coordinate (0 : 𝕜) ^ m)

/-- Evaluating a Laurent monomial vector germ gives the scaled coordinate power in each entry. -/
@[simp]
theorem vectorLaurentMonomial_apply (m : ℤ) (a : ι → 𝕜) (i : ι) :
    vectorLaurentMonomial m a i = a i • coordinate (0 : 𝕜) ^ m := (rfl)

/-- A Laurent monomial vector germ of degree `m` has coefficient `a` in degree `m` and zero
elsewhere. -/
@[simp]
theorem vectorLaurentCoeff_vectorLaurentMonomial (m n : ℤ) (a : ι → 𝕜) :
    vectorLaurentCoeff n (vectorLaurentMonomial m a) = if n = m then a else 0 := by
  ext i
  simp only [vectorLaurentCoeff_apply, vectorLaurentMonomial_apply, ite_apply, Pi.zero_apply]
  rw [coeff_laurentSeries_smul, map_zpow₀, laurentSeries_coordinate,
    ← RatFunc.single_zpow, coeff_single]
  split <;> simp

/-- The degree-`n` Laurent coefficient vector of a finite sum of Laurent monomial vector germs
over `S` is `v n` if `n ∈ S` and zero otherwise. -/
theorem vectorLaurentCoeff_sum_vectorLaurentMonomial (S : Finset ℤ) (v : ℤ → ι → 𝕜) (n : ℤ) :
    vectorLaurentCoeff n (∑ m ∈ S, vectorLaurentMonomial m (v m)) =
      if n ∈ S then v n else 0 := by
  rw [map_sum]
  simp only [vectorLaurentCoeff_vectorLaurentMonomial, Finset.sum_ite_eq]

/-- Every finite-dimensional meromorphic vector germ has vanishing Laurent coefficients below some
integer degree. -/
theorem exists_vectorLaurentCoeff_lower_bound [Finite ι] (x : ι → K) :
    ∃ N : ℕ, ∀ m < -(N : ℤ), vectorLaurentCoeff m x = 0 := by
  let := Fintype.ofFinite ι
  let L (i : ι) := (laurentSeries 0 (x i)).order
  refine ⟨∑ i, (L i).natAbs, fun m hm ↦ ?_⟩
  ext i
  have h := Finset.single_le_sum (f := fun i ↦ (L i).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hi : m < L i := by omega
  exact coeff_eq_zero_of_lt_order (x := laurentSeries 0 (x i)) hi

/-- The nonnegative Laurent coefficients of a meromorphic vector germ satisfy a geometric
growth bound. -/
theorem exists_weighted_vectorLaurentCoeff_bound [Fintype ι] (x : ι → K) :
    ∃ (r : 𝕜) (M : ℝ), 0 < ‖r‖ ∧ ∀ n : ℕ, ‖r ^ n • vectorLaurentCoeff n x‖ ≤ M := by
  choose M R hM hR hbound using fun i ↦ norm_coeff_laurentSeries_le_mul_pow (x i)
  have hMs : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ ↦ (hM i).le
  have hRs : 0 ≤ ∑ i, R i := Finset.sum_nonneg fun i _ ↦ (hR i).le
  let A := 1 + ∑ i, M i
  let B := 1 + ∑ i, R i
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one hMs
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one hRs
  have hbound' (n : ℕ) : ‖vectorLaurentCoeff n x‖ ≤ A * B ^ n := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (hbound i n).trans ?_
    have h₁ : M i ≤ A :=
      (Finset.single_le_sum (fun j _ ↦ (hM j).le) (Finset.mem_univ i)).trans (by simp [A])
    have h₂ : R i ≤ B :=
      (Finset.single_le_sum (fun j _ ↦ (hR j).le) (Finset.mem_univ i)).trans (by simp [B])
    exact mul_le_mul h₁ (pow_le_pow_left₀ (hR i).le h₂ n) (pow_nonneg (hR i).le _) hA.le
  obtain ⟨r, hr, hrB⟩ := NormedField.exists_norm_lt 𝕜 (inv_pos.mpr hB)
  refine ⟨r, A, hr, fun n ↦ ?_⟩
  rw [norm_smul, norm_pow]
  calc
    _ ≤ (B⁻¹) ^ n * (A * B ^ n) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg r) hrB.le n) (hbound' n)
        (norm_nonneg _) (by positivity)
    _ = A := by rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero n hB.ne'), mul_one]

/-- Over a complete field, any geometrically bounded sequence of nonnegative-degree coefficient
vectors is realized by a holomorphic vector germ at zero. -/
theorem exists_vector_of_weighted_laurentCoeff [Fintype ι] [CompleteSpace 𝕜] {r : 𝕜}
    (hr : 0 < ‖r‖) {c : ℕ → ι → 𝕜} {M : ℝ} (hc : ∀ n, ‖r ^ n • c n‖ ≤ M) :
    ∃ x : ι → K, (∀ m < 0, vectorLaurentCoeff m x = 0) ∧
      (∀ n : ℕ, vectorLaurentCoeff n x = c n) := by
  have h (i : ι) := exists_meromorphicGerm_with_laurentSeries_coeff_of_coeff_bound (a := (0 : 𝕜))
    (r := ‖r‖₊) hr (c := fun n ↦ c n i) (M := M) fun n ↦ by
      have hi := (norm_le_pi_norm (r ^ n • c n) i).trans (hc n)
      simpa [Pi.smul_apply, norm_smul, norm_pow, mul_comm] using hi
  choose x hneg hnat using h
  exact ⟨x, fun m hm ↦ funext fun i ↦ hneg i m hm, fun n ↦ funext fun i ↦ hnat i n⟩

/-- Over a complete field, any integer-indexed coefficient sequence with finite principal part and
a geometric growth bound on nonnegative degrees is realized by a meromorphic vector germ. -/
theorem exists_vector_of_laurentCoeff_bound [Fintype ι] [CompleteSpace 𝕜] {r : 𝕜} (hr : 0 < ‖r‖)
    {c : ℤ → ι → 𝕜} {N : ℕ} (hneg : ∀ m < -(N : ℤ), c m = 0) {M : ℝ}
    (hc : ∀ n : ℕ, ‖r ^ n • c n‖ ≤ M) :
    ∃ x : ι → K, ∀ m : ℤ, vectorLaurentCoeff m x = c m := by
  classical
  obtain ⟨x₀, hx₀neg, hx₀nat⟩ := exists_vector_of_weighted_laurentCoeff hr hc
  refine ⟨x₀ + ∑ k ∈ Finset.Ico (-(N : ℤ)) 0, vectorLaurentMonomial k (c k), fun m ↦ ?_⟩
  rw [map_add, vectorLaurentCoeff_sum_vectorLaurentMonomial]
  rcases lt_or_ge m 0 with hm | hm
  · rw [hx₀neg m hm, zero_add]
    split_ifs with hmem
    · rfl
    · rw [Finset.mem_Ico] at hmem
      exact (hneg m (by omega)).symm
  · have hm' : ¬ m ∈ Finset.Ico (-(N : ℤ)) 0 := by
      rw [Finset.mem_Ico]
      omega
    rw [ite_eq_right hm', add_zero, ← Int.toNat_of_nonneg hm, hx₀nat]

end TauCeti.meromorphicGerms
