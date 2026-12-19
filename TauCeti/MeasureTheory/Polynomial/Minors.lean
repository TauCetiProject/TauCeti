/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Polynomial.Norm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.Module.Submodule.IntegralVectors
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Determinant minors of polynomial families

The coordinates are all maximal minors of the matrix whose columns
are the given vectors. We allow repeated row indices. Those minors
are zero and do not affect the norm.
-/

@[expose] public section

open Set Polynomial Module

namespace TauCeti.Polynomial

variable {ι : Type*} {k d : ℕ}

/-- All determinants formed by selecting `k` rows of a list of `k` columns. -/
noncomputable def minors (v : Fin k → ι → ℝ) (r : Fin k → ι) : ℝ :=
  (Matrix.of (fun i j ↦ v j (r i))).det

/-- Taking minors multiplies the degree bound by the number of columns. -/
theorem isPolynomialPath_minors {v : ℝ → Fin k → ι → ℝ}
    (hv : ∀ j, IsPolynomialPath d (fun t ↦ v t j)) :
    IsPolynomialPath (k * d) (fun t ↦ minors (v t)) := by
  refine ⟨fun r ↦ ?_⟩
  choose p hd he using fun (i j : Fin k) ↦ (hv j).exists_polynomial (r i)
  let M := Matrix.of p
  refine ⟨M.det, ?_, fun t ↦ ?_⟩
  · simpa using Matrix.natDegree_det_le_of_natDegree_le M (fun _ ↦ d) hd
  change evalRingHom t M.det = _
  rw [RingHom.map_det]
  unfold minors
  congr 1
  ext i j
  exact he i j t

/-- Some maximal minor is nonzero exactly when the columns are independent.
Only the number of columns needs to be finite. -/
theorem minors_ne_zero_iff {v : Fin k → ι → ℝ} :
    minors v ≠ 0 ↔ LinearIndependent ℝ v := by
  classical
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Function.ne_iff.mp h
    let A := Matrix.of (fun i j ↦ v j (r i))
    have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr hr
    let L : (ι → ℝ) →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi fun i ↦ LinearMap.proj (r i)
    apply LinearIndependent.of_comp L
    exact Matrix.linearIndependent_col_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hA)
  intro hv
  have htop := span_flip_eq_top_iff_linearIndependent.mpr hv
  obtain ⟨s, hs, he, hi⟩ := exists_linearIndependent ℝ (range (flip v))
  let b : Basis s ℝ (Fin k → ℝ) := Basis.mk hi (by simp [he, htop])
  have : Fintype s := FiniteDimensional.fintypeBasisIndex b
  have hc : Fintype.card s = k := by
    rw [← finrank_eq_card_basis b, finrank_pi, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hc).symm
  choose r hr using fun i : Fin k ↦ hs (e i).property
  let A := Matrix.of (fun i j ↦ v j (r i))
  have hrow : A.row = Subtype.val ∘ e := by
    funext i
    exact hr i
  have hA : LinearIndependent ℝ A.row := hrow.symm ▸ hi.comp _ e.injective
  have hunit := (Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hA)
  exact fun heq ↦ hunit.ne_zero (congrFun heq r)

/-- A vector with integer coordinates. -/
abbrev IsIntegralVector (v : ι → ℝ) : Prop :=
  v ∈ Submodule.integralVectors ℤ (fun i : ι ↦ (LinearMap.proj i : (ι → ℝ) →ₗ[ℤ] ℝ))

/-- Maximal minors of integral columns are integral. -/
theorem isIntegralVector_minors {v : Fin k → ι → ℝ} (h : ∀ i, IsIntegralVector (v i)) :
    IsIntegralVector (minors v) := by
  simp only [IsIntegralVector, Submodule.mem_integralVectors_iff] at h ⊢
  intro r
  have hz (i j : Fin k) : ∃ z : ℤ, (z : ℝ) = v j (r i) :=
    h j (r i)
  choose p hp using hz
  let M := Matrix.of p
  refine ⟨M.det, ?_⟩
  change Int.castRingHom ℝ M.det = _
  rw [RingHom.map_det]
  unfold minors
  congr 1
  ext i j
  exact hp i j

variable [Fintype ι]

/-- The maximum norm of an integral vector is a natural number. -/
theorem IsIntegralVector.exists_nat_norm {v : ι → ℝ} (h : IsIntegralVector v) :
    ∃ n : ℕ, ‖v‖ = n := by
  by_cases hz : v = 0
  · exact ⟨0, by simp [hz]⟩
  obtain ⟨i, hi⟩ := exists_norm_eq_of_ne_zero hz
  rw [IsIntegralVector, Submodule.mem_integralVectors_iff] at h
  obtain ⟨z, he⟩ : ∃ z : ℤ, (z : ℝ) = v i := h i
  exact ⟨z.natAbs, by rw [← hi, ← he]; simp⟩

/-- Every integral basis has some minor of absolute value at least one. -/
theorem one_le_norm_minors {v : Fin k → ι → ℝ} (h : ∀ i, IsIntegralVector (v i))
    (hv : LinearIndependent ℝ v) : 1 ≤ ‖minors v‖ := by
  obtain ⟨n, hn⟩ := (isIntegralVector_minors h).exists_nat_norm
  have hn' := norm_pos_iff.mpr (minors_ne_zero_iff.mpr hv)
  rw [hn] at hn' ⊢
  exact_mod_cast Nat.succ_le_of_lt (show 0 < n by exact_mod_cast hn')

/-- A one-column minor is a coordinate of the vector. -/
theorem norm_minors_singleton_le (x : ι → ℝ) :
    ‖minors (fun _ : Fin 1 ↦ x)‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro r
  rw [minors, Matrix.det_fin_one]
  exact norm_le_pi_norm x (r 0)

/-- Expansion along a new column bounds the increase in the norm of minors. -/
theorem norm_minors_cons_le (x : ι → ℝ) (v : Fin k → ι → ℝ) :
    ‖minors (Fin.cons x v)‖ ≤ (k + 1 : ℝ) * (‖x‖ * ‖minors v‖) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro r
  rw [minors, Matrix.det_succ_column_zero]
  apply (norm_sum_le _ _).trans
  rw [show (k + 1 : ℝ) * (‖x‖ * ‖minors v‖) =
      ∑ _ : Fin (k + 1), ‖x‖ * ‖minors v‖ by simp]
  apply Finset.sum_le_sum
  intro i _
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Matrix.of_apply,
    Fin.cons_zero]
  apply mul_le_mul (norm_le_pi_norm x _) _ (norm_nonneg _) (norm_nonneg _)
  exact norm_le_pi_norm (minors v) (r ∘ i.succAbove)

omit [Fintype ι] in
/-- The determinant of a change of basis relates the minors after every
linear transformation, including singular transformations. -/
theorem exists_minors_eq_smul {v w : Fin k → ι → ℝ}
    (h : range w ⊆ Submodule.span ℝ (range v)) :
    ∃ c : ℝ, ∀ T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), minors (T ∘ w) = c • minors (T ∘ v) := by
  choose p hp using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (h (mem_range_self i))
  let B := Matrix.of fun i j ↦ p j i
  refine ⟨B.det, fun T ↦ ?_⟩
  ext r
  have he : Matrix.of (fun i j ↦ T (w j) (r i)) =
      Matrix.of (fun i j ↦ T (v j) (r i)) * B := by
    ext i j
    simp [← hp j, Matrix.mul_apply, B, map_sum, map_smul, Finset.sum_apply, mul_comm]
  simp only [minors, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rw [he, Matrix.det_mul, mul_comm]

/-- A linear transformation preserves the comparison between the norms
of minors when the second family lies in the span of the first. -/
theorem norm_minors_le_of_le {v w : Fin k → ι → ℝ}
    (h : range w ⊆ Submodule.span ℝ (range v)) (hle : ‖minors v‖ ≤ ‖minors w‖)
    (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    ‖minors (T ∘ v)‖ ≤ ‖minors (T ∘ w)‖ := by
  by_cases hv : LinearIndependent ℝ v
  · obtain ⟨c, hc⟩ := exists_minors_eq_smul h
    have he : minors w = c • minors v := hc LinearMap.id
    rw [he, norm_smul] at hle
    have h1 := one_le_of_le_mul_right₀ (norm_pos_iff.mpr (minors_ne_zero_iff.mpr hv)) hle
    rw [hc, norm_smul]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have hz : minors (T ∘ v) = 0 := by
    by_contra hne
    exact hv (LinearIndependent.of_comp T (minors_ne_zero_iff.mp hne))
  rw [hz, norm_zero]
  exact norm_nonneg _

end TauCeti.Polynomial
