/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Analysis.Polynomial.Discriminant.Bound
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Discriminant bounds from an integral generator of a number field

Let `α` be an algebraic integer that generates the number field `K` over `ℚ`. By the index formula,
the discriminant of the minimal polynomial of `α` is the field discriminant times the square of a
positive integer. So it bounds the field discriminant, and so do the absolute values of the
conjugates of `α`.

## Main results

* `IsIntegral.abs_discr_le_abs_discr_minpoly`: `|d_K| ≤ |disc (minpoly ℤ α)|`.
* `IsIntegral.abs_discr_minpoly_le_two_mul_pow_of_forall_norm_le`: if `‖φ α‖ ≤ r` for every
  complex embedding `φ`, then `|disc (minpoly ℤ α)| ≤ (2 * r) ^ (n * (n - 1))`, where `n` is the
  degree of `minpoly ℤ α`.
* `IsIntegral.abs_discr_le_two_mul_pow_of_forall_norm_le`: if `‖φ α‖ ≤ r` for every complex
  embedding `φ`, then `|d_K| ≤ (2 * r) ^ (d * (d - 1))`, where `d = [K : ℚ]`.
-/

public section

open Module Polynomial

open NumberField

namespace IsIntegral

variable {K : Type*} [Field K] [NumberField K] {α : K}

/-- If `α` is an algebraic integer with `ℚ[α] = K`, then the absolute value of the discriminant of
`K` is at most that of the discriminant of the minimal polynomial of `α` over `ℤ`. -/
theorem abs_discr_le_abs_discr_minpoly (hα : IsIntegral ℤ α)
    (htop : Algebra.adjoin ℚ {α} = ⊤) : |discr K| ≤ |(minpoly ℤ α).discr| := by
  let θ : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨⟨α, hα⟩, htop⟩
  have hθ : ((θ.val : 𝓞 K) : K) = α := rfl
  have h : (minpoly ℤ α).discr = (θ.index : ℤ) ^ 2 * discr K := by
    rw [← θ.discr_minpoly_eq_index_sq_mul_discr, ← RingOfIntegers.minpoly_coe, hθ]
  rw [h, abs_mul, abs_pow, Nat.abs_cast]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (mod_cast θ.index_pos))

/-- If `α` is an algebraic integer in a number field `K` and `‖φ α‖ ≤ r` for every complex
embedding `φ` of `K`, then `|disc (minpoly ℤ α)| ≤ (2 * r) ^ (n * (n - 1))`, where `n` is the degree
of `minpoly ℤ α`. -/
theorem abs_discr_minpoly_le_two_mul_pow_of_forall_norm_le (hα : IsIntegral ℤ α) {r : ℝ}
    (hr : ∀ φ : K →+* ℂ, ‖φ α‖ ≤ r) :
    |((minpoly ℤ α).discr : ℝ)| ≤
      (2 * r) ^ ((minpoly ℤ α).natDegree * ((minpoly ℤ α).natDegree - 1)) := by
  have hmon := (minpoly.monic hα).map (algebraMap ℤ ℂ)
  have hmapQ : (minpoly ℚ α).map (algebraMap ℚ ℂ) = (minpoly ℤ α).map (algebraMap ℤ ℂ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq]
  have hroots : ∀ x ∈ ((minpoly ℤ α).map (algebraMap ℤ ℂ)).roots, ‖x‖ ≤ r := fun x hx ↦ by
    rw [← hmapQ] at hx
    obtain ⟨φ, rfl⟩ := (NumberField.mem_roots_map_minpoly_iff α x).mp hx
    exact hr φ
  have hbound := (IsAlgClosed.splits ((minpoly ℤ α).map (algebraMap ℤ ℂ))).norm_discr_le hroots
  have hdiscr : ‖((minpoly ℤ α).map (algebraMap ℤ ℂ)).discr‖ = |((minpoly ℤ α).discr : ℝ)| := by
    rw [(minpoly.monic hα).discr_map, eq_intCast, Complex.norm_intCast]
  rwa [hmon.leadingCoeff, norm_one, one_pow, one_mul, (minpoly.monic hα).natDegree_map,
    hdiscr] at hbound

/-- If `α` is an algebraic integer with `ℚ[α] = K` and `‖φ α‖ ≤ r` for every complex embedding
`φ` of `K`, then `|d_K| ≤ (2 * r) ^ (d * (d - 1))`, where `d = [K : ℚ]`. -/
theorem abs_discr_le_two_mul_pow_of_forall_norm_le (hα : IsIntegral ℤ α)
    (htop : Algebra.adjoin ℚ {α} = ⊤) {r : ℝ} (hr : ∀ φ : K →+* ℂ, ‖φ α‖ ≤ r) :
    |(discr K : ℝ)| ≤ (2 * r) ^ (finrank ℚ K * (finrank ℚ K - 1)) := by
  have hdeg : (minpoly ℤ α).natDegree = finrank ℚ K := by
    let θ : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨⟨α, hα⟩, htop⟩
    have hθ : ((θ.val : 𝓞 K) : K) = α := rfl
    rw [← θ.natDegree_minpoly, ← RingOfIntegers.minpoly_coe, hθ]
  rw [← hdeg]
  refine le_trans ?_ (abs_discr_minpoly_le_two_mul_pow_of_forall_norm_le hα hr)
  exact_mod_cast abs_discr_le_abs_discr_minpoly hα htop

end IsIntegral
