/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# The trace of `x · conj x` in a CM field

Let `K` be a CM field with complex conjugation `x ↦ conj x` and maximal real subfield `K⁺`. Every
complex embedding `φ` of `K` satisfies `φ(conj x) = conj (φ(x))`, so `Tr_{K/ℚ}(x · conj x)` is the
sum of the squared absolute values `|φ(x)|²` over the complex embeddings of `K`, and is positive for
`x ≠ 0`: complex conjugation is a positive involution of `K`, and `(x, y) ↦ Tr_{K/ℚ}(x · conj y)` is
a positive definite rational form. Since `x · conj x` lies in `K⁺` and `[K : K⁺] = 2`,
`Tr_{K/ℚ}(x · conj x) = 2 Tr_{K⁺/ℚ}(x · conj x)`. For algebraic integers `x` and `y` the traces
`Tr_{K/ℚ}(x · conj y)` and `Tr_{K⁺/ℚ}(x · conj x)` are rational integers.

## Main results

* `NumberField.IsCMField.trace_mul_star_pos`: `0 < Tr_{K/ℚ}(x · conj x)` for `x ≠ 0`.
* `NumberField.IsCMField.mul_star_mem_maximalRealSubfield`: `x · conj x ∈ K⁺`.
* `NumberField.IsCMField.trace_algebraMap_maximalRealSubfield`: `Tr_{K/ℚ}(y) = 2 Tr_{K⁺/ℚ}(y)`
  for `y ∈ K⁺`.
* `NumberField.IsCMField.exists_intCast_trace_mul_star` and
  `NumberField.IsCMField.exists_intCast_trace_maximalRealSubfield_mul_star`: integrality of the
  traces for algebraic integers.
-/

public section

namespace NumberField.IsCMField

variable {K : Type*} [Field K]

local notation3 "K⁺" => maximalRealSubfield K

section IsIntegral

variable [CharZero K] [IsCMField K] [Algebra.IsIntegral ℚ K]

/-- `x · conj x` lies in the maximal real subfield. -/
theorem mul_star_mem_maximalRealSubfield (x : K) : x * star x ∈ K⁺ := by
  rw [← complexConj_eq_self_iff, ← star_eq_complexConj, star_mul, star_star, mul_comm]

/-- The conjugate of an algebraic integer of a CM field is an algebraic integer. -/
theorem _root_.IsIntegral.star {x : K} (hx : IsIntegral ℤ x) : IsIntegral ℤ (star x) := by
  rw [star_eq_complexConj]
  exact hx.map ((complexConj K).toAlgHom.restrictScalars ℤ)

end IsIntegral

variable [NumberField K] [IsCMField K]

/-- **Complex conjugation of a CM field is a positive involution**: `Tr_{K/ℚ}(x · conj x)` is
positive for `x ≠ 0`, being the sum of the `|φ(x)|²` over the complex embeddings `φ`. -/
theorem trace_mul_star_pos {x : K} (hx : x ≠ 0) : 0 < Algebra.trace ℚ K (x * star x) := by
  have hσ (σ : K →ₐ[ℚ] ℂ) : σ (x * star x) = ((Complex.normSq (σ x) : ℝ) : ℂ) := by
    rw [map_mul, star_eq_complexConj, ← AlgHom.coe_toRingHom,
      complexEmbedding_complexConj, Complex.mul_conj]
  have h : ((Algebra.trace ℚ K (x * star x) : ℝ) : ℂ) =
      ((∑ σ : K →ₐ[ℚ] ℂ, Complex.normSq (σ x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ hσ σ
  rw [← Rat.cast_pos (K := ℝ), Complex.ofReal_injective h]
  have : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  exact Finset.sum_pos (fun σ _ ↦ Complex.normSq_pos.mpr ((map_ne_zero σ).mpr hx))
    Finset.univ_nonempty

/-- `Tr_{K/ℚ}(x · conj x)` is nonnegative. -/
theorem trace_mul_star_nonneg (x : K) : 0 ≤ Algebra.trace ℚ K (x * star x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (trace_mul_star_pos hx).le

/-- The trace from `K` of an element of the maximal real subfield `K⁺` is twice its trace from
`K⁺`, since `[K : K⁺] = 2`. -/
theorem trace_algebraMap_maximalRealSubfield (y : K⁺) :
    Algebra.trace ℚ K (algebraMap K⁺ K y) = 2 * Algebra.trace ℚ K⁺ y := by
  rw [← Algebra.trace_trace (S := K⁺), Algebra.trace_algebraMap,
    Algebra.IsQuadraticExtension.finrank_eq_two, map_nsmul, two_nsmul, two_mul]

/-- `Tr_{K/ℚ}(x · conj x) = 2 Tr_{K⁺/ℚ}(x · conj x)`. -/
theorem trace_mul_star_eq_two_mul_trace_maximalRealSubfield (x : K) :
    Algebra.trace ℚ K (x * star x) =
      2 * Algebra.trace ℚ K⁺ ⟨x * star x, mul_star_mem_maximalRealSubfield x⟩ := by
  rw [← trace_algebraMap_maximalRealSubfield, Algebra.algebraMap_ofSubsemiring_apply]

/-- For algebraic integers `x` and `y` of a CM field, `Tr_{K/ℚ}(x · conj y)` is a rational
integer. -/
theorem exists_intCast_trace_mul_star {x y : K} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    ∃ n : ℤ, Algebra.trace ℚ K (x * star y) = n := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := ℚ) (hx.mul hy.star))
  exact ⟨n, by rw [← hn, eq_intCast]⟩

/-- For an algebraic integer `x` of a CM field, `Tr_{K⁺/ℚ}(x · conj x)` is a rational integer. -/
theorem exists_intCast_trace_maximalRealSubfield_mul_star {x : K} (hx : IsIntegral ℤ x) :
    ∃ n : ℤ, Algebra.trace ℚ K⁺ ⟨x * star x, mul_star_mem_maximalRealSubfield x⟩ = n := by
  have hy : IsIntegral ℤ (⟨x * star x, mul_star_mem_maximalRealSubfield x⟩ : K⁺) :=
    isIntegral_algebraMap_iff.mp <| by
      rw [Algebra.algebraMap_ofSubsemiring_apply]
      exact hx.mul hx.star
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hy)
  exact ⟨n, by rw [← hn, eq_intCast]⟩

end NumberField.IsCMField
