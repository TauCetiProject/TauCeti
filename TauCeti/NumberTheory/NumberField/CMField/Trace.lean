/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Discriminant
public import TauCeti.NumberTheory.NumberField.CMField.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.NumberField.Norm
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The trace of `x · conj x` in a CM field

Let `K` be a CM field with complex conjugation `x ↦ conj x` and maximal real subfield `K⁺`. Every
complex embedding `φ` of `K` satisfies `φ(conj x) = conj (φ(x))`, so `Tr_{K/ℚ}(x · conj x)` is the
sum of the squared absolute values `|φ(x)|²` over the complex embeddings of `K`, and is positive for
`x ≠ 0`: complex conjugation is a positive involution of `K`, and `(x, y) ↦ Tr_{K/ℚ}(x · conj y)` is
a positive definite rational form. Since `x · conj x` lies in `K⁺` and `[K : K⁺] = 2`,
`Tr_{K/ℚ}(x · conj x) = 2 Tr_{K⁺/ℚ}(x · conj x)`. For algebraic integers `x` and `y` the traces
`Tr_{K/ℚ}(x · conj y)` and `Tr_{K⁺/ℚ}(x · conj x)` are rational integers. The relative trace
`Tr_{K/K⁺}` is `x ↦ x + conj x`.

## Main results

* `NumberField.IsCMField.trace_mul_star_pos`: `0 < Tr_{K/ℚ}(x · conj x)` for `x ≠ 0`.
* `NumberField.IsCMField.trace_algebraMap_maximalRealSubfield`: `Tr_{K/ℚ}(y) = 2 Tr_{K⁺/ℚ}(y)`
  for `y ∈ K⁺`.
* `NumberField.IsCMField.coe_trace_maximalRealSubfield_eq_add_complexConj`: the relative trace
  `Tr_{K/K⁺}` is `x ↦ x + conj x`.
* `NumberField.IsCMField.exists_intCast_trace_mul_star` and
  `NumberField.IsCMField.exists_intCast_trace_maximalRealSubfield_mul_star`: integrality of the
  traces for algebraic integers.
-/

public section

namespace NumberField.IsCMField

variable {K : Type*} [Field K]

local notation3 "K⁺" => maximalRealSubfield K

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
  rw [TauCeti.Algebra.trace_algebraMap_tower, Algebra.IsQuadraticExtension.finrank_eq_two,
    two_nsmul, two_mul]

/-- The relative trace from `K` to `K⁺` is `x ↦ x + conj x`. -/
theorem coe_trace_maximalRealSubfield_eq_add_complexConj (x : K) :
    ((Algebra.trace K⁺ K x : K⁺) : K) = x + complexConj K x := by
  rw [← Algebra.algebraMap_ofSubsemiring_apply,
    Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K⁺ K (complexConj_ne_one K) x]

/-- `Tr_{K/ℚ}(x · conj x) = 2 Tr_{K⁺/ℚ}(x · conj x)`. -/
theorem trace_mul_star_eq_two_mul_trace_maximalRealSubfield (x : K) :
    Algebra.trace ℚ K (x * star x) =
      2 * Algebra.trace ℚ K⁺ ⟨x * star x, mul_star_mem_maximalRealSubfield x⟩ := by
  rw [← trace_algebraMap_maximalRealSubfield, Algebra.algebraMap_ofSubsemiring_apply]

/-- For algebraic integers `x` and `y` of a CM field, `Tr_{K/ℚ}(x · conj y)` is a rational
integer. -/
theorem exists_intCast_trace_mul_star {x y : K} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    ∃ n : ℤ, Algebra.trace ℚ K (x * star y) = n :=
  ⟨_, (Algebra.coe_trace_int ⟨_, hx.mul hy.star⟩).symm⟩

/-- For an algebraic integer `x` of a CM field, `Tr_{K⁺/ℚ}(x · conj x)` is a rational integer. -/
theorem exists_intCast_trace_maximalRealSubfield_mul_star {x : K} (hx : IsIntegral ℤ x) :
    ∃ n : ℤ, Algebra.trace ℚ K⁺ ⟨x * star x, mul_star_mem_maximalRealSubfield x⟩ = n := by
  have hy : IsIntegral ℤ (⟨x * star x, mul_star_mem_maximalRealSubfield x⟩ : K⁺) :=
    isIntegral_algebraMap_iff.mp <| by
      rw [Algebra.algebraMap_ofSubsemiring_apply]
      exact hx.mul hx.star
  exact ⟨_, (Algebra.coe_trace_int ⟨_, hy⟩).symm⟩

end NumberField.IsCMField

open Module NumberField NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] in
/-- Twisting the second argument of the trace pairing by complex conjugation preserves
the absolute Gram determinant, since the twisting map is an involution. -/
theorem Module.Basis.abs_det_traceForm_compRight_complexConj
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ E) :
    |(((Algebra.traceForm ℚ E).compRight
      ((complexConj E).restrictScalars ℚ).toLinearMap).toMatrix b).det| =
      |Algebra.discr ℚ b| := by
  let f := ((complexConj E).restrictScalars ℚ).toLinearMap
  have hf : f * f = 1 := LinearMap.ext fun x ↦ complexConj_apply_apply E x
  have hd : |LinearMap.det f| = 1 := by
    rw [← abs_one (α := ℚ), ← sq_eq_sq_iff_abs_eq_abs, sq, ← map_mul, hf, map_one, one_pow]
  rw [LinearMap.BilinForm.toMatrix_compRight, Matrix.det_mul, abs_mul,
    LinearMap.det_toMatrix, hd, mul_one, Algebra.discr_def, Algebra.traceMatrix_of_basis]

namespace TauCeti.NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- If all conjugates of `x` have nonnegative real part, the trace of
`star a * a * x` is at most the product of the traces of `star a * a` and `x`. -/
theorem trace_star_mul_mul_le {x : E} (hx : ∀ σ : E →+* ℂ, 0 ≤ (σ x).re) (a : E) :
    Algebra.trace ℚ E (star a * a * x) ≤
      Algebra.trace ℚ E (a * star a) * Algebra.trace ℚ E x := by
  rw [← Rat.cast_le (K := ℝ), Rat.cast_mul, mul_comm a (star a)]
  simp only [← TauCeti.NumberField.sum_re_embeddings_eq_trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ hσ ↦ ?_
  rw [map_mul, σ.map_star_mul_self, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun τ _ ↦ hx τ) hσ) (sq_nonneg _)

end TauCeti.NumberField.IsCMField
