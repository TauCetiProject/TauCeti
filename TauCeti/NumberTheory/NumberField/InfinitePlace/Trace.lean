/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Analysis.MeanInequalities
import Mathlib.RingTheory.Trace.Basic
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# The trace of a number field as a sum over its infinite places

The trace `Tr_{K/ℚ} x` is the sum of the images of `x` under the `[K : ℚ]` complex embeddings of
`K`. Grouping those embeddings by infinite place, a real place contributes its one real value and
a complex place `w` contributes `φ x + conj (φ x) = 2 Re (φ x)` for either embedding `φ` above it.
With the multiplicity `mult w`, `1` at a real and `2` at a complex place, this reads
`Tr_{K/ℚ} x = ∑_w mult w * Re (w.embedding x)`, the additive counterpart of Mathlib's
`NumberField.InfinitePlace.prod_eq_abs_norm`. If `K` is totally complex, every place counts
twice and the embeddings are real on the maximal real subfield `K⁺`, so for `a, b ∈ K⁺` the sum of
the `Re Φ_w(a) Re Φ_w(b)` over the infinite places `w` is `Tr_{K/ℚ}(ab) / 2`. For a totally real
field the same grouping gives the norm with its sign, `N_{K/ℚ} x = ∏_w τ_w x` over the real
embeddings `τ_w`.

## Main results

* `TauCeti.NumberField.algebraMap_trace_eq_sum_embeddings`: `Tr_{K/ℚ} x = ∑_φ φ x` over the complex
  embeddings `φ`.
* `Finset.sum_trace_mul_mul_eq_sum_embeddings`: the linear form
  `η ↦ ∑ᵢ Tr_{K/ℚ}(η bᵢ) ℓᵢ` is `η ↦ ∑_φ φ η * ∑ᵢ φ bᵢ * ℓᵢ`.
* `TauCeti.NumberField.sum_re_embeddings_eq_trace`: `∑_σ Re (σ x) = Tr_{K/ℚ} x`, over the complex
  embeddings `σ`.
* `TauCeti.NumberField.finrank_mul_abs_norm_rpow_le_trace`: the trace of an element nonnegative
  at every complex embedding bounds the field degree times the corresponding root of its absolute
  norm.
* `TauCeti.NumberField.InfinitePlace.sum_mult_mul_re_embedding_eq_trace`:
  `∑_w mult w * Re (w.embedding x) = Tr_{K/ℚ} x`.
* `TauCeti.NumberField.InfinitePlace.sum_re_embedding_mul_re_embedding_eq_trace_div_two`: for a
  totally complex `K` and `a, b ∈ K⁺`, `∑_w Re Φ_w(a) Re Φ_w(b) = Tr_{K/ℚ}(ab) / 2`.
* `TauCeti.NumberField.InfinitePlace.sum_embedding_of_isReal_eq_trace`: for a totally real field,
  `∑_w τ_w x = Tr_{K/ℚ} x` over the real embeddings `τ_w`.
* `TauCeti.NumberField.InfinitePlace.prod_embedding_of_isReal_eq_norm`: for a totally real field,
  the multiplicative counterpart `∏_w τ_w x = N_{K/ℚ} x`, with its sign.
-/

public section

open Finset NumberField NumberField.InfinitePlace

namespace TauCeti.NumberField

variable {K : Type*} [Field K]

section

variable [NumberField K]

/-- The trace of a number field over `ℚ` is the sum of its images under the complex
embeddings. -/
theorem algebraMap_trace_eq_sum_embeddings (x : K) :
    algebraMap ℚ ℂ (Algebra.trace ℚ K x) = ∑ φ : K →+* ℂ, φ x := by
  rw [trace_eq_sum_embeddings (E := ℂ)]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ ↦ rfl).symm

/-- **The trace as a sum over the complex embeddings**: `∑_σ Re (σ x)` is the trace `Tr_{K/ℚ} x`,
the real part of `algebraMap_trace_eq_sum_embeddings`. -/
theorem sum_re_embeddings_eq_trace (x : K) :
    ∑ σ : K →+* ℂ, (σ x).re = Algebra.trace ℚ K x := by
  have h := congr(Complex.re $(algebraMap_trace_eq_sum_embeddings x))
  rw [Complex.re_sum, eq_ratCast, Complex.ratCast_re] at h
  exact h.symm

namespace InfinitePlace

open scoped Classical in
/-- **The trace as a sum over the infinite places**: `∑_w mult w * Re (w.embedding x)` is the
trace `Tr_{K/ℚ} x`, where a real place counts once and a complex place twice. -/
theorem sum_mult_mul_re_embedding_eq_trace (x : K) :
    ∑ w : InfinitePlace K, (mult w : ℝ) * (w.embedding x).re = Algebra.trace ℚ K x := by
  rw [← sum_re_embeddings_eq_trace, ← Finset.sum_fiberwise univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  -- The embeddings above `w` are `w.embedding` and its conjugate, which have the same real part.
  have hφ (φ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
      (φ x).re = (w.embedding x).re := by
    rw [← (mem_filter.mp hφ).2]
    rcases embedding_mk_eq φ with h | h <;> simp [h]
  rw [Finset.sum_congr rfl hφ, Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]

/-- **The trace form on `K⁺` over the infinite places.** For a totally complex `K` and
`a, b ∈ K⁺`, `∑_v Re Φ_v(a) Re Φ_v(b) = Tr_{K/ℚ}(ab) / 2`, as every place counts twice in the
trace and `Φ_v` is real on `K⁺`. -/
theorem sum_re_embedding_mul_re_embedding_eq_trace_div_two [IsTotallyComplex K]
    (a b : maximalRealSubfield K) :
    ∑ v : InfinitePlace K, (v.embedding (a : K)).re * (v.embedding (b : K)).re =
      (Algebra.trace ℚ K (a * b) : ℝ) / 2 := by
  classical
  rw [← sum_mult_mul_re_embedding_eq_trace, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [IsTotallyComplex.mult_eq]

/-- **The trace of a totally real field as a sum over its real embeddings**: `∑_w τ_w x` is the
trace `Tr_{K/ℚ} x`, where `τ_w` is the real embedding of the place `w`. -/
theorem sum_embedding_of_isReal_eq_trace [IsTotallyReal K] (x : K) :
    ∑ w : InfinitePlace K, embedding_of_isReal (IsTotallyReal.isReal w) x =
      Algebra.trace ℚ K x := by
  classical
  rw [← sum_mult_mul_re_embedding_eq_trace]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [(IsTotallyReal.isReal w).mult_eq_one, Nat.cast_one, one_mul,
    ← embedding_of_isReal_apply (IsTotallyReal.isReal w), Complex.ofReal_re]

/-- **The norm of a totally real field as a product over its real embeddings**: `∏_w τ_w x` is
the norm `N_{K/ℚ} x`, with its sign, where `τ_w` is the real embedding of the place `w`. This is
the signed refinement of Mathlib's `NumberField.InfinitePlace.prod_eq_abs_norm` for totally real
fields. -/
theorem prod_embedding_of_isReal_eq_norm [IsTotallyReal K] (x : K) :
    ∏ w : InfinitePlace K, embedding_of_isReal (IsTotallyReal.isReal w) x =
      Algebra.norm ℚ x := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), algebraMap_norm_eq_prod_embeddings,
    Complex.ofReal_prod,
    ← Finset.prod_fiberwise univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  -- The only embedding above the real place `w` is `w.embedding`.
  have hφ (φ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
      φ x = embedding_of_isReal (IsTotallyReal.isReal w) x := by
    have hmk := (mem_filter.mp hφ).2
    rw [embedding_of_isReal_apply, ← hmk,
      embedding_mk_eq_of_isReal (isReal_mk_iff.mp (hmk ▸ IsTotallyReal.isReal w))]
  rw [Finset.prod_congr rfl hφ, Finset.prod_const, card_filter_mk_eq,
    (IsTotallyReal.isReal w).mult_eq_one, pow_one]

end InfinitePlace

end

open scoped ComplexOrder in
/-- If all complex images of `x` lie on the nonnegative real ray, the trace of `x` is at least
`[K : ℚ]` times the `[K : ℚ]`-th root of its absolute field norm. For an infinite extension,
both sides are zero. -/
theorem finrank_mul_abs_norm_rpow_le_trace [CharZero K] {x : K}
    (hreal : ∀ σ : K →+* ℂ, 0 ≤ σ x) :
    (Module.finrank ℚ K : ℝ) * |(Algebra.norm ℚ x : ℝ)| ^ (Module.finrank ℚ K : ℝ)⁻¹ ≤
      (Algebra.trace ℚ K x : ℝ) := by
  by_cases hfin : Module.Finite ℚ K
  swap
  · simp [Module.finrank_of_not_finite hfin, TauCeti.Algebra.trace_eq_zero_of_not_finite hfin]
  have : NumberField K := { to_finiteDimensional := hfin }
  have hn : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hweights : (0 : ℝ) < ∑ _ : K →+* ℂ, (1 : ℝ) := by simpa [Embeddings.card] using hn
  have hmean := Real.geom_mean_le_arith_mean univ (fun _ ↦ (1 : ℝ))
    (fun σ : K →+* ℂ ↦ ‖σ x‖) (by simp) hweights (fun _ _ ↦ norm_nonneg _)
  have hre (σ : K →+* ℂ) : (σ x).re = ‖σ x‖ := Complex.re_eq_norm.mpr (hreal σ)
  rw [← sum_re_embeddings_eq_trace, ← _root_.NumberField.prod_norm_embedding_eq_abs_norm, mul_comm]
  apply (le_div_iff₀ hn).mp
  simpa [Embeddings.card, hre] using hmean

end TauCeti.NumberField

namespace Finset

variable {K : Type*} [Field K] [NumberField K]

/-- The linear form `η ↦ ∑ᵢ Tr_{K/ℚ}(η bᵢ) ℓᵢ`, for a family `b` in `K` and complex
coefficients `ℓ`, written through the complex embeddings: it is `∑_φ φ η * ∑ᵢ φ bᵢ * ℓᵢ`. -/
theorem sum_trace_mul_mul_eq_sum_embeddings {ι : Type*} (s : Finset ι) (b : ι → K) (l : ι → ℂ)
    (η : K) : ∑ i ∈ s, (Algebra.trace ℚ K (η * b i) : ℂ) * l i =
      ∑ φ : K →+* ℂ, φ η * ∑ i ∈ s, φ (b i) * l i := by
  simp_rw [← eq_ratCast (algebraMap ℚ ℂ), TauCeti.NumberField.algebraMap_trace_eq_sum_embeddings,
    sum_mul, mul_sum, map_mul, mul_assoc]
  exact sum_comm

end Finset
