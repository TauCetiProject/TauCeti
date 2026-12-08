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
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# The trace of a number field as a sum over its infinite places

The trace `Tr_{K/ℚ} x` is the sum of the images of `x` under the `[K : ℚ]` complex embeddings of
`K`. Grouping those embeddings by infinite place, a real place contributes its one real value and
a complex place `w` contributes `φ x + conj (φ x) = 2 Re (φ x)` for either embedding `φ` above it.
With the multiplicity `mult w`, `1` at a real and `2` at a complex place, this reads
`Tr_{K/ℚ} x = ∑_w mult w * Re (w.embedding x)`, the additive counterpart of Mathlib's
`NumberField.InfinitePlace.prod_eq_abs_norm`. The same grouping gives the norm with its sign: a
real place contributes the value `τ_w x` of its real embedding and a complex place the square
`w x ^ 2`, so for a totally real field `N_{K/ℚ} x = ∏_w τ_w x` over the real embeddings `τ_w`.

## Main results

* `NumberField.InfinitePlace.filter_mk_eq_pair`: the complex embeddings above an infinite place `w`
  are `w.embedding` and its conjugate.
* `TauCeti.NumberField.algebraMap_trace_eq_sum_embeddings`: `Tr_{K/ℚ} x = ∑_φ φ x` over the complex
  embeddings `φ`.
* `TauCeti.NumberField.sum_re_embeddings_eq_trace`: `∑_σ Re (σ x) = Tr_{K/ℚ} x`, over the complex
  embeddings `σ`.
* `TauCeti.NumberField.finrank_mul_abs_norm_rpow_le_trace`: the trace of an element nonnegative
  at every complex embedding bounds the field degree times the corresponding root of its absolute
  norm.
* `TauCeti.NumberField.InfinitePlace.sum_mult_mul_re_embedding_eq_trace`:
  `∑_w mult w * Re (w.embedding x) = Tr_{K/ℚ} x`.
* `TauCeti.NumberField.InfinitePlace.sum_embedding_of_isReal_eq_trace`: for a totally real field,
  `∑_w τ_w x = Tr_{K/ℚ} x` over the real embeddings `τ_w`.
* `TauCeti.NumberField.InfinitePlace.ratCast_norm_eq_prod_dite`: the signed product formula,
  `N_{K/ℚ} x = ∏_w (τ_w x if w is real, w x ^ 2 if w is complex)`, and
  `TauCeti.NumberField.InfinitePlace.prod_embedding_of_isReal_eq_norm`: its totally real case
  `∏_w τ_w x = N_{K/ℚ} x`.
-/

public section

open Finset NumberField NumberField.InfinitePlace

namespace NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- The complex embeddings above an infinite place `w` are `w.embedding` and its conjugate. At a
real place the two coincide, see `NumberField.InfinitePlace.conjugate_embedding_eq_of_isReal`. -/
theorem filter_mk_eq_pair (w : InfinitePlace K) :
    ({φ | InfinitePlace.mk φ = w} : Finset (K →+* ℂ)) =
      {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
  ext φ
  rw [mem_filter, ← mk_embedding w, mk_eq_iff, mk_embedding]
  simp only [mem_univ, true_and, mem_insert, mem_singleton, ComplexEmbedding.conjugate]
  exact or_congr_right ((star_eq_iff_star_eq (r := φ)).trans eq_comm)

end NumberField.InfinitePlace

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

open scoped Classical in
/-- **The signed product formula.** The norm `N_{K/ℚ}(x)` is the product over the infinite places
of the value `τ_w x` of the real embedding at a real place `w` and of `w x ^ 2` at a complex place,
and not merely its absolute value as in Mathlib's `NumberField.InfinitePlace.prod_eq_abs_norm`: a
real place has a single embedding above it, and a complex place contributes a conjugate pair, whose
product is a square. -/
theorem ratCast_norm_eq_prod_dite (x : K) :
    ((Algebra.norm ℚ x : ℚ) : ℝ) =
      ∏ w : InfinitePlace K, if hw : w.IsReal then embedding_of_isReal hw x else w x ^ 2 := by
  -- Compare in `ℂ`, where the norm is the product over the embeddings, grouped by place.
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), algebraMap_norm_eq_prod_embeddings,
    Complex.ofReal_prod, ← Finset.prod_fiberwise univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  -- The embeddings above `w` are `w.embedding` and its conjugate.
  rw [filter_mk_eq_pair]
  by_cases hw : w.IsReal
  · -- At a real place they coincide.
    rw [conjugate_embedding_eq_of_isReal hw, pair_eq_singleton, prod_singleton]
    simp only [hw, ↓reduceDIte, embedding_of_isReal_apply]
  · -- At a complex place they form a conjugate pair, with product `‖w.embedding x‖ ^ 2 = w x ^ 2`.
    rw [prod_pair fun h ↦ hw (isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr h.symm)),
      ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_embedding_eq]
    simp only [hw, ↓reduceDIte, Complex.ofReal_pow]

/-- **The norm of a totally real field as a product over its real embeddings**: `∏_w τ_w x` is
the norm `N_{K/ℚ} x`, with its sign, where `τ_w` is the real embedding of the place `w`. This is
the totally real case of `ratCast_norm_eq_prod_dite`. -/
theorem prod_embedding_of_isReal_eq_norm [IsTotallyReal K] (x : K) :
    ∏ w : InfinitePlace K, embedding_of_isReal (IsTotallyReal.isReal w) x =
      Algebra.norm ℚ x := by
  rw [ratCast_norm_eq_prod_dite]
  simp [IsTotallyReal.isReal]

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
