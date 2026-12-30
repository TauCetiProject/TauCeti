/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# Traces along radical extensions

Let `L = E(α)` be a field extension with `α ^ n ∈ E`. The powers `α ^ j` with `0 ≤ j < n` span `L`
over `E`, and the traces `Tr(z α ^ (-j))` give an explicit expression of `n z` through them. No root
of unity is assumed to lie in `E`, and `n` may exceed the degree of `L / E`.

## Main results

* `TauCeti.sum_trace_mul_pow_eq`: `∑_{0 ≤ j < n} Tr(z α ^ (-j)) α ^ j = n z`.
-/

public section

open IntermediateField

namespace TauCeti

variable {E L : Type*} [Field E] [Field L] [Algebra E L] {n : ℕ} {α : L} {a : E}

/-- The case of `TauCeti.sum_trace_mul_pow_eq` where `L / E` is separable. -/
private theorem sum_trace_mul_pow_eq_of_isSeparable [FiniteDimensional E L]
    [Algebra.IsSeparable E L] (hα : α ^ n = algebraMap E L a) (hα0 : α ≠ 0) (htop : E⟮α⟯ = ⊤)
    (z : L) : ∑ j ∈ Finset.range n, algebraMap E L (Algebra.trace E L (z * (α ^ j)⁻¹)) * α ^ j =
      n * z := by
  classical
  -- Over an algebraic closure `M` of `L` the trace is the sum over the embeddings of `L`.
  let M := AlgebraicClosure L
  let ι := IsScalarTower.toAlgHom E L M
  apply (algebraMap L M).injective
  have htr (y : L) : algebraMap L M (algebraMap E L (Algebra.trace E L y)) =
      ∑ σ : L →ₐ[E] M, σ y := by
    rw [← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings M]
  simp only [map_sum, map_mul (algebraMap L M), htr, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single ι]
  · simp [ι, hα0, nsmul_eq_mul]
  · intro σ _ hσ
    -- The terms with `σ ≠ ι` form a geometric sum of powers of the root of unity `α / σ α ≠ 1`.
    have hσα : σ α ≠ 0 := by simpa using hα0
    have hne : ι α / σ α ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq hσα]
      exact fun h ↦ hσ (IntermediateField.algHom_ext_of_adjoin_eq_top htop (by simp [h]))
    have hpow : (ι α / σ α) ^ n = 1 := by
      rw [div_pow, ← map_pow, ← map_pow, hα, AlgHom.commutes, AlgHom.commutes, div_self]
      rw [← AlgHom.commutes σ, ← hα, map_pow]
      exact pow_ne_zero n hσα
    have hgeom : ∑ j ∈ Finset.range n, (ι α / σ α) ^ j = 0 := by
      rw [geom_sum_eq hne, hpow, sub_self, zero_div]
    calc _ = ∑ j ∈ Finset.range n, σ z * (ι α / σ α) ^ j := Finset.sum_congr rfl fun j _ ↦ by
          rw [map_mul, map_inv₀, map_pow, map_pow, div_pow, IsScalarTower.toAlgHom_apply]
          ring
      _ = 0 := by rw [← Finset.mul_sum, hgeom, mul_zero]
  · simp

/-- **Trace decomposition along a radical extension.** If `L = E(α)` with `α ≠ 0` and `α ^ n ∈ E`,
then `n z` is the sum of the `Tr(z α ^ (-j)) α ^ j`, `0 ≤ j < n`. If `L / E` is inseparable, both
sides are zero. -/
theorem sum_trace_mul_pow_eq (hα : α ^ n = algebraMap E L a) (hα0 : α ≠ 0) (htop : E⟮α⟯ = ⊤)
    (z : L) : ∑ j ∈ Finset.range n, algebraMap E L (Algebra.trace E L (z * (α ^ j)⁻¹)) * α ^ j =
      n * z := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hint : IsIntegral E α := .of_pow hn (hα ▸ isIntegral_algebraMap)
  have : FiniteDimensional E L := by
    have := adjoin.finiteDimensional hint
    rw [htop] at this
    exact .equiv topEquiv.toLinearEquiv
  by_cases hsep : Algebra.IsSeparable E L
  · exact sum_trace_mul_pow_eq_of_isSeparable hα hα0 htop z
  -- If `n ≠ 0` in `E`, then `α` is a root of the separable polynomial `X ^ n - a`.
  have hn0 : (n : E) = 0 := by
    by_contra hn0
    have ha : a ≠ 0 := by
      rintro rfl
      exact pow_ne_zero n hα0 (hα.trans (map_zero _))
    have hsα : IsSeparable E α := (Polynomial.separable_X_pow_sub_C a hn0 ha).of_dvd
      (minpoly.dvd E α (by simp [hα]))
    have := (isSeparable_adjoin_simple_iff_isSeparable E L).2 hsα
    rw [htop] at this
    exact hsep (.of_algHom E ↥(⊤ : IntermediateField E L) topEquiv.symm.toAlgHom)
  rw [Algebra.trace_eq_zero_of_not_isSeparable hsep, ← map_natCast (algebraMap E L), hn0]
  simp

end TauCeti
