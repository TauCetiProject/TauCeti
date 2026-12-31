/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Regular
public import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Positive
import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Positive

/-!
# Uniform and regular models at the symmetric group specialization

When `q = q⁻¹`, the interval of positive Markov parameters collapses to the regular
character. The other traces are uniform product states on a finite alphabet of a single
sign. A nonzero integer `d` records the sign and the number of letters simultaneously.
The value on a rescaled crossing is `q * z = 1 / d`, so the same models work at both
`q = 1` and `q = -1`.

This is the Markov family in the symmetric group specialization of the signed model
of Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke
algebra*, §§1.6–1.7 and the remark after Theorem 1.1.
-/

public section

namespace TauCeti.InfiniteTypeAHeckeAlgebra

open TypeAHeckeAlgebra (toInfinite groupAlgebraEquiv atomicTrace)
open scoped ComplexOrder

/-- The uniform signed atomic trace for the discrete parameter indexed by `d`, over any
field in which the alphabet size is invertible. -/
theorem ocneanuTrace_toInfinite_eq_atomicTrace_of_sq_eq_one
    {K : Type*} [Field K] {q : Kˣ} {z : K} (hQ : (q : K) ^ 2 = 1)
    {d : ℤ} (hd : (d : K) ≠ 0) (hz : (q : K) * z = (d : K)⁻¹)
    {n : ℕ} (x : TypeAHeckeAlgebra K q n) :
    ocneanuTrace K q z (toInfinite K q n x) =
      atomicTrace (fun _ : Fin d.natAbs ↦ 0 < d) q (fun _ ↦ (d.natAbs : K)⁻¹) n x := by
  have hd₀ : d ≠ 0 := fun h ↦ hd (by rw [h, Int.cast_zero])
  symm
  apply TypeAHeckeAlgebra.atomicTrace_eq_ocneanuTrace
  · have h : (d.natAbs : K) ≠ 0 := by
      rcases hd₀.lt_or_gt with h | h
      · simpa [abs_of_neg h] using hd
      · simpa [abs_of_pos h] using hd
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ h]
  · intro b
    rw [hQ, hz]
    rcases hd₀.lt_or_gt with h | h
    · simp [h.not_gt, abs_of_neg h]
    · simp [h, abs_of_pos h]

variable {q : ℂˣ} [Fact (IsSelfAdjoint (q : ℂ))]

/-- At either symmetric group specialization, the possible values on `q Tᵢ` are zero
and the reciprocals of the nonzero integers. -/
theorem ocneanuTrace_nonneg_iff_of_sq_eq_one (hQ : (q : ℂ) ^ 2 = 1) (z : ℂ) :
    (∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) ↔
      z = 0 ∨ ∃ d : ℤ, d ≠ 0 ∧ (q : ℂ) * z = (d : ℂ)⁻¹ := by
  rw [ocneanuTrace_nonneg_iff_of_isSelfAdjoint, hQ, Complex.one_re]
  have hp : (z + (↑q⁻¹ : ℂ)) / ((q : ℂ) + ↑q⁻¹) = ((q : ℂ) * z + 1) / 2 := by
    rw [← mul_div_mul_left _ _ q.ne_zero, mul_add, mul_add, q.mul_inv, ← sq, hQ, one_add_one_eq_two]
  rw [hp]
  simp only [mem_positiveMarkovSet, min_self, max_self, Set.Icc_self, Set.mem_singleton_iff,
    wenzlParam_one]
  constructor
  · rintro ⟨η, rfl | ⟨d, hd, rfl⟩, h⟩
    · left
      apply (mul_eq_zero_iff_right q.ne_zero).mp
      push_cast at h
      linear_combination 2 * h
    · refine Or.inr ⟨d, hd, ?_⟩
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
      push_cast at h
      field_simp at h ⊢
      linear_combination h
  · rintro (rfl | ⟨d, hd, hz⟩)
    · exact ⟨_, Or.inl rfl, by simp [one_add_one_eq_two]⟩
    · refine ⟨_, Or.inr ⟨d, hd, rfl⟩, ?_⟩
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
      rw [hz]
      push_cast
      field_simp
      ring

/-- **Exhaustion at `q² = 1`.** A Markov trace is positive exactly when its restrictions
are the regular character or the product trace of a fixed uniform finite alphabet,
all letters positive for `d > 0` and all negative for `d < 0`. -/
theorem ocneanuTrace_nonneg_iff_regular_or_atomicTrace (hq : q = q⁻¹) (z : ℂ) :
    (∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) ↔
      (∀ n (x : TypeAHeckeAlgebra ℂ q n), ocneanuTrace ℂ q z (toInfinite ℂ q n x) =
        (groupAlgebraEquiv (permCoxeterSystem n) hq x).coeff 1) ∨
      ∃ d : ℤ, d ≠ 0 ∧ ∀ n (x : TypeAHeckeAlgebra ℂ q n),
        ocneanuTrace ℂ q z (toInfinite ℂ q n x) =
          atomicTrace (fun _ : Fin d.natAbs ↦ 0 < d) q (fun _ ↦ (d.natAbs : ℂ)⁻¹) n x := by
  have hQ : (q : ℂ) ^ 2 = 1 := by
    rw [sq, ← Units.val_mul, eq_inv_iff_mul_eq_one.mp hq, Units.val_one]
  constructor
  · intro h
    rcases (ocneanuTrace_nonneg_iff_of_sq_eq_one hQ z).mp h with rfl | ⟨d, hd, hz⟩
    · exact Or.inl fun _ ↦ ocneanuTrace_zero_toInfinite_eq_coeff_groupAlgebraEquiv hq
    · exact Or.inr ⟨d, hd, fun _ ↦
        ocneanuTrace_toInfinite_eq_atomicTrace_of_sq_eq_one hQ (by exact_mod_cast hd) hz⟩
  · rintro (h | ⟨d, _, h⟩)
    · apply (ocneanuTrace_nonneg_iff_of_sq_eq_one hQ z).mpr
      left
      have ht := h 2 (TypeAHeckeAlgebra.T q 0)
      rw [← ocneanuTrace_zero_toInfinite_eq_coeff_groupAlgebraEquiv hq] at ht
      simpa using ht
    · exact map_star_mul_self_nonneg_of_eq_atomicTrace (fun _ : Fin d.natAbs ↦ 0 < d)
        (p := fun _ ↦ (d.natAbs : ℂ)⁻¹) (fun _ ↦ by positivity) (fun n x ↦ (h n x).symm)

end TauCeti.InfiniteTypeAHeckeAlgebra
