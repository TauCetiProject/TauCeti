/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.NumberTheory.ArithmeticFunction.DedekindPsi
import TauCeti.Data.Nat.Totient

/-!
# Counting primitive upper-triangular representatives

Over a factor pair `a * d = |n|`, primitivity requires the upper-right entry modulo `d` to be
coprime to `gcd a d`. The gcd–totient divisor formula for Dedekind's ψ counts these residues.

## Provenance

The divisor-sum argument adapts Xiangmiao Yin’s
[count of Cox representatives](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/CoxMatrices/Cardinality.lean#L1-L257).
-/

public section

open Matrix

namespace FixedDetMatrices

/-- The primitive representatives of determinant `n` are counted by Dedekind's ψ of `|n|`. -/
theorem card_primitiveReps (n : ℤ) :
    ((primitiveReps n).card : ℤ) = ArithmeticFunction.dedekindPsi n.natAbs := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · have h : primitiveReps 0 = ∅ := by ext; simp
    simp [h]
  rw [ArithmeticFunction.dedekindPsi_eq_sum_gcd_totient]
  congr 1
  have hcard : (primitiveReps n).card =
      ∑ A : reps n, if TauCeti.IsPrimitive A.val.val then 1 else 0 := by
    have he : primitiveReps n = (reps n).toFinset.filter (fun A ↦ TauCeti.IsPrimitive A.val) := by
      ext
      simp
    rw [he, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_subtype (reps n).toFinset (fun _ ↦ Set.mem_toFinset) _
  rw [hcard, ← (repsEquiv hn).symm.sum_comp, Fintype.sum_sigma]
  simp_rw [isPrimitive_iff_coprime_entries, coe_repsEquiv_symm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.of_apply, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hn, one_mul]
  have hres (a d : ℕ) : (∑ b : Fin d, if (a.gcd d).Coprime b.val then 1 else 0) =
      d / a.gcd d * (a.gcd d).totient := by
    rw [Fin.sum_univ_eq_sum_range (fun b ↦ if (a.gcd d).Coprime b then 1 else 0) d,
      ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    exact Nat.card_filter_range_coprime_of_dvd (Nat.gcd_dvd_right a d)
  simp_rw [hres]
  rw [Finset.sum_coe_sort n.natAbs.divisorsAntidiagonal
    (fun p ↦ p.2 / p.1.gcd p.2 * (p.1.gcd p.2).totient),
    Nat.sum_divisorsAntidiagonal' (fun a d ↦ d / a.gcd d * (a.gcd d).totient)]

/-- A positive determinant greater than one has at least two primitive representatives. -/
theorem one_lt_card_primitiveReps {n : ℕ} (hn : 1 < n) :
    1 < (primitiveReps (n : ℤ)).card := by
  let A : FixedDetMatrix (Fin 2) ℤ (n : ℤ) := FixedDetMatrix.diagonal 1 n (one_mul _)
  let B : FixedDetMatrix (Fin 2) ℤ (n : ℤ) := FixedDetMatrix.diagonal n 1 (mul_one _)
  have hpos : 0 < (n : ℤ) := by omega
  refine Finset.one_lt_card.mpr ⟨A, mem_primitiveReps.mpr ⟨?_, ?_⟩,
    B, mem_primitiveReps.mpr ⟨?_, ?_⟩, ?_⟩
  · exact ⟨by simp [A], by simp [A], by simp [A], by simpa [A] using hpos⟩
  · exact TauCeti.isPrimitive_def.mpr ⟨(entryAddMonoidHom ℤ 0 0).toIntLinearMap, by simp [A]⟩
  · exact ⟨by simp [B], by simpa [B] using hpos, by simp [B], by simp [B]⟩
  · exact TauCeti.isPrimitive_def.mpr ⟨(entryAddMonoidHom ℤ 1 1).toIntLinearMap, by simp [B]⟩
  · intro h
    have he := congrArg (fun M : FixedDetMatrix (Fin 2) ℤ (n : ℤ) ↦ M.val 0 0) h
    simp [A, B] at he
    omega

end FixedDetMatrices
