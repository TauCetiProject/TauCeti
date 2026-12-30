/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Residue
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.RingTheory.Binomial.PascalSum

/-!
# Residues on the mixed-sign boundary of the higher Zhu products

The first mixed-sign case in Dong–Jiang, arXiv:math/0601626v2, Lemma 4.9,
pp. 20–21 (TeX label `la4.8`), is already an equality before taking the
quotient. The termwise vanishing outside the natural binomial range explains
why the argument works even when the initial pole is negative. This case is
also formalized in Lean_VOA by Fedor K. Popov and Leonardo Rastelli.
-/

public section

open scoped VertexOperator
open Finset

namespace VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

noncomputable section

/-- An auxiliary expression for the coefficient of a residue with an integer pole. -/
private def intResidue (Y : VertexOperator R V) (v : V) (w k : ℤ) : V :=
  ∑ᶠ i : ℕ, Ring.choose w i • (Y[[(i : ℤ) - k]]) v

private theorem intResidue_eq_sum {Y : VertexOperator R V} {v : V} {w k : ℤ} {B : ℕ}
    (h : ∀ i : ℕ, B ≤ i → (Y[[(i : ℤ) - k]]) v = 0) :
    intResidue Y v w k = ∑ i ∈ range B, Ring.choose w i • (Y[[(i : ℤ) - k]]) v :=
  TauCeti.finsum_eq_sum_range_of_forall_eq_zero fun i hi ↦ by simp [h i hi]

private theorem intResidue_add_one (Y : VertexOperator R V) (v : V) (w k : ℤ) :
    intResidue Y v (w + 1) k = intResidue Y v w k + intResidue Y v w (k - 1) := by
  obtain ⟨N, hN⟩ := Y.exists_forall_ncoeff_apply_eq_zero v
  let B := N + k.toNat
  have hk : ∀ i : ℕ, B + 1 ≤ i → (Y[[(i : ℤ) - k]]) v = 0 :=
    fun i hi ↦ hN _ (by dsimp [B] at hi; omega)
  have hprev : ∀ i : ℕ, B ≤ i → (Y[[(i : ℤ) - (k - 1)]]) v = 0 :=
    fun i hi ↦ hN _ (by dsimp [B] at hi; omega)
  rw [intResidue_eq_sum hk, intResidue_eq_sum hk, intResidue_eq_sum hprev,
    Nat.sum_range_ringChoose_add_one_smul]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ ↦ ?_)
  rw [show ((i + 1 : ℕ) : ℤ) - k = i - (k - 1) by omega]

private theorem sum_intResidue (Y : VertexOperator R V) (v : V) (w k : ℤ) (J : ℕ) :
    (∑ i ∈ range (J + 1), Ring.choose (J : ℤ) i •
      intResidue Y v w (k + i - J)) = intResidue Y v (w + J) k := by
  induction J generalizing k with
  | zero => simp
  | succ J ih =>
    rw [Nat.cast_succ, Nat.sum_range_ringChoose_add_one_smul, sum_range_succ]
    have hz : Ring.choose (J : ℤ) (J + 1) = 0 := by
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self J), Nat.cast_zero]
    rw [hz, zero_smul, add_zero]
    have hfirst (i : ℕ) : k + i - ((J : ℤ) + 1) = (k - 1) + i - J := by omega
    have hsecond (i : ℕ) : k - 1 + ((i + 1 : ℕ) : ℤ) - J = k + i - J := by omega
    simp only [hfirst, hsecond, ih]
    rw [← add_assoc, intResidue_add_one, add_comm]

private theorem signedChoose_boundary (J i : ℕ) :
    (-1 : ℤ) ^ i * Ring.choose (-(J : ℤ) - 1 + i) i = Ring.choose (J : ℤ) i := by
  have h := Ring.choose_neg (-(J : ℤ)) i
  rw [show -(J : ℤ) - 1 + i = -(J : ℤ) + i - 1 by ring]
  simpa only [neg_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] using h.symm

/-- The mixed-sign higher Zhu product with missing second leg equals a single
genuine Zhu residue. The raw summands retain their integer mode indices. -/
theorem zhuResidue_negativePoleBoundary (Y : VertexOperator R V) (v : V)
    (w q : ℤ) (p : ℕ) (hq : q < 0) (hp : -q - 1 ≤ (p : ℤ)) :
    (∑ i ∈ range (p + 1), ((-1 : ℤ) ^ i * Ring.choose (q + i) i) •
      (∑ᶠ t : ℕ, Ring.choose w t • (Y[[(t : ℤ) - (q + i + 1)]]) v)) =
      Y.zhuResidue (w - q - 1) 0 v := by
  let J := (-q - 1).toNat
  have hJ : (J : ℤ) = -q - 1 := Int.toNat_of_nonneg (by omega)
  have hJp : J ≤ p := by omega
  have hqJ : q = -(J : ℤ) - 1 := by omega
  have hs : (∑ i ∈ range (p + 1), Ring.choose (J : ℤ) i •
      intResidue Y v w (0 + i - J)) =
      ∑ i ∈ range (J + 1), Ring.choose (J : ℤ) i • intResidue Y v w (0 + i - J) := by
    refine (sum_subset (range_mono (Nat.add_le_add_right hJp 1)) ?_).symm
    intro i _ hi
    have hn : ¬ i < J + 1 := fun h ↦ hi (mem_range.mpr h)
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : J < i), Nat.cast_zero,
      zero_smul]
  change (∑ i ∈ range (p + 1), ((-1 : ℤ) ^ i * Ring.choose (q + i) i) •
    intResidue Y v w (q + i + 1)) = Y.zhuResidue (w - q - 1) 0 v
  calc
    _ = ∑ i ∈ range (p + 1), Ring.choose (J : ℤ) i • intResidue Y v w (0 + i - J) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [show q + i + 1 = (0 : ℤ) + i - J by omega, hqJ, signedChoose_boundary]
    _ = ∑ i ∈ range (J + 1), Ring.choose (J : ℤ) i • intResidue Y v w (0 + i - J) := hs
    _ = intResidue Y v (w + J) 0 := sum_intResidue Y v w 0 J
    _ = _ := by
      rw [show w - q - 1 = w + J by omega]
      simp only [intResidue, zhuResidue_apply, Nat.cast_zero, sub_zero]

end

end VertexOperator
