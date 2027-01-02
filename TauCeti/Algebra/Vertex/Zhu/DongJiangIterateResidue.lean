/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Residue
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.RingTheory.Binomial.Convolution
import Mathlib.Tactic.Ring

/-!
# Reindexing the Dong–Jiang weighted Zhu residues

Proposition 5.3 of Dong–Jiang, arXiv:math/0601626v2, p. 27, is applied to the finite sums of
actual Zhu residues from Lemma 4.11, pp. 21–22 (TeX label l4.9).
The indexed comparison is also used in
Lean_VOA by Fedor K. Popov and Leonardo Rastelli.
-/

public section

open Finset

namespace VertexOperator

variable {V : Type*} [AddCommGroup V]

private theorem sum_signedChoose_pole (f : ℕ → V) (l N : ℕ) :
    (∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1 - j),
      (((-1 : ℤ) ^ j * Ring.choose (-(l : ℤ)) j) *
        ((-1 : ℤ) ^ i * Ring.choose ((l : ℤ) + j + i - 1) i)) • f (l + j + i)) = f l := by
  let g (j i : ℕ) :=
    (((-1 : ℤ) ^ j * Ring.choose (-(l : ℤ)) j) *
     ((-1 : ℤ) ^ i * Ring.choose ((l : ℤ) + j + i - 1) i)) • f (l + j + i)
  change (∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1 - j), g j i) = _
  rw [← Nat.sum_range_sum_antidiagonal g (N + 1)]
  have diagonal (d : ℕ) :
      (∑ p ∈ antidiagonal d, g p.1 p.2) = Ring.choose (0 : ℤ) d • f (l + d) := by
    have hd (p : ℕ × ℕ) (hp : p ∈ antidiagonal d) : p.1 + p.2 = d :=
      mem_antidiagonal.mp hp
    calc
      _ = ∑ p ∈ antidiagonal d,
          ((-1 : ℤ) ^ d * (Ring.choose (-(l : ℤ)) p.1 *
            Ring.choose ((d : ℤ) - (-(l : ℤ)) - 0 - 1) p.2)) • f (l + d) := by
        apply sum_congr rfl
        intro p hp
        have he : (l : ℤ) + p.1 + p.2 - 1 = (d : ℤ) - (-(l : ℤ)) - 0 - 1 := by
          rw [← hd p hp]
          push_cast
          ring
        dsimp [g]
        rw [he, Nat.add_assoc, hd p hp]
        congr 1
        rw [← hd p hp, pow_add]
        ring
      _ = _ := by
        rw [← sum_smul, ← Finset.mul_sum,
          TauCeti.Ring.neg_one_pow_mul_sum_antidiagonal_choose_mul_choose]
  simp_rw [diagonal, Ring.choose_zero_ite]
  simp

/-- Proposition 5.3 applied to the actual residue field in Dong–Jiang Lemma 4.11. -/
private theorem zhuResidue_recover_weighted (R : Type*) [CommRing R] [Module R V]
    (Y : VertexOperator R V) (v : V) (w : ℤ) (l N : ℕ) :
    (∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1 - j),
      (((-1 : ℤ) ^ j * Ring.choose (-(l : ℤ)) j) *
        ((-1 : ℤ) ^ i * Ring.choose ((l : ℤ) + j + i - 1) i)) •
          zhuResidue w (l + j + i) Y v) = zhuResidue w l Y v :=
  sum_signedChoose_pole (fun p ↦ zhuResidue w p Y v) l N

/-- The unreindexed weighted sum of actual Zhu residue terms in Dong–Jiang Lemma 4.11. -/
theorem zhuResidue_recover_threeIndexTerms (R : Type*) [CommRing R] [Module R V]
    (Y : VertexOperator R V) (v : V) (w : ℤ) (k n l : ℕ)
    (hl : 1 ≤ l) (hln : l ≤ k + n + 1) :
    (∑ j ∈ range (k + n + 1 - l + 1),
      ∑ i ∈ range (j + 1),
        (((-1 : ℤ) ^ (k + n + 1 - l - j) *
          Ring.choose (-(l : ℤ)) (k + n + 1 - l - j)) *
          ((-1 : ℤ) ^ i * Ring.choose ((k : ℤ) + n - j + i) i)) •
            zhuResidue w (k + n - j + i + 1) Y v) = zhuResidue w l Y v := by
  let D := k + n + 1 - l
  let f (j : ℕ) :=
    ∑ i ∈ range (j + 1), (((-1 : ℤ) ^ (D - j) *
       Ring.choose (-(l : ℤ)) (D - j)) *
       ((-1 : ℤ) ^ i * Ring.choose ((k : ℤ) + n - j + i) i)) •
         zhuResidue w (k + n - j + i + 1) Y v
  change (∑ j ∈ range (D + 1), f j) = _
  rw [← sum_range_reflect f (D + 1),
    ← zhuResidue_recover_weighted R Y v w l D]
  apply sum_congr rfl
  intro j hj
  have hjD : j ≤ D := by have := mem_range.mp hj; omega
  have hcancel : D - (D - j) = j := by omega
  simp only [Nat.add_sub_cancel, f, hcancel]
  have hbound : D - j + 1 = D + 1 - j := by omega
  rw [hbound]
  apply sum_congr rfl
  intro i _
  have hcoeff : (k : ℤ) + n - ↑(D - j) + i = (l : ℤ) + j + i - 1 := by
    dsimp [D] at *
    omega
  have hpole : k + n - (D - j) + i + 1 = l + j + i := by
    dsimp [D] at *
    omega
  rw [hcoeff, hpole]

end VertexOperator
