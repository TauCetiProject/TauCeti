/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Contiguous
import Mathlib.Tactic.LinearCombination

/-!
# Reduction of integer shifts of the Gauss function

`Complex.exists_mvPolynomial_regularizedGaussHypergeometric_add_intCast` expresses every integer
shift in terms of the original regularized function and its neighbour with first parameter
raised by one. The coefficients and the common denominator are integral polynomials in
`a, b, c, z`. Keeping the denominator on the left makes the identity valid even where the
two functions degenerate.

Following DLMF §15.5(ii), first propagate a pair of neighbours along the first coordinate.
Having the entire row makes it possible to move the second coordinate, and then the third,
without ever dividing by a value of a polynomial.
-/

namespace Complex

open MvPolynomial

local notation "𝐅" => regularizedGaussHypergeometric
local notation "P" => MvPolynomial (Fin 4) ℤ
local notation "ev" => eval₂Hom (Int.castRingHom ℂ)

private def Reduces (k l m : ℤ) : Prop :=
  ∃ A B D : P, D ≠ 0 ∧ ∀ a b c z : ℂ,
    ev ![a, b, c, z] D * 𝐅 (a + k) (b + l) (c + m) z =
      ev ![a, b, c, z] A * 𝐅 a b c z + ev ![a, b, c, z] B * 𝐅 (a + 1) b c z

-- Combine two reductions by clearing their denominators and the new leading coefficient.
private theorem Reduces.step {i j r s t u k l m : ℤ}
    (h₁ : Reduces i j r) (h₂ : Reduces s t u) (p q d : P) (hd : d ≠ 0)
    (h : ∀ a b c z : ℂ, ev ![a, b, c, z] d * 𝐅 (a + k) (b + l) (c + m) z =
      ev ![a, b, c, z] p * 𝐅 (a + i) (b + j) (c + r) z +
      ev ![a, b, c, z] q * 𝐅 (a + s) (b + t) (c + u) z) :
    Reduces k l m := by
  obtain ⟨A, B, D, hD, e⟩ := h₁
  obtain ⟨A', B', D', hD', e'⟩ := h₂
  refine ⟨p * D' * A + q * D * A', p * D' * B + q * D * B', D * D' * d,
    mul_ne_zero (mul_ne_zero hD hD') hd, ?_⟩
  intro a b c z
  simp only [map_add, map_mul]
  let E := ev ![a, b, c, z]
  linear_combination E D * E D' * h a b c z + E p * E D' * e a b c z +
    E q * E D * e' a b c z

private theorem Reduces.prev {k : ℤ} (h : Reduces k 0 0) (h' : Reduces (k + 1) 0 0) :
    Reduces (k - 1) 0 0 := by
  let a := (X 0 : P) + k
  refine h.step h' (-(2 * a - X 2 + (X 1 - a) * X 3)) (-(a * (X 3 - 1))) (X 2 - a) ?_ ?_
  · intro he
    have := congrArg (eval ![-k, 0, 1, 0]) he
    simp [a] at this
  · intro x y c z
    simp only [a, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, map_intCast,
      eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Int.cast_zero, add_zero, Int.cast_add, Int.cast_sub, Int.cast_one,
      ← add_assoc, ← add_sub_assoc]
    linear_combination regularizedGaussHypergeometric_contiguous_15_5_11 (x + k) y c z

private theorem Reduces.next {k : ℤ} (h : Reduces k 0 0) (h' : Reduces (k - 1) 0 0) :
    Reduces (k + 1) 0 0 := by
  let a := (X 0 : P) + k
  refine h.step h' (-(2 * a - X 2 + (X 1 - a) * X 3)) (a - X 2) (a * (X 3 - 1)) ?_ ?_
  · intro he
    have := congrArg (eval ![1 - k, 0, 0, 0]) he
    simp [a] at this
  · intro x y c z
    simp only [a, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, map_intCast,
      eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Int.cast_zero, add_zero, Int.cast_add, Int.cast_sub, Int.cast_one,
      ← add_assoc, ← add_sub_assoc]
    linear_combination regularizedGaussHypergeometric_contiguous_15_5_11 (x + k) y c z

private theorem reduces_first (k : ℤ) : Reduces k 0 0 := by
  suffices Reduces k 0 0 ∧ Reduces (k + 1) 0 0 from this.1
  induction k using Int.induction_on with
  | zero =>
    exact ⟨⟨1, 0, 1, one_ne_zero, by simp⟩, ⟨0, 1, 1, one_ne_zero, by simp⟩⟩
  | succ n ih => exact ⟨ih.2, ih.2.next (by simpa using ih.1)⟩
  | pred n ih => exact ⟨ih.1.prev ih.2, by simpa using ih.1⟩

private theorem reduces_second (l : ℤ) : ∀ k : ℤ, Reduces k l 0 := by
  induction l using Int.induction_on with
  | zero => exact reduces_first
  | succ n ih =>
    intro k
    let a := (X 0 : P) + k
    let b := (X 1 : P) + (n : ℤ)
    refine (ih k).step (ih (k + 1)) (b - a) a b ?_ ?_
    · intro he
      have := congrArg (eval ![0, 1 - (n : ℤ), 0, 0]) he
      simp [b] at this
    · intro x y c z
      simp only [a, b, map_add, map_sub, map_intCast, eval₂Hom_X', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      simp only [Int.cast_zero, add_zero, Int.cast_add, Int.cast_one, Int.cast_natCast,
        ← add_assoc]
      linear_combination -regularizedGaussHypergeometric_contiguous_15_5_12 (x + k) (y + n) c z
  | pred n ih =>
    intro k
    let a := (X 0 : P) + k
    let b := (X 1 : P) + (-(n : ℤ))
    refine (ih k).step (ih (k + 1)) (X 2 - a - b) (a * (1 - X 3)) (X 2 - b) ?_ ?_
    · intro he
      have := congrArg (eval ![0, (n : ℤ), 1, 0]) he
      simp [b] at this
    · intro x y c z
      simp only [a, b, map_add, map_sub, map_mul, map_neg, map_one, map_intCast, eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [Int.cast_zero, add_zero, Int.cast_add, Int.cast_sub, Int.cast_one,
        Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg, ← add_assoc, ← add_sub_assoc]
      linear_combination -regularizedGaussHypergeometric_contiguous_15_5_13 (x + k) (y - n) c z

private theorem reduces_third (l m : ℤ) : ∀ k : ℤ, Reduces k l m := by
  induction m using Int.induction_on with
  | zero => exact reduces_second l
  | succ n ih =>
    intro k
    let b := (X 1 : P) + l
    let c := (X 2 : P) + (n : ℤ)
    refine (ih k).step (ih (k - 1)) (X 3 - 1) 1 ((c - b) * X 3) ?_ ?_
    · intro he
      have := congrArg (eval ![0, -l, 1 - (n : ℤ), 1]) he
      simp [b, c] at this
    · intro x y t z
      simp only [b, c, map_add, map_sub, map_mul, map_one, map_intCast, eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_natCast, ← add_assoc,
        ← add_sub_assoc]
      linear_combination regularizedGaussHypergeometric_contiguous_15_5_16
        (x + k) (y + l) (t + n) z
  | pred n ih =>
    intro k
    let a := (X 0 : P) + k
    let b := (X 1 : P) + l
    let c := (X 2 : P) + (-(n : ℤ))
    refine (ih k).step (ih (k - 1)) (a - 1 + (b + 1 - c) * X 3) (c - a) (1 - X 3) ?_ ?_
    · intro he
      have := congrArg (eval ![0, 0, 0, 0]) he
      simp at this
    · intro x y t z
      simp only [a, b, c, map_add, map_sub, map_mul, map_neg, map_one, map_intCast, eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [Int.cast_sub, Int.cast_one, Int.cast_neg, Int.cast_natCast,
        ← sub_eq_add_neg, ← add_sub_assoc]
      linear_combination -regularizedGaussHypergeometric_contiguous_15_5_17
        (x + k) (y + l) (t - n) z

/-- Every integer shift of the regularized Gauss function reduces to the original function
and its first upper neighbour after clearing a nonzero polynomial denominator (DLMF §15.5(ii)).
The polynomials are independent of the evaluation point. The denominator may vanish there. -/
public theorem exists_mvPolynomial_regularizedGaussHypergeometric_add_intCast (k l m : ℤ) :
    ∃ A B D : MvPolynomial (Fin 4) ℤ, D ≠ 0 ∧ ∀ a b c z : ℂ,
      eval₂Hom (Int.castRingHom ℂ) ![a, b, c, z] D * 𝐅 (a + k) (b + l) (c + m) z =
        eval₂Hom (Int.castRingHom ℂ) ![a, b, c, z] A * 𝐅 a b c z +
        eval₂Hom (Int.castRingHom ℂ) ![a, b, c, z] B * 𝐅 (a + 1) b c z :=
  reduces_third l m k

end Complex
