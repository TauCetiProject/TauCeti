/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Changing-weight Serre product jets

Given two Serre jet sequences with holomorphic zeroth jets, their binomial convolution is the
Serre jet sequence of their pointwise product. Holomorphy of every supplied jet follows from
holomorphy at order zero.
-/

public section
noncomputable section

open UpperHalfPlane Derivative
open scoped BigOperators Manifold

namespace TauCeti.ModularCovariantDifferentialEquations

/-- The binomial product of two supplied sequences of scalar jets. -/
@[expose] public def serreBinomialProduct
    (F G : ℕ → ℍ → ℂ) (n : ℕ) : ℍ → ℂ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) • (F i * G (n - i))

/-- A supplied Serre jet sequence is holomorphic at every order when its zeroth jet is. -/
theorem mdifferentiable_of_eq_serreDerivative (a : ℂ) (F : ℕ → ℍ → ℂ)
    (hF0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F 0))
    (hF : ∀ n, F (n + 1) = serreDerivative (a + 2 * (n : ℂ)) (F n)) :
    ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F n) := by
  intro n
  induction n with
  | zero => exact hF0
  | succ n ih =>
      rw [hF]
      exact serreDerivative_mdifferentiable _ ih

/-- The zeroth binomial product jet is the pointwise product. -/
@[simp]
theorem serreBinomialProduct_zero (F G : ℕ → ℍ → ℂ) :
    serreBinomialProduct F G 0 = F 0 * G 0 := by
  simp [serreBinomialProduct]

/-- If `F` and `G` are Serre jet sequences of respective weights `a` and `b`, and their zeroth
jets are holomorphic, then the Serre derivative of weight `a + b + 2 * (n : ℂ)` sends their
order-`n` binomial product to the order-`n + 1` binomial product. -/
theorem serreDerivative_serreBinomialProduct (a b : ℂ) (F G : ℕ → ℍ → ℂ)
    (hF0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F 0))
    (hG0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (G 0))
    (hF : ∀ n, F (n + 1) = serreDerivative (a + 2 * (n : ℂ)) (F n))
    (hG : ∀ n, G (n + 1) = serreDerivative (b + 2 * (n : ℂ)) (G n))
    (n : ℕ) :
    serreDerivative (a + b + 2 * (n : ℂ)) (serreBinomialProduct F G n) =
      serreBinomialProduct F G (n + 1) := by
  classical
  have hF' := mdifferentiable_of_eq_serreDerivative a F hF0 hF
  have hG' := mdifferentiable_of_eq_serreDerivative b G hG0 hG
  let T : ℕ → ℍ → ℂ := fun i => (n.choose i : ℂ) • (F i * G (n - i))
  have hT (i : ℕ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (T i) :=
    ((hF' i).mul (hG' (n - i))).const_smul _
  have hsum (s : Finset ℕ) :
      serreDerivative (a + b + 2 * (n : ℂ)) (∑ i ∈ s, T i) =
        ∑ i ∈ s, serreDerivative (a + b + 2 * (n : ℂ)) (T i) := by
    induction s using Finset.induction_on with
    | empty =>
        have hz : normalizedDerivOfComplex (0 : ℍ → ℂ) = 0 := by
          change normalizedDerivOfComplex (fun _ => (0 : ℂ)) = 0
          exact normalizedDerivOfComplex_const 0
        ext z
        simp [serreDerivative, hz]
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi,
          serreDerivative_add _ (hT i) (MDifferentiable.sum fun j _ => hT j), ih]
  rw [serreBinomialProduct, hsum]
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      serreDerivative (a + b + 2 * (n : ℂ)) (T i) =
        (n.choose i : ℂ) • (F (i + 1) * G (n - i) + F i * G (n + 1 - i)) := by
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hw : a + b + 2 * (n : ℂ) =
        (a + 2 * (i : ℂ)) + (b + 2 * ((n - i : ℕ) : ℂ)) := by
      rw [Nat.cast_sub hin]
      ring
    change serreDerivative (a + b + 2 * (n : ℂ))
        ((n.choose i : ℂ) • (F i * G (n - i))) = _
    rw [serreDerivative_smul _ _ ((hF' i).mul (hG' (n - i))), hw,
      serreDerivative_mul _ _ (hF' i) (hG' (n - i)), ← hF i, ← hG (n - i)]
    rw [Nat.sub_add_comm hin]
  rw [Finset.sum_congr rfl hterm]
  funext z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
    mul_add, Finset.sum_add_distrib]
  symm
  calc
    _ = (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * (F i z * G (n + 1 - i) z)) +
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * (F (i + 1) z * G (n - i) z) := by
      simpa [serreBinomialProduct, Pi.smul_apply, smul_eq_mul] using
        (Finset.sum_choose_succ_mul (R := ℂ) (fun i j => F i z * G j z) n)
    _ = _ := add_comm _ _

/-- The binomial product is the unique sequence with the product initial value and this
recurrence. -/
theorem serreBinomialProduct_unique (a b : ℂ) (F G H : ℕ → ℍ → ℂ)
    (hF0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F 0))
    (hG0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (G 0))
    (hF : ∀ n, F (n + 1) = serreDerivative (a + 2 * (n : ℂ)) (F n))
    (hG : ∀ n, G (n + 1) = serreDerivative (b + 2 * (n : ℂ)) (G n))
    (hH0 : H 0 = F 0 * G 0)
    (hH : ∀ n, H (n + 1) = serreDerivative (a + b + 2 * (n : ℂ)) (H n)) :
    H = serreBinomialProduct F G := by
  funext n
  induction n with
  | zero => simpa using hH0
  | succ n ih =>
      rw [hH, ih, serreDerivative_serreBinomialProduct a b F G hF0 hG0 hF hG]

/-- Arbitrary finite coordinate combinations commute with scalar binomial product jets. -/
theorem serreBinomialProduct_sum_right {s : ℕ} (c : Fin s → ℂ)
    (F : ℕ → ℍ → ℂ) (G : Fin s → ℕ → ℍ → ℂ) (n : ℕ) :
    serreBinomialProduct F (fun j z => ∑ r, c r * G r j z) n =
      fun z => ∑ r, c r * serreBinomialProduct F (G r) n z := by
  classical
  funext z
  simp only [serreBinomialProduct, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Finset.sum_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- For integral `a` and `b`, the successor identity uses the complex cast of
`a + b + 2 * (n : ℤ)` as its Serre derivative parameter. -/
theorem serreDerivative_serreBinomialProduct_int (a b : ℤ) (F G : ℕ → ℍ → ℂ)
    (hF0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F 0))
    (hG0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (G 0))
    (hF : ∀ n, F (n + 1) = serreDerivative ((a + 2 * (n : ℤ) : ℤ) : ℂ) (F n))
    (hG : ∀ n, G (n + 1) = serreDerivative ((b + 2 * (n : ℤ) : ℤ) : ℂ) (G n))
    (n : ℕ) :
    serreDerivative ((a + b + 2 * (n : ℤ) : ℤ) : ℂ) (serreBinomialProduct F G n) =
      serreBinomialProduct F G (n + 1) := by
  have hF' : ∀ j, F (j + 1) = serreDerivative ((a : ℂ) + 2 * (j : ℂ)) (F j) := by
    intro j
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hF j
  have hG' : ∀ j, G (j + 1) = serreDerivative ((b : ℂ) + 2 * (j : ℂ)) (G j) := by
    intro j
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hG j
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
    (serreDerivative_serreBinomialProduct (a : ℂ) (b : ℂ) F G hF0 hG0 hF' hG' n)

end TauCeti.ModularCovariantDifferentialEquations
