/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The coproduct of toral binomials

For a parameter `u` in a field `K` with `u^s ≠ u^(-s)` for `1 ≤ s ≤ m`, this file proves the
coproduct formula

`Δ([K_y; c choose m]_u) =
  ∑_{a+b=m} u^(cb) [K_y; c choose a]_u K_y^b ⊗ K_y^(-a) [K_y; 0 choose b]_u`

in `QuantizedEnvelopingAlgebra D q ⊗[K] QuantizedEnvelopingAlgebra D q`. It is a `q`-Vandermonde
identity with an indeterminate upper argument, proved for the Laurent polynomials
`TauCeti.toralBinomialPolynomial` evaluated at a product of two units of a commutative ring, and
transported to `U_q ⊗[K] U_q` through `K[T;T⁻¹] ⊗[K] K[T;T⁻¹]`. When `u` is a power of `v`, all
coefficients lie in `ℤ[v, v⁻¹]`, which makes Lusztig's integral form stable under `Δ`.

## Main results

* `TauCeti.laurentEval_mul_toralBinomialPolynomial`: the `q`-Vandermonde identity for
  `toralBinomialPolynomial` at a product `x y` of units of a commutative ring.
* `TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom_toralBinomial`: the coproduct of
  `[K_y; c choose m]_u`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §§2.3, 3.1.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Math. 110, Birkhäuser, 1993, §1.3.
-/

public section

open Finset LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

section Polynomial

variable {K : Type*} [Field K]

/-- The value of `toralBinomialPolynomial u c (m + 1)` at a unit `x`, one factor at a time. -/
theorem laurentEval_toralBinomialPolynomial_succ {A : Type*} [Ring A] [Algebra K A]
    (u : K) (c : ℤ) (m : ℕ) (x : Aˣ) :
    laurentEval x (toralBinomialPolynomial u c (m + 1)) =
      laurentEval x (toralBinomialPolynomial u c m) *
        ((u ^ ((m : ℤ) + 1) - u ^ (-((m : ℤ) + 1)))⁻¹ •
          (u ^ (c - m) • (x : A) - u ^ ((m : ℤ) - c) • ((x⁻¹ : Aˣ) : A))) := by
  rw [toralBinomialPolynomial_succ, map_mul]
  simp [Algebra.smul_def, mul_sub]

variable {R : Type*} [CommRing R] [Algebra K R]

/-- The summand `u^(cb) [x; c choose a]_u x^b y^(-a) [y; 0 choose b]_u` of the `q`-Vandermonde
identity for toral binomials, at `p = (a, b)`. -/
private noncomputable def vandermondeTerm (u : K) (c : ℤ) (x y : Rˣ) (p : ℕ × ℕ) : R :=
  u ^ (c * p.2) • (laurentEval x (toralBinomialPolynomial u c p.1) * (x : R) ^ p.2 *
    ((y⁻¹ : Rˣ) : R) ^ p.1 * laurentEval y (toralBinomialPolynomial u 0 p.2))

/-- One step of the `q`-Vandermonde recursion: multiplying the `(a, b)` summand by the next
numerator `u^(c-a-b) x y - u^(a+b-c) x⁻¹ y⁻¹` splits it between the `(a + 1, b)` and `(a, b + 1)`
summands. -/
private theorem vandermondeTerm_mul {u : K} (hu : u ≠ 0) {a b : ℕ}
    (ha : u ^ ((a : ℤ) + 1) - u ^ (-((a : ℤ) + 1)) ≠ 0)
    (hb : u ^ ((b : ℤ) + 1) - u ^ (-((b : ℤ) + 1)) ≠ 0) (c : ℤ) (x y : Rˣ) :
    vandermondeTerm u c x y (a, b) * (u ^ (c - ((a : ℤ) + b)) • ((x : R) * y) -
        u ^ ((a : ℤ) + b - c) • (((x⁻¹ : Rˣ) : R) * ((y⁻¹ : Rˣ) : R))) =
      (u ^ (b : ℤ) * (u ^ ((a : ℤ) + 1) - u ^ (-((a : ℤ) + 1)))) •
          vandermondeTerm u c x y (a + 1, b) +
        (u ^ (-(a : ℤ)) * (u ^ ((b : ℤ) + 1) - u ^ (-((b : ℤ) + 1)))) •
          vandermondeTerm u c x y (a, b + 1) := by
  simp only [vandermondeTerm, laurentEval_toralBinomialPolynomial_succ, zero_sub, sub_zero]
  have hz (n k l : ℤ) (h : n + k = l) : u ^ n * u ^ k = u ^ l := by rw [← zpow_add₀ hu, h]
  have s₁ : u ^ (c * b) * u ^ (c - ((a : ℤ) + b)) =
      u ^ (-(a : ℤ)) * u ^ (c * ((b : ℤ) + 1)) * u ^ (-(b : ℤ)) := by
    rw [hz _ _ _ rfl, hz _ _ _ rfl, hz _ _ _ rfl]; ring_nf
  have s₂ : u ^ (c * b) * u ^ ((a : ℤ) + b - c) =
      u ^ (b : ℤ) * u ^ (c * b) * u ^ ((a : ℤ) - c) := by
    rw [hz _ _ _ rfl, hz _ _ _ rfl, hz _ _ _ rfl]; ring_nf
  have s₃ : u ^ (b : ℤ) * u ^ (c * b) * u ^ (c - a) =
      u ^ (-(a : ℤ)) * u ^ (c * ((b : ℤ) + 1)) * u ^ (b : ℤ) := by
    rw [hz _ _ _ rfl, hz _ _ _ rfl, hz _ _ _ rfl, hz _ _ _ rfl]; ring_nf
  have hA := congrArg (algebraMap K R) (mul_inv_cancel₀ ha)
  have hB := congrArg (algebraMap K R) (mul_inv_cancel₀ hb)
  replace s₁ := congrArg (algebraMap K R) s₁
  replace s₂ := congrArg (algebraMap K R) s₂
  replace s₃ := congrArg (algebraMap K R) s₃
  simp only [Algebra.smul_def, map_mul, map_sub, map_one] at hA hB s₁ s₂ s₃ ⊢
  push_cast
  set E := laurentEval x (toralBinomialPolynomial u c a)
  set F := laurentEval y (toralBinomialPolynomial u 0 b)
  linear_combination (E * (x : R) ^ (b + 1) * ((y⁻¹ : Rˣ) : R) ^ a * F * (y : R)) * s₁ -
    (E * (x : R) ^ b * ((y⁻¹ : Rˣ) : R) ^ a * F * ((x⁻¹ : Rˣ) : R) * ((y⁻¹ : Rˣ) : R)) * s₂ -
    (E * (x : R) ^ (b + 1) * ((y⁻¹ : Rˣ) : R) ^ (a + 1) * F) * s₃ -
    (algebraMap K R (u ^ (b : ℤ)) * algebraMap K R (u ^ (c * b)) * E *
      (algebraMap K R (u ^ (c - a)) * x - algebraMap K R (u ^ ((a : ℤ) - c)) * ((x⁻¹ : Rˣ) : R)) *
      (x : R) ^ b * ((y⁻¹ : Rˣ) : R) ^ (a + 1) * F) * hA -
    (algebraMap K R (u ^ (-(a : ℤ))) * algebraMap K R (u ^ (c * ((b : ℤ) + 1))) * E *
      (x : R) ^ (b + 1) * ((y⁻¹ : Rˣ) : R) ^ a * F *
      (algebraMap K R (u ^ (-(b : ℤ))) * y - algebraMap K R (u ^ (b : ℤ)) * ((y⁻¹ : Rˣ) : R))) * hB

/-- **`q`-Vandermonde identity for toral binomials.** For units `x`, `y` of a commutative
`K`-algebra and a parameter `u` with `u^s ≠ u^(-s)` for `1 ≤ s ≤ m`,
`[xy; c choose m]_u = ∑_{a+b=m} u^(cb) [x; c choose a]_u x^b y^(-a) [y; 0 choose b]_u`. -/
theorem laurentEval_mul_toralBinomialPolynomial {u : K} {m : ℕ}
    (hm : ∀ s < m, u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) ≠ 0) (c : ℤ) (x y : Rˣ) :
    laurentEval (x * y) (toralBinomialPolynomial u c m) =
      ∑ p ∈ antidiagonal m, u ^ (c * p.2) •
        (laurentEval x (toralBinomialPolynomial u c p.1) * (x : R) ^ p.2 *
          ((y⁻¹ : Rˣ) : R) ^ p.1 * laurentEval y (toralBinomialPolynomial u 0 p.2)) := by
  -- The summand is `vandermondeTerm u c x y p` by definition; the induction works with that form.
  change _ = ∑ p ∈ antidiagonal m, vandermondeTerm u c x y p
  induction m with
  | zero => simp [vandermondeTerm]
  | succ m ih =>
    have hd := hm m m.lt_succ_self
    have hu : u ≠ 0 := by rintro rfl; exact hm 0 (by omega) (by simp)
    -- Split `u^(a+b) - u^(-(a+b)) = u^b (u^a - u^(-a)) + u^(-a) (u^b - u^(-b))` into two sums.
    let δ : ℕ → K := fun n => u ^ (n : ℤ) - u ^ (-(n : ℤ))
    let A : ℕ × ℕ → R := fun p => (u ^ (p.2 : ℤ) * δ p.1) • vandermondeTerm u c x y p
    let B : ℕ × ℕ → R := fun p => (u ^ (-(p.1 : ℤ)) * δ p.2) • vandermondeTerm u c x y p
    -- Multiplying the `m`-th sum by the next numerator gives the shifted sums of `A` and `B`.
    have hstep : (∑ p ∈ antidiagonal m, vandermondeTerm u c x y p) *
        (u ^ (c - m) • (((x * y : Rˣ)) : R) - u ^ ((m : ℤ) - c) • (((x * y)⁻¹ : Rˣ) : R)) =
          ∑ p ∈ antidiagonal m, A (p.1 + 1, p.2) + ∑ p ∈ antidiagonal m, B (p.1, p.2 + 1) := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun ⟨a, b⟩ hp => ?_
      rw [mem_antidiagonal] at hp
      subst hp
      simp only [A, B, δ, Units.val_mul, mul_inv, Nat.cast_add, Nat.cast_one]
      exact vandermondeTerm_mul hu (hm a (by omega)) (hm b (by omega)) c x y
    -- The shifted sums are the full sums over `antidiagonal (m + 1)`: the missing terms vanish.
    have hA : ∑ p ∈ antidiagonal m, A (p.1 + 1, p.2) = ∑ p ∈ antidiagonal (m + 1), A p := by
      rw [Nat.sum_antidiagonal_succ]; simp [A, δ]
    have hB : ∑ p ∈ antidiagonal m, B (p.1, p.2 + 1) = ∑ p ∈ antidiagonal (m + 1), B p := by
      rw [Nat.sum_antidiagonal_succ']; simp [B, δ]
    -- And `A p + B p = (u^(m+1) - u^(-(m+1))) • vandermondeTerm u c x y p` on that antidiagonal.
    have hAB : ∑ p ∈ antidiagonal (m + 1), (A p + B p) =
        (u ^ ((m : ℤ) + 1) - u ^ (-((m : ℤ) + 1))) •
          ∑ p ∈ antidiagonal (m + 1), vandermondeTerm u c x y p := by
      rw [smul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_antidiagonal] at hp
      simp only [A, B, δ, ← add_smul]
      congr 1
      have hp' : (m : ℤ) + 1 = p.1 + p.2 := by omega
      rw [mul_sub, mul_sub, ← zpow_add₀ hu, ← zpow_add₀ hu, ← zpow_add₀ hu, ← zpow_add₀ hu, hp']
      ring_nf
    rw [laurentEval_toralBinomialPolynomial_succ, ih fun s hs => hm s (by omega), mul_smul_comm,
      hstep, hA, hB, ← sum_add_distrib, hAB, inv_smul_smul₀ hd]

end Polynomial

namespace QuantizedEnvelopingAlgebra

section Coproduct

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  (D : CartanDatum ι X Y) (q : K)
  (hserre : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

/-- **Coproduct of toral binomials**: when `u^s ≠ u^(-s)` for `1 ≤ s ≤ m`,
`Δ([K_y; c choose m]_u) = ∑_{a=0}^m u^(c(m-a)) • ([K_y; c choose a]_u K_y^(m-a) ⊗
K_y^(-a) [K_y; 0 choose m-a]_u)`. -/
theorem comulAlgHom_toralBinomial {u : K} {m : ℕ}
    (hm : ∀ s < m, u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) ≠ 0) (y : Y) (c : ℤ) :
    comulAlgHom D q hserre (toralBinomial D q u y c m) =
      ∑ a ∈ range (m + 1), u ^ (c * (m - a : ℕ)) •
        ((toralBinomial D q u y c a * k D q ((m - a) • y)) ⊗ₜ[K]
          (k D q (-(a • y)) * toralBinomial D q u y 0 (m - a))) := by
  -- Evaluate in `K[T;T⁻¹] ⊗[K] K[T;T⁻¹]` at `T ⊗ T = (T ⊗ 1)(1 ⊗ T)`, then map `T` to `K_y`.
  let x : (K[T;T⁻¹] ⊗[K] K[T;T⁻¹])ˣ := Units.map
    ((Algebra.TensorProduct.includeLeft : K[T;T⁻¹] →ₐ[K] K[T;T⁻¹] ⊗[K] K[T;T⁻¹]) : _ →* _)
    (genericUnit K)
  let x' : (K[T;T⁻¹] ⊗[K] K[T;T⁻¹])ˣ := Units.map
    ((Algebra.TensorProduct.includeRight : K[T;T⁻¹] →ₐ[K] K[T;T⁻¹] ⊗[K] K[T;T⁻¹]) : _ →* _)
    (genericUnit K)
  let φ := Algebra.TensorProduct.map (laurentEval (R := K) (kUnitsHom D q (.ofAdd y)))
    (laurentEval (R := K) (kUnitsHom D q (.ofAdd y)))
  have hΔ : (comulAlgHom D q hserre).comp (laurentEval (R := K) (kUnitsHom D q (.ofAdd y))) =
      φ.comp (laurentEval (x * x')) := by
    rw [comp_laurentEval, comp_laurentEval]
    congr 1
    ext
    simp [x, x', φ]
  have hid : laurentEval (genericUnit K) = AlgHom.id K K[T;T⁻¹] :=
    (laurentEval_unique _ _ (by simp [genericUnit_val])).symm
  have hx (p : K[T;T⁻¹]) : laurentEval x p = p ⊗ₜ 1 := by
    rw [← comp_laurentEval, AlgHom.comp_apply, hid, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply]
  have hx' (p : K[T;T⁻¹]) : laurentEval x' p = 1 ⊗ₜ p := by
    rw [← comp_laurentEval, AlgHom.comp_apply, hid, AlgHom.id_apply,
      Algebra.TensorProduct.includeRight_apply]
  have h₁ : φ x = k D q y ⊗ₜ 1 := by simp [φ, x]
  have h₂ : φ ↑x'⁻¹ = 1 ⊗ₜ k D q (-y) := by
    rw [← zpow_neg_one, ← laurentEval_T (R := K), hx']
    simp [φ]
  rw [toralBinomial_def, ← AlgHom.comp_apply, hΔ, AlgHom.comp_apply,
    laurentEval_mul_toralBinomialPolynomial hm, map_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a _ => ?_
  simp only [map_smul, map_mul, map_pow, hx, hx', h₁, h₂]
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
  simp [Algebra.TensorProduct.tmul_pow, toralBinomial_def]

end Coproduct

end QuantizedEnvelopingAlgebra

end TauCeti
