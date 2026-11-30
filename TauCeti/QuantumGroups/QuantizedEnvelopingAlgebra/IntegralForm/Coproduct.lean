/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The coproduct of Lusztig's integral form

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an `A`-algebra structure, `v = laurentParameter K`,
and let `U_A ⊆ U_v` be Lusztig's integral form (`TauCeti.QuantizedEnvelopingAlgebra.integralForm`).
This file proves that the coproduct `Δ` of `U_v` maps `U_A` into the `A`-subalgebra of
`U_v ⊗[K] U_v` spanned by the tensors `x ⊗ y` with `x, y ∈ U_A`, that is, into the image of the
natural `A`-algebra map `U_A ⊗[A] U_A → U_v ⊗[K] U_v`. With the stability of `U_A` under the
antipode and the counit (`IntegralForm.lean`), this is the Hopf part of the roadmap item
"`U_A` is stable under `Δ`, `ε`, `S`".

The divided powers `Eᵢ^(m)` and `Fᵢ^(m)` have the integral coproducts
`comulAlgHom_quantumDividedPower_e` and `comulAlgHom_quantumDividedPower_f` of `Hopf.lean`. For the
toral binomials this file proves the coproduct formula, for any parameter `u` with
`u^s ≠ u^(-s)` for `1 ≤ s ≤ m`:

`Δ([K_y; c choose m]_u) =
  ∑_{a+b=m} u^(cb) [K_y; c choose a]_u K_y^b ⊗ K_y^(-a) [K_y; 0 choose b]_u`,

a `q`-Vandermonde identity. It is proved for the Laurent polynomials
`TauCeti.toralBinomialPolynomial` evaluated at a product of two units of a commutative ring, and
transported to `U_v ⊗[K] U_v` through `K[T;T⁻¹] ⊗[K] K[T;T⁻¹]`.

The image of `U_A ⊗[A] U_A` is used rather than `U_A ⊗[A] U_A` itself because the injectivity of
`U_A ⊗[A] U_A → U_v ⊗[K] U_v` needs the flatness of `U_A` over `A`, which the integral PBW basis
(roadmap item 3.2) provides.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormTensorMap D K`: the `A`-algebra map
  `U_A ⊗[A] U_A →ₐ[A] U_v ⊗[K] U_v`, `x ⊗ y ↦ x ⊗ y`.

## Main results

* `TauCeti.laurentEval_mul_toralBinomialPolynomial`: the `q`-Vandermonde identity for
  `toralBinomialPolynomial` at a product `x y` of units of a commutative ring.
* `TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom_toralBinomial`: the coproduct of
  `[K_y; c choose m]_u`.
* `TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom_mem_range_integralFormTensorMap`: `Δ(U_A)` lies
  in the image of `U_A ⊗[A] U_A`.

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

private theorem laurentEval_mul_toralBinomialPolynomial_eq_sum_vandermondeTerm {u : K} {m : ℕ}
    (hm : ∀ s < m, u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) ≠ 0) (c : ℤ) (x y : Rˣ) :
    laurentEval (x * y) (toralBinomialPolynomial u c m) =
      ∑ p ∈ antidiagonal m, vandermondeTerm u c x y p := by
  induction m with
  | zero => simp [vandermondeTerm]
  | succ m ih =>
    have hd := hm m m.lt_succ_self
    have hu : u ≠ 0 := by rintro rfl; exact hm 0 (by omega) (by simp)
    -- Split `u^(a+b) - u^(-(a+b)) = u^b (u^a - u^(-a)) + u^(-a) (u^b - u^(-b))` into two sums.
    let δ : ℕ → K := fun n => u ^ (n : ℤ) - u ^ (-(n : ℤ))
    let A : ℕ × ℕ → R := fun p => (u ^ (p.2 : ℤ) * δ p.1) • vandermondeTerm u c x y p
    let B : ℕ × ℕ → R := fun p => (u ^ (-(p.1 : ℤ)) * δ p.2) • vandermondeTerm u c x y p
    have key : ∀ p ∈ antidiagonal m, vandermondeTerm u c x y p *
        (u ^ (c - m) • (((x * y : Rˣ)) : R) - u ^ ((m : ℤ) - c) • (((x * y)⁻¹ : Rˣ) : R)) =
          A (p.1 + 1, p.2) + B (p.1, p.2 + 1) := by
      rintro ⟨a, b⟩ hp
      rw [mem_antidiagonal] at hp
      subst hp
      simp only [A, B, δ, Units.val_mul, mul_inv, Nat.cast_add, Nat.cast_one]
      exact vandermondeTerm_mul hu (hm a (by omega)) (hm b (by omega)) c x y
    have hA : A (0, m + 1) = 0 := by simp [A, δ]
    have hB : B (m + 1, 0) = 0 := by simp [B, δ]
    rw [laurentEval_toralBinomialPolynomial_succ, ih fun s hs => hm s (by omega), mul_smul_comm,
      sum_mul, inv_smul_eq_iff₀ hd, sum_congr rfl key, sum_add_distrib,
      ← zero_add (∑ p ∈ antidiagonal m, A (p.1 + 1, p.2)), ← hA, ← Nat.sum_antidiagonal_succ,
      ← zero_add (∑ p ∈ antidiagonal m, B (p.1, p.2 + 1)), ← hB, ← Nat.sum_antidiagonal_succ',
      ← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_antidiagonal] at hp
    simp only [A, B, δ, ← add_smul]
    congr 1
    have hp' : (m : ℤ) + 1 = p.1 + p.2 := by omega
    rw [mul_sub, mul_sub, ← zpow_add₀ hu, ← zpow_add₀ hu, ← zpow_add₀ hu, ← zpow_add₀ hu, hp']
    ring_nf

/-- **`q`-Vandermonde identity for toral binomials.** For units `x`, `y` of a commutative
`K`-algebra and a parameter `u` with `u^s ≠ u^(-s)` for `1 ≤ s ≤ m`,
`[xy; c choose m]_u = ∑_{a+b=m} u^(cb) [x; c choose a]_u x^b y^(-a) [y; 0 choose b]_u`. -/
theorem laurentEval_mul_toralBinomialPolynomial {u : K} {m : ℕ}
    (hm : ∀ s < m, u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) ≠ 0) (c : ℤ) (x y : Rˣ) :
    laurentEval (x * y) (toralBinomialPolynomial u c m) =
      ∑ p ∈ antidiagonal m, u ^ (c * p.2) •
        (laurentEval x (toralBinomialPolynomial u c p.1) * (x : R) ^ p.2 *
          ((y⁻¹ : Rˣ) : R) ^ p.1 * laurentEval y (toralBinomialPolynomial u 0 p.2)) :=
  laurentEval_mul_toralBinomialPolynomial_eq_sum_vandermondeTerm hm c x y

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
    rw [← comp_laurentEval, AlgHom.comp_apply, hid, AlgHom.id_apply]; rfl
  have hx' (p : K[T;T⁻¹]) : laurentEval x' p = 1 ⊗ₜ p := by
    rw [← comp_laurentEval, AlgHom.comp_apply, hid, AlgHom.id_apply]; rfl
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

section IntegralForm

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)
  (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- The `ℤ[v, v⁻¹]`-algebra map `U_A ⊗[A] U_A → U_v ⊗[K] U_v`, `x ⊗ y ↦ x ⊗ y`. Its range is the
`A`-span of the tensors `x ⊗ y` with `x, y ∈ U_A`. -/
noncomputable def integralFormTensorMap :
    integralForm D K ⊗[ℤ[T;T⁻¹]] integralForm D K →ₐ[ℤ[T;T⁻¹]]
      QuantizedEnvelopingAlgebra D (laurentParameter K) ⊗[K]
        QuantizedEnvelopingAlgebra D (laurentParameter K) :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft : _ →ₐ[K] QuantizedEnvelopingAlgebra D (laurentParameter K)
        ⊗[K] QuantizedEnvelopingAlgebra D (laurentParameter K)).restrictScalars ℤ[T;T⁻¹]).comp
      (integralForm D K).val)
    ((Algebra.TensorProduct.includeRight.restrictScalars ℤ[T;T⁻¹]).comp (integralForm D K).val)
    fun x y => by
      change (x.val ⊗ₜ[K] 1) * (1 ⊗ₜ y.val) = (1 ⊗ₜ y.val) * (x.val ⊗ₜ[K] 1)
      simp

@[simp] theorem integralFormTensorMap_tmul (x y : integralForm D K) :
    integralFormTensorMap D K (x ⊗ₜ y) =
      (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) ⊗ₜ
        (y : QuantizedEnvelopingAlgebra D (laurentParameter K)) := by
  simp [integralFormTensorMap]

variable {D K}

theorem tmul_mem_range_integralFormTensorMap
    {x y : QuantizedEnvelopingAlgebra D (laurentParameter K)}
    (hx : x ∈ integralForm D K) (hy : y ∈ integralForm D K) :
    x ⊗ₜ[K] y ∈ (integralFormTensorMap D K).range :=
  ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, integralFormTensorMap_tmul D K _ _⟩

theorem zpow_smul_mem_range_integralFormTensorMap (n : ℤ)
    {z : QuantizedEnvelopingAlgebra D (laurentParameter K) ⊗[K]
      QuantizedEnvelopingAlgebra D (laurentParameter K)}
    (hz : z ∈ (integralFormTensorMap D K).range) :
    laurentParameter K ^ n • z ∈ (integralFormTensorMap D K).range := by
  rw [← algebraMap_T_eq_laurentParameter_zpow, algebraMap_smul]
  exact Subalgebra.smul_mem _ hz _

theorem pow_pow_smul_mem_range_integralFormTensorMap (d n : ℕ)
    {z : QuantizedEnvelopingAlgebra D (laurentParameter K) ⊗[K]
      QuantizedEnvelopingAlgebra D (laurentParameter K)}
    (hz : z ∈ (integralFormTensorMap D K).range) :
    (laurentParameter K ^ d) ^ n • z ∈ (integralFormTensorMap D K).range := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul]
  exact zpow_smul_mem_range_integralFormTensorMap _ hz

variable (hserre : ∀ i j, i ≠ j →
  quantumFactorial (laurentParameter K ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
include hserre

/-- `Δ(Eᵢ^(m))` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_quantumDividedPower_e_mem_range_integralFormTensorMap (i : ι) (m : ℕ) :
    comulAlgHom D (laurentParameter K) hserre
        (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (e D (laurentParameter K) i)
          m) ∈ (integralFormTensorMap D K).range := by
  by_cases hm : quantumFactorial (laurentParameter K ^ D.symmetrizer i) m = 0
  · simp [quantumDividedPower_def, hm]
  rw [comulAlgHom_quantumDividedPower_e _ _ _ hm]
  exact sum_mem fun a _ => pow_pow_smul_mem_range_integralFormTensorMap _ _
    (tmul_mem_range_integralFormTensorMap
      (mul_mem (quantumDividedPower_e_mem_integralForm i a)
        (pow_mem (simpleK_mem_integralForm i) _))
      (quantumDividedPower_e_mem_integralForm i _))

/-- `Δ(Fᵢ^(m))` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_quantumDividedPower_f_mem_range_integralFormTensorMap (i : ι) (m : ℕ) :
    comulAlgHom D (laurentParameter K) hserre
        (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (f D (laurentParameter K) i)
          m) ∈ (integralFormTensorMap D K).range := by
  by_cases hm : quantumFactorial (laurentParameter K ^ D.symmetrizer i) m = 0
  · simp [quantumDividedPower_def, hm]
  rw [comulAlgHom_quantumDividedPower_f _ _ _ hm]
  exact sum_mem fun a _ => pow_pow_smul_mem_range_integralFormTensorMap _ _
    (tmul_mem_range_integralFormTensorMap (quantumDividedPower_f_mem_integralForm i a)
      (mul_mem (quantumDividedPower_f_mem_integralForm i _)
        (pow_mem (simpleKInv_mem_integralForm i) _)))

/-- `Δ([Kᵢ; 0 choose m])` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_simpleToralBinomial_mem_range_integralFormTensorMap (i : ι) (m : ℕ) :
    comulAlgHom D (laurentParameter K) hserre (simpleToralBinomial D (laurentParameter K) i m) ∈
      (integralFormTensorMap D K).range := by
  by_cases H : ∀ s < m, (laurentParameter K ^ D.symmetrizer i) ^ ((s : ℤ) + 1) -
      (laurentParameter K ^ D.symmetrizer i) ^ (-((s : ℤ) + 1)) ≠ 0
  · rw [simpleToralBinomial_def, comulAlgHom_toralBinomial _ _ _ H]
    refine sum_mem fun a _ => ?_
    rw [zero_mul, zpow_zero, one_smul, ← simpleToralBinomial_def, ← simpleToralBinomial_def]
    exact tmul_mem_range_integralFormTensorMap
      (mul_mem (simpleToralBinomial_mem_integralForm i a) (k_mem_integralForm _))
      (mul_mem (k_mem_integralForm _) (simpleToralBinomial_mem_integralForm i _))
  · push Not at H
    obtain ⟨s, hs, h⟩ := H
    rw [simpleToralBinomial_def, toralBinomial_eq_zero_of_lt D _ hs h, map_zero]
    exact zero_mem _

/-- `Δ([K_y; c choose m])` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_toralBinomial_mem_range_integralFormTensorMap (y : Y) (c : ℤ) (m : ℕ) :
    comulAlgHom D (laurentParameter K) hserre
        (toralBinomial D (laurentParameter K) (laurentParameter K) y c m) ∈
      (integralFormTensorMap D K).range := by
  by_cases H : ∀ s < m, laurentParameter K ^ ((s : ℤ) + 1) -
      laurentParameter K ^ (-((s : ℤ) + 1)) ≠ 0
  · rw [comulAlgHom_toralBinomial _ _ _ H]
    exact sum_mem fun a _ => zpow_smul_mem_range_integralFormTensorMap _
      (tmul_mem_range_integralFormTensorMap
        (mul_mem (toralBinomial_mem_integralForm y c a) (k_mem_integralForm _))
        (mul_mem (k_mem_integralForm _) (toralBinomial_mem_integralForm y 0 _)))
  · push Not at H
    obtain ⟨s, hs, h⟩ := H
    rw [toralBinomial_eq_zero_of_lt D _ hs h, map_zero]
    exact zero_mem _

/-- **`U_A` is stable under the coproduct**: `Δ` maps `U_A` into the image of
`U_A ⊗[A] U_A → U_v ⊗[K] U_v`, the `A`-span of the tensors `x ⊗ y` with `x, y ∈ U_A`. -/
theorem comulAlgHom_mem_range_integralFormTensorMap
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} (hx : x ∈ integralForm D K) :
    comulAlgHom D (laurentParameter K) hserre x ∈ (integralFormTensorMap D K).range :=
  integralForm_le D K (S := (integralFormTensorMap D K).range.comap
    ((comulAlgHom D (laurentParameter K) hserre).restrictScalars ℤ[T;T⁻¹]))
    ((integralFormGenerators_subset_iff D K).mpr
      ⟨comulAlgHom_quantumDividedPower_e_mem_range_integralFormTensorMap hserre,
        comulAlgHom_quantumDividedPower_f_mem_range_integralFormTensorMap hserre,
        fun y => by
          change comulAlgHom D (laurentParameter K) hserre _ ∈ (integralFormTensorMap D K).range
          rw [comulAlgHom_k]
          exact tmul_mem_range_integralFormTensorMap (k_mem_integralForm y) (k_mem_integralForm y),
        comulAlgHom_simpleToralBinomial_mem_range_integralFormTensorMap hserre,
        comulAlgHom_toralBinomial_mem_range_integralFormTensorMap hserre⟩) hx

end IntegralForm

end QuantizedEnvelopingAlgebra

end TauCeti
