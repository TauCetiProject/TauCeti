/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Crystal.Operators
public import TauCeti.QuantumGroups.QuantumInteger.CommutatorString
import TauCeti.QuantumGroups.HalfAlgebra.DividedPower

/-!
# The coefficients of an element of the half algebra at a generator

Let `f` be Lusztig's half algebra over a field `K` for a symmetric bicharacter `χ`, with generators
`θⱼ`, and let `Rᵢ` be its right skew derivative at an index `i`. Suppose that `χ i i = t²` and that
the quantum factorials `[n]_t!` are all nonzero, and write `θᵢ^(n) = θᵢⁿ / [n]_t!`. Then every
`x ∈ f` is a finite sum `∑ₘ cₘ(x) θᵢ^(m)` for unique `cₘ(x)` in the kernel of `Rᵢ`. This file
defines the linear maps `cₘ` and computes them on products.

The decomposition is the string decomposition `TauCeti.halfStringEquiv`, transported through the
reversal, the anti-involution of `f` that fixes the generators and exchanges `Rᵢ` with the left skew
derivative `Lᵢ`.

## Main definitions

* `TauCeti.halfCoeff`: the map `cₘ`.

## Main results

* `TauCeti.sum_halfCoeff_mul`: `x = ∑ₘ cₘ(x) θᵢ^(m)`.
* `TauCeti.halfCoeff_mul_quantumDividedPower`: `cₘ(s θᵢ^(n))` is `s` if `m = n` and `0` otherwise,
  if `Rᵢ s = 0`.
* `TauCeti.halfCoeff_sum_mul`: the coefficients are unique.
* `TauCeti.halfCoeff_mul_eq_sum`: `cₘ(x y) = ∑ₜ cₜ(x) cₘ(θᵢ^(t) y)`.
* `TauCeti.halfCoeff_mul_quantumDividedPower_self`: `cₘ(x θᵢ^(s)) = [m choose s] cₘ₋ₛ(x)`.
* `TauCeti.halfCoeff_halfScale`: `cₘ` and the diagonal scalings.
* `TauCeti.halfCoeff_quantumDividedPower_mul`: `cₘ(θᵢ^(n) w)` is a power of `t` times the string of
  length `n - m` of `w` under `θᵢ`, if `Rᵢ w = 0` and the scaling `θⱼ ↦ χ i j θⱼ` multiplies `w` by
  a power of `t`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §38.1.
-/

public section

noncomputable section

open Finset

namespace TauCeti

variable {K I : Type*} [Field K] [DecidableEq I] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)
  (i : I) {t : K}

local notation "θ^(" n ")" => quantumDividedPower t (halfGenerator χ hχ i) n

/-- The coefficient `cₘ(x)` of an element `x = ∑ₘ cₘ(x) θᵢ^(m)` of the half algebra, where
`Rᵢ cₘ(x) = 0`. -/
def halfCoeff (ht : χ i i = t ^ 2) (hgen : ∀ n, quantumFactorial t n ≠ 0) (m : ℕ) :
    Half χ hχ →ₗ[K] Half χ hχ :=
  (halfReverse χ hχ).toLinearMap ∘ₗ (halfRemoveKer χ hχ i).val.toLinearMap ∘ₗ
    FunLike.evalLinearMap K (ℕ →₀ halfRemoveKer χ hχ i) m ∘ₗ
      (halfStringEquiv χ hχ i ht hgen).symm.toLinearMap ∘ₗ (halfReverse χ hχ).toLinearMap

variable {χ hχ i} (ht : χ i i = t ^ 2) (hgen : ∀ n, quantumFactorial t n ≠ 0)

/-- The coefficients of `x` are the reversals of the terms of the string decomposition of the
reversal of `x`. -/
theorem halfCoeff_apply (m : ℕ) (x : Half χ hχ) : halfCoeff χ hχ i ht hgen m x =
    halfReverse χ hχ ((halfStringEquiv χ hχ i ht hgen).symm (halfReverse χ hχ x) m) := (rfl)

/-- The coefficients of `x` lie in the kernel of `Rᵢ`. -/
theorem halfCoeff_mem (m : ℕ) (x : Half χ hχ) :
    halfCoeff χ hχ i ht hgen m x ∈ halfRemoveRightKer χ hχ i := by
  rw [halfCoeff_apply, halfReverse_mem_halfRemoveRightKer_iff]
  exact Subtype.property _

/-- `cₘ(s θᵢ^(n))` is `s` if `m = n` and `0` otherwise, if `Rᵢ s = 0`. -/
theorem halfCoeff_mul_quantumDividedPower {s : Half χ hχ} (hs : s ∈ halfRemoveRightKer χ hχ i)
    (m n : ℕ) : halfCoeff χ hχ i ht hgen m (s * θ^(n)) = if m = n then s else 0 := by
  have h := halfStringEquiv_symm_quantumDividedPower_mul ht hgen n
    ⟨halfReverse χ hχ s, halfReverse_mem_halfRemoveKer_iff.2 hs⟩
  rw [halfCoeff_apply, halfReverse_mul, halfReverse_quantumDividedPower, halfReverse_generator, h,
    Finsupp.single_apply]
  split_ifs
  · rw [halfReverse_halfReverse]
  · rw [ZeroMemClass.coe_zero, map_zero]

/-- **The coefficients are unique**: if `x = ∑ₙ aₙ θᵢ^(n)` with `Rᵢ aₙ = 0`, then `cₘ(x) = aₘ`. -/
theorem halfCoeff_sum_mul {s : Finset ℕ} {a : ℕ → Half χ hχ}
    (ha : ∀ n ∈ s, a n ∈ halfRemoveRightKer χ hχ i) (m : ℕ) :
    halfCoeff χ hχ i ht hgen m (∑ n ∈ s, a n * θ^(n)) = if m ∈ s then a m else 0 := by
  rw [map_sum, sum_congr rfl fun n hn => halfCoeff_mul_quantumDividedPower ht hgen (ha n hn) m n,
    sum_ite_eq]

/-- `c₀(s) = s` if `Rᵢ s = 0`. -/
theorem halfCoeff_zero_of_mem {s : Half χ hχ} (hs : s ∈ halfRemoveRightKer χ hχ i) :
    halfCoeff χ hχ i ht hgen 0 s = s := by
  simpa using halfCoeff_mul_quantumDividedPower ht hgen hs 0 0

/-- Only finitely many coefficients of `x` are not `0`. -/
theorem exists_halfCoeff_eq_zero (x : Half χ hχ) :
    ∃ N, ∀ m, N ≤ m → halfCoeff χ hχ i ht hgen m x = 0 := by
  obtain ⟨N, hN⟩ := ((halfStringEquiv χ hχ i ht hgen).symm
    (halfReverse χ hχ x)).support.exists_nat_subset_range
  refine ⟨N, fun m hm => ?_⟩
  rw [halfCoeff_apply, Finsupp.notMem_support_iff.1 fun h => not_lt.2 hm (mem_range.1 (hN h)),
    ZeroMemClass.coe_zero, map_zero]

/-- **The decomposition at a generator**: `x = ∑ₘ cₘ(x) θᵢ^(m)`. -/
theorem sum_halfCoeff_mul {x : Half χ hχ} {N : ℕ}
    (hN : ∀ m, N ≤ m → halfCoeff χ hχ i ht hgen m x = 0) :
    ∑ m ∈ range N, halfCoeff χ hχ i ht hgen m x * θ^(m) = x := by
  have h := (halfStringEquiv χ hχ i ht hgen).apply_symm_apply (halfReverse χ hχ x)
  rw [coe_halfStringEquiv, halfStringMap_apply, Finsupp.sum_of_support_subset _ (s := range N)
    (fun m hm => ?_) _ (by simp)] at h
  · refine (halfReverse χ hχ).injective ?_
    rw [map_sum, ← h]
    refine sum_congr rfl fun m _ => ?_
    rw [halfReverse_mul, halfReverse_quantumDividedPower, halfReverse_generator, halfCoeff_apply,
      halfReverse_halfReverse]
  · by_contra hmN
    refine Finsupp.mem_support_iff.1 hm (Subtype.ext ?_)
    have h0 := hN m (by simpa using hmN)
    rwa [halfCoeff_apply, LinearEquiv.map_eq_zero_iff] at h0

/-! ### Products -/

/-- `cₘ(s x) = s cₘ(x)` if `Rᵢ s = 0`. -/
theorem halfCoeff_mul_of_mem {s : Half χ hχ} (hs : s ∈ halfRemoveRightKer χ hχ i) (m : ℕ)
    (x : Half χ hχ) :
    halfCoeff χ hχ i ht hgen m (s * x) = s * halfCoeff χ hχ i ht hgen m x := by
  obtain ⟨N, hN⟩ := exists_halfCoeff_eq_zero ht hgen x
  conv_lhs => rw [← sum_halfCoeff_mul ht hgen hN]
  conv_rhs => rw [← sum_halfCoeff_mul ht hgen hN]
  simp only [mul_sum, map_sum, ← mul_assoc]
  refine sum_congr rfl fun n _ => ?_
  rw [halfCoeff_mul_quantumDividedPower ht hgen (mul_mem hs (halfCoeff_mem ht hgen n x)),
    halfCoeff_mul_quantumDividedPower ht hgen (halfCoeff_mem ht hgen n x), mul_ite, mul_zero]

/-- **The coefficients of a product**: `cₘ(x y) = ∑ₜ cₜ(x) cₘ(θᵢ^(t) y)`. -/
theorem halfCoeff_mul_eq_sum {x : Half χ hχ} {N : ℕ}
    (hN : ∀ m, N ≤ m → halfCoeff χ hχ i ht hgen m x = 0) (m : ℕ) (y : Half χ hχ) :
    halfCoeff χ hχ i ht hgen m (x * y) = ∑ n ∈ range N,
      halfCoeff χ hχ i ht hgen n x * halfCoeff χ hχ i ht hgen m (θ^(n) * y) := by
  conv_lhs => rw [← sum_halfCoeff_mul ht hgen hN]
  rw [sum_mul, map_sum]
  exact sum_congr rfl fun n _ => by
    rw [mul_assoc, halfCoeff_mul_of_mem ht hgen (halfCoeff_mem ht hgen n x)]

/-- `cₘ(x θᵢ^(s)) = [m choose s] cₘ₋ₛ(x)`. For `s > m` the coefficient is `0`. -/
theorem halfCoeff_mul_quantumDividedPower_self (x : Half χ hχ) (s m : ℕ) :
    halfCoeff χ hχ i ht hgen m (x * θ^(s)) =
      quantumBinomial t m s • halfCoeff χ hχ i ht hgen (m - s) x := by
  obtain ⟨N, hN⟩ := exists_halfCoeff_eq_zero ht hgen x
  have hterm (n : ℕ) : halfCoeff χ hχ i ht hgen m (halfCoeff χ hχ i ht hgen n x * θ^(n) * θ^(s)) =
      if m = n + s then quantumBinomial t m s • halfCoeff χ hχ i ht hgen n x else 0 := by
    rw [mul_assoc, quantumDividedPower_mul_quantumDividedPower _ (hgen _), mul_smul_comm, map_smul,
      halfCoeff_mul_quantumDividedPower ht hgen (halfCoeff_mem ht hgen n x)]
    split_ifs with h
    · rw [h, ← quantumBinomial_symm _ (Nat.le_add_right n s), Nat.add_sub_cancel_left]
    · rw [smul_zero]
  conv_lhs => rw [← sum_halfCoeff_mul ht hgen hN]
  rw [sum_mul, map_sum, sum_congr rfl fun n _ => hterm n]
  rcases lt_or_ge m s with hms | hms
  · rw [quantumBinomial_eq_zero_of_lt _ hms, zero_smul]
    exact sum_eq_zero fun n _ => ite_eq_right (by omega)
  · by_cases h : m - s < N
    · rw [sum_eq_single_of_mem (m - s) (mem_range.2 h) fun n _ hn => ite_eq_right (by omega),
        ite_eq_left (by omega)]
    · rw [hN _ (not_lt.1 h), smul_zero]
      exact sum_eq_zero fun n hn => ite_eq_right (by have := mem_range.1 hn; omega)

/-- The diagonal scaling `θₗ ↦ aₗ θₗ` multiplies the coefficient of `θᵢ^(m)` by `aᵢᵐ`. -/
theorem halfCoeff_halfScale (a : I → K) (m : ℕ) (x : Half χ hχ) :
    halfCoeff χ hχ i ht hgen m (halfScale χ hχ a x) =
      a i ^ m • halfScale χ hχ a (halfCoeff χ hχ i ht hgen m x) := by
  obtain ⟨N, hN⟩ := exists_halfCoeff_eq_zero ht hgen x
  have hterm (n : ℕ) : halfCoeff χ hχ i ht hgen m
      (halfScale χ hχ a (halfCoeff χ hχ i ht hgen n x * θ^(n))) =
        if m = n then a i ^ m • halfScale χ hχ a (halfCoeff χ hχ i ht hgen m x) else 0 := by
    rw [map_mul, map_quantumDividedPower, halfScale_generator, quantumDividedPower_smul,
      mul_smul_comm, map_smul, halfCoeff_mul_quantumDividedPower ht hgen
        (halfScale_mem_halfRemoveRightKer a (halfCoeff_mem ht hgen n x))]
    split_ifs with h
    · rw [h]
    · rw [smul_zero]
  conv_lhs => rw [← sum_halfCoeff_mul ht hgen hN]
  rw [map_sum, map_sum, sum_congr rfl fun n _ => hterm n, sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [hN m (by simpa using h), map_zero, smul_zero]

/-! ### Strings -/

section Strings

variable {w : Half χ hχ} (hw : w ∈ halfRemoveRightKer χ hχ i) {a : ℤ}
  (ha : halfScale χ hχ (χ i) w = t ^ a • w)
include ht hw ha

/-- The string of length `r` of `w` under `θᵢ` lies in the kernel of `Rᵢ`, if `Rᵢ w = 0`, the
scaling `θⱼ ↦ χ i j θⱼ` multiplies `w` by `tᵃ`, `χ i i = t²`, and `[r]! ≠ 0` at `t`. -/
theorem qCommString_mem_halfRemoveRightKer_of_halfScale {r : ℕ} (hr : quantumFactorial t r ≠ 0) :
    qCommString t a (halfGenerator χ hχ i) w r ∈ halfRemoveRightKer χ hχ i := by
  induction r with
  | zero => rwa [qCommString_zero]
  | succ r ih =>
    have ht0 := ne_zero_of_quantumFactorial_ne_zero r.succ_ne_zero hr
    have hS := ih (quantumFactorial_ne_zero_of_le r.le_succ hr)
    set S := qCommString t a (halfGenerator χ hχ i) w with hSdef
    have hscale : halfScale χ hχ (χ i) (S r) = t ^ (a + 2 * r) • S r := by
      rw [hSdef, map_qCommString, halfScale_generator, ha, qCommString_smul, ht, ← pow_mul,
        add_comm, zpow_add₀ ht0]
      norm_cast
    have h := mul_qCommString_sub (q := t) (a := a) (halfGenerator χ hχ i) w hr
    rw [← hSdef, ← smul_mul_assoc, ← hscale, ← halfAd_apply] at h
    have h1 := Subalgebra.smul_mem _ (h ▸ halfAd_mem_halfRemoveRightKer hS)
      (quantumInteger t ((r : ℤ) + 1))⁻¹
    rwa [inv_smul_smul₀ (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hr)] at h1

/-- Let `Rᵢ w = 0`, and let the scaling `θⱼ ↦ χ i j θⱼ` multiply `w` by `tᵃ`. Then `cₘ(θᵢ^(n) w)` is
`0` for `m > n`, and otherwise `t^(m (a + n - m))` times the string of length `n - m` of `w` under
`θᵢ`. -/
theorem halfCoeff_quantumDividedPower_mul (m n : ℕ) :
    halfCoeff χ hχ i ht hgen m (θ^(n) * w) =
      if m ≤ n then t ^ ((m : ℤ) * (a + (n - m : ℕ))) •
        qCommString t a (halfGenerator χ hχ i) w (n - m) else 0 := by
  rw [quantumDividedPower_mul_eq_sum_qCommString a _ _ (hgen n), map_sum]
  simp only [map_smul, halfCoeff_mul_quantumDividedPower ht hgen
    (qCommString_mem_halfRemoveRightKer_of_halfScale ht hw ha (hgen _)), smul_ite, smul_zero]
  split_ifs with h
  · rw [sum_eq_single_of_mem (n - m) (mem_range.2 (by omega)) fun r hr hrm =>
      ite_eq_right (by have := mem_range.1 hr; omega), ite_eq_left (by omega),
      Nat.sub_sub_self h]
  · exact sum_eq_zero fun r _ => ite_eq_right (by omega)

end Strings

/-- `cₘ(θᵢ^(n) θⱼ^(r))` for `j ≠ i`, where `χ i j = tᵃ`: it is `0` for `m > n`, and otherwise a
power of `t` times the string of length `n - m` of `θⱼ^(r)` under `θᵢ`. The divided power `θⱼ^(r)`
can be taken at any parameter `p`. -/
theorem halfCoeff_quantumDividedPower_mul_of_ne {j : I} (hij : i ≠ j) {a : ℤ}
    (ha : χ i j = t ^ a) (p : K) (m n r : ℕ) :
    halfCoeff χ hχ i ht hgen m (θ^(n) * quantumDividedPower p (halfGenerator χ hχ j) r) =
      if m ≤ n then t ^ ((m : ℤ) * (a * r + (n - m : ℕ))) •
        qCommString t (a * r) (halfGenerator χ hχ i)
          (quantumDividedPower p (halfGenerator χ hχ j) r) (n - m) else 0 := by
  refine halfCoeff_quantumDividedPower_mul ht hgen ?_ ?_ m n
  · rw [mem_halfRemoveRightKer]
    exact halfRemoveRight_quantumDividedPower_of_ne _ hχ hij p r
  · rw [map_quantumDividedPower, halfScale_generator, quantumDividedPower_smul, ha, zpow_mul,
      zpow_natCast]

end TauCeti
