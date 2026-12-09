/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.SmoothNumbers
public import TauCeti.NumberTheory.ArithmeticFunction.DilateSq
import TauCeti.NumberTheory.SmoothNumbers.Basic

/-!
# Smooth and coprime factors of Dirichlet convolutions

Fix `Q : ℕ`. Call `m` `Q`-smooth when `m ∈ Nat.factoredNumbers Q.primeFactors`, that is, when
`m ≠ 0` and every prime factor of `m` is a prime factor of `Q`. For `Q ≠ 0` these are the positive
integers all of whose prime factors divide `Q`, and every positive integer factors uniquely as
`m r` with `m` `Q`-smooth and `r` coprime to `Q`. (For `Q = 0` the only `Q`-smooth number and the
only number coprime to `Q` are both `1`.) Consequently, if `γ` is an arithmetic function supported
on the `Q`-smooth numbers and `b` one supported on the numbers coprime to `Q`, the Dirichlet
convolution `γ * b` takes the value `γ(m) b(r)` at `m r`: its values record both factors
separately. When `b(1) = 1` and `γ ≠ 0`, the product `γ * b` therefore determines `γ` and `b`.

Both sets of indices are closed under multiplication, so functions supported on them stay
supported on them under Dirichlet convolution, and under dilation by squares
(`ArithmeticFunction.dilateSq`).

## Main results

* `ArithmeticFunction.support_mul_subset`, `ArithmeticFunction.support_dilateSq_subset`:
  Dirichlet convolution and dilation by squares keep the support in a set of indices closed under
  multiplication, respectively under squaring.
* `ArithmeticFunction.mul_apply_mul_of_smooth_support_of_coprime_support`:
  `(γ * b)(m r) = γ(m) b(r)` for `γ` supported on the `Q`-smooth numbers, `b` on the numbers
  coprime to `Q`, `m` smooth and `r` coprime to `Q`.
* `ArithmeticFunction.mul_eq_mul_iff_of_smooth_support_of_coprime_support`: in that situation, if
  `b₁ 1 = b₂ 1 = 1` and `γ₁ ≠ 0`, then `γ₁ * b₁ = γ₂ * b₂` exactly when `γ₁ = γ₂` and `b₁ = b₂`.

## References

* T. M. Apostol, *Introduction to analytic number theory*, Chapter 2, for the
  ring of arithmetic functions.
-/

public section

open Finset

namespace ArithmeticFunction

variable {R : Type*}

/-- **Dirichlet convolution keeps supports closed under multiplication.** If `F` and `G` are
supported on a set `T` of indices closed under multiplication, so is `F * G`: a nonzero value
`(F * G)(n)` has a nonzero summand `F(d) G(e)` with `d e = n`. -/
theorem support_mul_subset [Semiring R] {T : Set ℕ} (hT : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)
    {F G : ArithmeticFunction R} (hF : Function.support F ⊆ T) (hG : Function.support G ⊆ T) :
    Function.support (F * G) ⊆ T := fun n hn ↦ by
  rw [Function.mem_support, ArithmeticFunction.mul_apply] at hn
  obtain ⟨⟨d, e⟩, hde, hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [← (Nat.mem_divisorsAntidiagonal.mp hde).1]
  exact hT d (hF (left_ne_zero_of_mul hne)) e (hG (right_ne_zero_of_mul hne))

/-- **Dilation by squares keeps supports closed under squaring.** The dilation `F_□` vanishes
off the squares `m²` of the indices `m` with `F(m) ≠ 0`. -/
theorem support_dilateSq_subset [Zero R] {T : Set ℕ} (hT : ∀ m ∈ T, m ^ 2 ∈ T)
    {F : ArithmeticFunction R} (hF : Function.support F ⊆ T) :
    Function.support F.dilateSq ⊆ T := fun n hn ↦ by
  obtain ⟨m, rfl⟩ := F.exists_eq_sq_of_dilateSq_apply_ne_zero hn
  rw [Function.mem_support, dilateSq_apply_sq] at hn
  exact hT m (hF hn)

/-- **A convolution of a smooth and a coprime function.** Let `γ` be supported on the `Q`-smooth
numbers and `b` on the numbers coprime to `Q`. For `m` smooth and `r` coprime to `Q`,
`(γ * b)(m r) = γ(m) b(r)`: the only factorization `m r = d e` with `d` smooth and `e` coprime to
`Q` is `d = m`, `e = r`. -/
theorem mul_apply_mul_of_smooth_support_of_coprime_support [Semiring R] {Q : ℕ}
    {γ b : ArithmeticFunction R} (hγ : Function.support γ ⊆ Nat.factoredNumbers Q.primeFactors)
    (hb : Function.support b ⊆ {n | n.Coprime Q}) {m r : ℕ}
    (hm : m ∈ Nat.factoredNumbers Q.primeFactors) (hr : r.Coprime Q) :
    (γ * b) (m * r) = γ m * b r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hmr : m * r ≠ 0 := mul_ne_zero (Nat.ne_zero_of_mem_factoredNumbers hm) hr0
  rw [ArithmeticFunction.mul_apply, sum_eq_single (m, r)]
  · rintro ⟨d, e⟩ hde hne
    rw [Nat.mem_divisorsAntidiagonal] at hde
    by_contra H
    have hd : d ∈ Nat.factoredNumbers Q.primeFactors := hγ (left_ne_zero_of_mul H)
    have he : e.Coprime Q := hb (right_ne_zero_of_mul H)
    -- `d ∣ m` because `d` is coprime to `r`, and `e ∣ r` because `e` is coprime to `m`
    obtain ⟨u, hu⟩ := (Nat.coprime_of_mem_factoredNumbers hd hr).dvd_of_dvd_mul_right
      (hde.1 ▸ dvd_mul_right d e)
    obtain ⟨v, hv⟩ := (Nat.coprime_of_mem_factoredNumbers hm he).symm.dvd_of_dvd_mul_left
      (hde.1 ▸ dvd_mul_left e d)
    have huv : u * v = 1 := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (hde.1 ▸ hmr)) ?_
      calc d * e * (u * v) = d * u * (e * v) := by ring
        _ = d * e * 1 := by rw [← hu, ← hv, mul_one, ← hde.1]
    obtain ⟨rfl, rfl⟩ := mul_eq_one.mp huv
    exact hne (by rw [hu, hv, mul_one, mul_one])
  · exact fun h ↦ absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hmr⟩) h

/-- **The factors of a convolution of a smooth and a coprime function are determined by the
product.** Let `γ₁`, `γ₂` be supported on the `Q`-smooth numbers and `b₁`, `b₂` on the numbers
coprime to `Q`, with `b₁ 1 = b₂ 1 = 1` and `γ₁ ≠ 0`. Then `γ₁ * b₁ = γ₂ * b₂` exactly when
`γ₁ = γ₂` and `b₁ = b₂`. Evaluating at `m` smooth gives `γ₁(m) = γ₂(m)`, and then at `m r`, for an
`m` with `γ₁(m) ≠ 0`, gives `b₁(r) = b₂(r)`. -/
theorem mul_eq_mul_iff_of_smooth_support_of_coprime_support [Semiring R]
    [IsLeftCancelMulZero R] {Q : ℕ} {γ₁ γ₂ b₁ b₂ : ArithmeticFunction R}
    (hγ₁ : Function.support γ₁ ⊆ Nat.factoredNumbers Q.primeFactors)
    (hγ₂ : Function.support γ₂ ⊆ Nat.factoredNumbers Q.primeFactors)
    (hb₁ : Function.support b₁ ⊆ {n | n.Coprime Q}) (hb₂ : Function.support b₂ ⊆ {n | n.Coprime Q})
    (h₁ : b₁ 1 = 1) (h₂ : b₂ 1 = 1) (hγ : γ₁ ≠ 0) :
    γ₁ * b₁ = γ₂ * b₂ ↔ γ₁ = γ₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
  have key {m r : ℕ} (hm : m ∈ Nat.factoredNumbers Q.primeFactors) (hr : r.Coprime Q) :
      γ₁ m * b₁ r = γ₂ m * b₂ r := by
    rw [← mul_apply_mul_of_smooth_support_of_coprime_support hγ₁ hb₁ hm hr, h,
      mul_apply_mul_of_smooth_support_of_coprime_support hγ₂ hb₂ hm hr]
  have hγm {m : ℕ} (hm : m ∈ Nat.factoredNumbers Q.primeFactors) : γ₁ m = γ₂ m := by
    simpa only [h₁, h₂, mul_one] using key hm (Nat.coprime_one_left Q)
  have hγeq : γ₁ = γ₂ := by
    ext m
    by_cases hm : m ∈ Nat.factoredNumbers Q.primeFactors
    · exact hγm hm
    · rw [Function.notMem_support.mp fun h ↦ hm (hγ₁ h),
        Function.notMem_support.mp fun h ↦ hm (hγ₂ h)]
  refine ⟨hγeq, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, γ₁ m ≠ 0 := by
    by_contra! H
    exact hγ (ext H)
  have hmQ : m ∈ Nat.factoredNumbers Q.primeFactors := hγ₁ hm
  ext r
  by_cases hr : r.Coprime Q
  · exact mul_left_cancel₀ hm (by rw [key hmQ hr, hγm hmQ])
  · rw [Function.notMem_support.mp fun h ↦ hr (hb₁ h),
      Function.notMem_support.mp fun h ↦ hr (hb₂ h)]

end ArithmeticFunction
