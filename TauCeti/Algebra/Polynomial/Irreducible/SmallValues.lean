/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.Data.Nat.Factorial.BigOperators
import TauCeti.RingTheory.Polynomial.Primitive

/-!
# Pólya's theorem on integer polynomials with small values

A nonzero `g ∈ ℤ[X]` of degree `k` cannot be small at `k + 1` distinct integers: at one of them
`|g|` is at least `k! / 2 ^ k` (Pólya's lemma). Consequently a polynomial `f ∈ ℤ[X]` of degree
`n ≥ 1` whose values at `n` distinct integers are nonzero and smaller than `m! / 2 ^ m` in absolute
value, where `m = ⌈n / 2⌉`, is irreducible over `ℚ` (Pólya's theorem).

For the lemma, let `v₀ < ⋯ < vₖ` be the given integers. By Lagrange interpolation the leading
coefficient of `g`, a nonzero integer, is `∑ i, g(vᵢ) / ∏_{j ≠ i} (vᵢ - vⱼ)`. Since
`∏_{j ≠ i} |vᵢ - vⱼ| ≥ i! (k - i)!` and `∑ i, 1 / (i! (k - i)!) = 2 ^ k / k!`, values all smaller
than `k! / 2 ^ k` would make it smaller than `1` in absolute value.

For the theorem, a factorization over `ℚ` gives by Gauss's lemma a factorization of the primitive
part of `f` into two nonconstant factors in `ℤ[X]`. One of them has degree `k` with `m ≤ k < n`. At
each of the `n ≥ k + 1` given integers its value divides the value of `f`, which is not zero, hence
is smaller than `m! / 2 ^ m ≤ k! / 2 ^ k` in absolute value, contrary to the lemma.

The conclusion is irreducibility over `ℚ` and not in `ℤ[X]`: the polynomial
`2 ((x - 1) ⋯ (x - 10) + 1)` satisfies the hypotheses, with the value `2 < 5! / 2 ^ 5` at
`1, …, 10`, and its content is `2`. For `n ≤ 6` no polynomial satisfies them, since
`m! / 2 ^ m < 1`.

## Main results

* `TauCeti.exists_factorial_div_two_pow_le_abs_eval`: Pólya's lemma.
* `TauCeti.irreducible_of_abs_eval_lt`: Pólya's theorem.

## References

* Adapted from B. Braams, [lean-POLY](https://github.com/bjbraams/lean-POLY),
  `POLY/Irreducibility/SmallValues.lean`.
* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 2.2.8 and its Lemma, p. 58.
* G. Pólya and G. Szegő, *Problems and Theorems in Analysis II*, Springer (1976), Part VIII,
  Problem 118, p. 132.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- **Pólya's lemma**: a nonzero polynomial `g ∈ ℤ[X]` of degree `k` takes, at some point of any
given set of `k + 1` integers, a value of absolute value at least `k! / 2 ^ k`. For `k = 0` this
says that a nonzero integer has absolute value at least `1`. -/
theorem exists_factorial_div_two_pow_le_abs_eval {g : ℤ[X]} (hg : g ≠ 0) {s : Finset ℤ}
    (hs : #s = g.natDegree + 1) :
    ∃ d ∈ s, (g.natDegree.factorial : ℚ) / 2 ^ g.natDegree ≤ |((g.eval d : ℤ) : ℚ)| := by
  -- Otherwise interpolation at the increasing enumeration `v` of `s` bounds the leading coefficient
  -- strictly by `∑ i, (k! / 2 ^ k) / (i! (k - i)!) = 1`.
  by_contra! hlt
  set k := g.natDegree
  set v : Fin (k + 1) → ℤ := ⇑(s.orderEmbOfFin hs)
  have hv : StrictMono v := (s.orderEmbOfFin hs).strictMono
  set G := g.map (Int.castRingHom ℚ)
  have hG : G.degree = k := by
    rw [degree_map_eq_of_injective (RingHom.injective_int _), degree_eq_natDegree hg]
  have hlc := Lagrange.leadingCoeff_eq_sum (s := univ) (v := fun i ↦ (v i : ℚ))
    (Int.cast_injective.comp hv.injective).injOn (P := G) (by
      rw [card_univ, Fintype.card_fin, hG, Nat.cast_add_one])
  have hone : 1 ≤ |G.leadingCoeff| := by
    rw [leadingCoeff_map_of_injective (RingHom.injective_int _), eq_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hg)
  refine hone.not_gt ?_
  calc |G.leadingCoeff|
      ≤ ∑ i, |G.eval (v i : ℚ) / ∏ j ∈ univ.erase i, ((v i : ℚ) - v j)| := by
        rw [hlc]
        exact abs_sum_le_sum_abs _ _
    _ < ∑ i : Fin (k + 1), (k.factorial : ℚ) / 2 ^ k *
          (1 / ((i : ℕ).factorial * (k - i).factorial)) := by
        refine sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ ?_
        have hval : |G.eval (v i : ℚ)| < (k.factorial : ℚ) / 2 ^ k := by
          rw [eval_intCast_map, eq_intCast]
          exact hlt _ (s.orderEmbOfFin_mem hs i)
        have hprod : ((i : ℕ).factorial * (k - i).factorial : ℚ) ≤
            |∏ j ∈ univ.erase i, ((v i : ℚ) - v j)| := by
          rw [abs_prod]
          exact_mod_cast hv.factorial_mul_factorial_le_prod_abs_sub i
        rw [abs_div, mul_one_div]
        exact div_lt_div₀ hval hprod (by positivity) (by positivity)
    _ = 1 := by
        rw [← mul_sum, Fin.sum_univ_eq_sum_range
          (fun i ↦ 1 / ((i.factorial : ℚ) * (k - i).factorial)),
          Nat.sum_range_one_div_factorial_mul_factorial]
        field_simp

/-- The step of Pólya's theorem for one factor: a polynomial `g ∈ ℤ[X]` of degree at least
`m ≥ 1` does not have all its values at more than `deg g` integers smaller than `m! / 2 ^ m` in
absolute value. -/
private theorem card_le_natDegree_of_abs_eval_lt {g : ℤ[X]} {m : ℕ} (hm : 1 ≤ m)
    (hmg : m ≤ g.natDegree) {s : Finset ℤ}
    (hs : ∀ b ∈ s, |((g.eval b : ℤ) : ℚ)| < (m.factorial : ℚ) / 2 ^ m) : #s ≤ g.natDegree := by
  by_contra! hcard
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hcard)
  obtain ⟨d, hd, hle⟩ := exists_factorial_div_two_pow_le_abs_eval
    (ne_zero_of_natDegree_gt (Nat.lt_of_lt_of_le hm hmg)) ht
  exact ((Nat.monotoneOn_factorial_div_two_pow (K := ℚ) hm (hm.trans hmg) hmg).trans hle).not_gt
    (hs d (hts hd))

/-- **Pólya's theorem**: let `f ∈ ℤ[X]` have degree `n ≥ 1` and put `m = ⌈n / 2⌉`. If the values
of `f` at `n` distinct integers are nonzero and smaller than `m! / 2 ^ m` in absolute value, then
`f` is irreducible over `ℚ`. It need not be irreducible in `ℤ[X]`, since its content may be greater
than `1`. For `n ≤ 6` there is no such `f`, since `m! / 2 ^ m < 1`. -/
theorem irreducible_of_abs_eval_lt {f : ℤ[X]} (hn : 0 < f.natDegree) {s : Finset ℤ}
    (hs : #s = f.natDegree) (hs0 : ∀ b ∈ s, f.eval b ≠ 0)
    (hsm : ∀ b ∈ s, |((f.eval b : ℤ) : ℚ)| <
      (((f.natDegree + 1) / 2).factorial : ℚ) / 2 ^ ((f.natDegree + 1) / 2)) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  -- Pass to the primitive part, which is irreducible over `ℚ` if it is irreducible in `ℤ[X]`.
  have hc : (f.content : ℚ) ≠ 0 := by
    exact_mod_cast content_eq_zero_iff.not.mpr (ne_zero_of_natDegree_gt hn)
  have hmap : f.map (Int.castRingHom ℚ) =
      C (f.content : ℚ) * f.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [f.eq_C_content_mul_primPart, Polynomial.map_mul, map_C, eq_intCast]
  have hprim := f.isPrimitive_primPart
  rw [hmap, irreducible_isUnit_mul (isUnit_C.mpr hc.isUnit),
    ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  refine ⟨fun hu ↦ ?_, fun g h hgh ↦ ?_⟩
  · rw [hprim.isUnit_iff_natDegree_eq_zero, natDegree_primPart] at hu
    omega
  rw [(isPrimitive_of_dvd hprim ⟨h, hgh⟩).isUnit_iff_natDegree_eq_zero,
    (isPrimitive_of_dvd hprim ⟨g, hgh.trans (mul_comm g h)⟩).isUnit_iff_natDegree_eq_zero]
  by_contra! hdeg
  have hsum : g.natDegree + h.natDegree = f.natDegree := by
    rw [← natDegree_primPart f, hgh,
      natDegree_mul (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hdeg.1))
        (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hdeg.2))]
  -- A factor of `f` is at most `|f(b)|` in absolute value at each `b ∈ s`, so that a factor of
  -- degree at least `⌈n / 2⌉` has degree at least `n`.
  have hfac {q : ℤ[X]} (hq : q ∣ f) (hqn : (f.natDegree + 1) / 2 ≤ q.natDegree) :
      f.natDegree ≤ q.natDegree := by
    rw [← hs]
    refine card_le_natDegree_of_abs_eval_lt (by omega) hqn fun b hb ↦ lt_of_le_of_lt ?_ (hsm b hb)
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr (hs0 b hb)) ((abs_dvd_abs _ _).mpr (eval_dvd hq))
  have hgf := hfac ((Dvd.intro h hgh.symm).trans f.primPart_dvd)
  have hhf := hfac ((Dvd.intro_left g hgh.symm).trans f.primPart_dvd)
  omega

end TauCeti
