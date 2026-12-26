/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.Polynomial.PermutationPolynomial
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.Galois.Group
import TauCeti.FieldTheory.Finite.NormOne
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Dickson permutation polynomials

Let `K` be a finite field with `q` elements and `a ∈ K` nonzero. The Dickson polynomial
`D_k(X, a)` (Mathlib's `dickson 1 a k`) is a permutation polynomial of `K` exactly when `k` is
coprime to `q² - 1`.

The proof takes place in a quadratic extension `L` of `K`, which has `q²` elements. Every `b ∈ K` is
`β + a / β` for a nonzero `β ∈ L`, a root of `X ^ 2 - b X + a`, and then
`D_k(b, a) = β ^ k + (a / β) ^ k` by `Polynomial.dickson_one_eval_add`. Two such representations
`β + a / β = γ + a / γ` agree exactly when `γ = β` or `γ = a / β`.

* If `k` is coprime to `q² - 1`, then `y ↦ y ^ k` is injective on `L`, and `D_k(b) = D_k(c)` forces
  the representations of `b` and `c` to agree up to `β ↦ a / β`, so `b = c`.
* Conversely, let `D_k` be injective on `K` and let `ζ ≠ 1` be a `k`-th root of unity in `L`. For
  `y` in a set `S` of nonzero elements with `y + a / y` and `ζ y + a / (ζ y)` in `K`, the values
  of `D_k` at these two points agree, so `ζ y = a / y`. This makes `S` a set of square roots of
  `a / ζ`, so `S` has at most two elements. If a prime `r` divides both `k` and
  `q² - 1 = (q + 1) (q - 1)`, take `ζ` of order `r`. If `r ∣ q + 1`, the set
  `S = {y ∈ L | y ^ (q + 1) = a}` has `q + 1 > 2` elements. Otherwise `r ∣ q - 1`, so `ζ ∈ K`, and
  `S = Kˣ` has `q - 1` elements; this forces `q = 3` and `r = 2`, which divides `q + 1` after
  all.

## Main statements

* `Polynomial.isPermutationPolynomial_dickson_iff`: for `a ≠ 0`, `D_k(X, a)` permutes `K` exactly
  when `gcd(k, q² - 1) = 1`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997: Theorem 7.16, p. 356.
-/

public section

namespace Polynomial

open Module

variable {K : Type*} [Field K]

section Extension

variable {L : Type*} [Field L] [Algebra K L] {a : K} {k : ℕ}

/-- If `w ≠ 0` and `w + a / w` is the image of `c ∈ K`, then `D_k(c, a)` maps to
`w ^ k + (a / w) ^ k`. -/
private theorem algebraMap_dickson_eval {c : K} {w : L} (hw : w ≠ 0)
    (hc : algebraMap K L c = w + algebraMap K L a / w) :
    algebraMap K L ((dickson 1 a k).eval c) = w ^ k + (algebraMap K L a / w) ^ k := by
  rw [← aeval_algebraMap_apply_eq_algebraMap_eval, hc, ← eval_map_algebraMap, map_dickson]
  exact dickson_one_eval_add (mul_div_cancel₀ _ hw) k

/-- If `D_k(X, a)` is injective on `K`, and nonzero `u, v` with `u ^ k = v ^ k` give elements
`u + a / u` and `v + a / v` of `K`, then `u = v` or `u * v = a`. -/
private theorem eq_or_mul_eq_of_pow_eq
    (hinj : Function.Injective fun c : K ↦ (dickson 1 a k).eval c) {u v : L} (hu : u ≠ 0)
    (hv : v ≠ 0) (hu' : u + algebraMap K L a / u ∈ Set.range (algebraMap K L))
    (hv' : v + algebraMap K L a / v ∈ Set.range (algebraMap K L)) (huv : u ^ k = v ^ k) :
    u = v ∨ u * v = algebraMap K L a := by
  obtain ⟨b, hb⟩ := hu'
  obtain ⟨c, hc⟩ := hv'
  have hbc : b = c := hinj <| (algebraMap K L).injective <| by
    simp only [algebraMap_dickson_eval hu hb, algebraMap_dickson_eval hv hc, div_pow, huv]
  subst hbc
  have h : (u - v) * (u * v - algebraMap K L a) = 0 := by
    have h := hb.symm.trans hc
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.1 h with h | h
  · exact .inl (sub_eq_zero.1 h)
  · exact .inr (sub_eq_zero.1 h)

/-- Over a finite field `K`, every `b ∈ K` is `β + a / β` for a nonzero `β` in a quadratic
extension `L`: a root of `X ^ 2 - b X + a`. -/
private theorem exists_add_div_eq [Finite K] (hL : finrank K L = 2) (ha : a ≠ 0)
    (b : K) : ∃ β : L, β ≠ 0 ∧ algebraMap K L b = β + algebraMap K L a / β := by
  classical
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  set f : K[X] := X ^ 2 - C b * X + C a with hf
  have hdeg : f.natDegree = 2 := by rw [hf]; compute_degree!
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hsplit : (f.map (algebraMap K L)).Splits := by
    rw [splits_map_iff_lcm_natDegree_dvd_finrank, hL]
    refine Multiset.lcm_dvd.2 fun d hd ↦ ?_
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hd
    have h1 := (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg).natDegree_pos
    have h2 : g.natDegree ≤ 2 :=
      hdeg ▸ natDegree_le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg) hf0
    obtain h | h : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
    all_goals simp [h]
  obtain ⟨β, hβ⟩ := hsplit.exists_eval_eq_zero (by
    rw [degree_map, degree_eq_natDegree hf0, hdeg]; exact two_ne_zero)
  have hβ' : β ^ 2 - algebraMap K L b * β + algebraMap K L a = 0 := by simpa [hf] using hβ
  have hβ0 : β ≠ 0 := by
    rintro rfl
    simp [ha] at hβ'
  refine ⟨β, hβ0, ?_⟩
  field_simp
  linear_combination -hβ'

/-- If `k` is coprime to `|L| - 1` for a quadratic extension `L` of the finite field `K`, then
`D_k(X, a)` is injective on `K`. -/
private theorem injective_dickson_eval_of_coprime [Finite K] (hL : finrank K L = 2)
    (ha : a ≠ 0) (hk : (Nat.card L - 1).Coprime k) :
    Function.Injective fun c : K ↦ (dickson 1 a k).eval c := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hcard : Nat.card L = Nat.card K ^ 2 := hL ▸ Module.natCard_eq_pow_finrank (K := K)
    have := Finite.one_lt_card (α := K)
    rw [Nat.coprime_zero_right, hcard] at hk
    have : 4 ≤ Nat.card K ^ 2 := by nlinarith
    omega
  have hpow := (TauCeti.pow_left_bijective_of_coprime hk0 hk).1
  intro b c hbc
  obtain ⟨β, hβ, hb⟩ := exists_add_div_eq hL ha b
  obtain ⟨γ, hγ, hc⟩ := exists_add_div_eq hL ha c
  have hbc' := congrArg (algebraMap K L) hbc
  simp only [algebraMap_dickson_eval hβ hb, algebraMap_dickson_eval hγ hc] at hbc'
  set a' := algebraMap K L a
  -- Two pairs with the same sum and the same product agree up to order.
  have h : (β ^ k - γ ^ k) * (β ^ k - (a' / γ) ^ k) = 0 := by
    have hmul : β ^ k * (a' / β) ^ k = γ ^ k * (a' / γ) ^ k := by
      rw [← mul_pow, ← mul_pow, mul_div_cancel₀ _ hβ, mul_div_cancel₀ _ hγ]
    linear_combination β ^ k * hbc' - hmul
  apply (algebraMap K L).injective
  rw [hb, hc]
  rcases mul_eq_zero.1 h with h | h
  · rw [hpow (sub_eq_zero.1 h)]
  · rw [hpow (sub_eq_zero.1 h), div_div_cancel₀ (by simpa [a'] using ha), add_comm]

/-- Let `D_k(X, a)` be injective on `K`, and let `ζ ≠ 1` be a `k`-th root of unity in an extension
`L`. Then at most two nonzero `y ∈ L` have both `y + a / y` and `ζ y + a / (ζ y)` in `K`: each of
them is a square root of `a / ζ`, since `D_k` takes the same value at the two points. -/
private theorem natCard_le_two_of_injective
    (hinj : Function.Injective fun c : K ↦ (dickson 1 a k).eval c) {ζ : Lˣ} (hζ : (ζ : L) ≠ 1)
    (hζk : (ζ : L) ^ k = 1) {α : Type*} {ι : α → L} (hι : Function.Injective ι)
    (h0 : ∀ y, ι y ≠ 0) (hmem : ∀ y, ι y + algebraMap K L a / ι y ∈ Set.range (algebraMap K L))
    (hmem' : ∀ y, ζ * ι y + algebraMap K L a / (ζ * ι y) ∈ Set.range (algebraMap K L)) :
    Nat.card α ≤ 2 := by
  classical
  set a' := algebraMap K L a
  have key (y : α) : ι y ^ 2 = a' / ζ := by
    rw [eq_div_iff ζ.ne_zero, mul_comm]
    rcases eq_or_mul_eq_of_pow_eq hinj (h0 y) (mul_ne_zero ζ.ne_zero (h0 y)) (hmem y) (hmem' y)
      (by rw [mul_pow, hζk, one_mul]) with h | h
    · exact absurd (mul_right_cancel₀ (h0 y) (h.symm.trans (one_mul _).symm)) hζ
    · linear_combination h
  refine (Nat.card_le_card_of_injective (β := nthRootsFinset 2 (a' / ζ))
    (fun y ↦ ⟨ι y, (mem_nthRootsFinset two_pos _).2 (key y)⟩)
    fun y z hyz ↦ hι (congrArg Subtype.val hyz)).trans ?_
  rw [Nat.card_eq_finsetCard, nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots 2 _)

/-- Let `D_k(X, a)` be injective on the finite field `K` with `q` elements, with `a ≠ 0`, and let
`ζ ≠ 1` be a `k`-th root of unity in a quadratic extension `L` with `ζ ^ (q + 1) = 1`. Then
`q + 1 ≤ 2`, which is impossible: the `q + 1` elements `w ∈ L` with `w ^ (q + 1) = a` all have
`w + a / w` in `K`, being the trace `w + w ^ q` of `w`, and multiplication by `ζ` permutes them. -/
private theorem natCard_add_one_le_two [Finite K] (hL : finrank K L = 2) (ha : a ≠ 0)
    (hinj : Function.Injective fun c : K ↦ (dickson 1 a k).eval c) {ζ : Lˣ} (hζ : (ζ : L) ≠ 1)
    (hζk : (ζ : L) ^ k = 1) (hζq : (ζ : L) ^ (Nat.card K + 1) = 1) : Nat.card K + 1 ≤ 2 := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have : Finite L := Module.finite_of_finite K
  set q := Nat.card K
  have hcard : Nat.card L = q ^ 2 := hL ▸ Module.natCard_eq_pow_finrank (K := K)
  set a' := algebraMap K L a
  have ha' : a' ≠ 0 := by simpa [a'] using ha
  have hmem (w : L) (hw : w ^ (q + 1) = a') :
      w ≠ 0 ∧ w + a' / w ∈ Set.range (algebraMap K L) := by
    have hw0 : w ≠ 0 := by rintro rfl; exact ha' (by simpa using hw.symm)
    refine ⟨hw0, Algebra.trace K L w, ?_⟩
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hL, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, pow_one, ← hw, pow_succ,
      mul_div_cancel_right₀ _ hw0]
  have hζw (w : {w : L // w ^ (q + 1) = a'}) : (ζ * w : L) ^ (q + 1) = a' := by
    rw [mul_pow, hζq, one_mul, w.property]
  have h := natCard_le_two_of_injective hinj hζ hζk Subtype.val_injective
    (fun w ↦ (hmem w w.property).1) (fun w ↦ (hmem w w.property).2) (fun w ↦ (hmem _ (hζw w)).2)
  rwa [TauCeti.FiniteField.natCard_pow_succ_eq hcard (by rw [← map_pow, TauCeti.pow_natCard])
    ha'] at h

/-- Let `D_k(X, a)` be injective on the field `K` with `q` elements, and let `ζ ≠ 1` be a `k`-th
root of unity of `L` lying in `K`. Then `q - 1 ≤ 2`: the `q - 1` elements `y ∈ Kˣ` all have
`y + a / y` and `ζ y + a / (ζ y)` in `K`. -/
private theorem natCard_sub_one_le_two
    (hinj : Function.Injective fun c : K ↦ (dickson 1 a k).eval c) {ζ : Lˣ} (hζ : (ζ : L) ≠ 1)
    (hζk : (ζ : L) ^ k = 1) (hζK : (ζ : L) ∈ Set.range (algebraMap K L)) :
    Nat.card K - 1 ≤ 2 := by
  obtain ⟨ζ₀, hζ₀⟩ := hζK
  rw [← Nat.card_units]
  exact natCard_le_two_of_injective hinj hζ hζk (ι := fun y : Kˣ ↦ algebraMap K L y)
    ((algebraMap K L).injective.comp Units.val_injective) (fun y ↦ by simp)
    (fun y ↦ ⟨y + a / y, by simp⟩) (fun y ↦ ⟨ζ₀ * y + a / (ζ₀ * y), by simp [hζ₀]⟩)

/-- If `D_k(X, a)` is injective on the finite field `K`, then `k` is coprime to `|L| - 1` for a
quadratic extension `L` of `K`. -/
private theorem coprime_of_injective [Finite K] (hL : finrank K L = 2) (ha : a ≠ 0)
    (hinj : Function.Injective fun c : K ↦ (dickson 1 a k).eval c) :
    (Nat.card L - 1).Coprime k := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have : Finite L := Module.finite_of_finite K
  set q := Nat.card K
  have hq := Finite.one_lt_card (α := K)
  have hcard : Nat.card L = q ^ 2 := hL ▸ Module.natCard_eq_pow_finrank (K := K)
  by_contra h
  -- A root of unity `ζ ≠ 1` of prime order `r` dividing both `q² - 1 = (q + 1) (q - 1)` and `k`.
  obtain ⟨r, hr, hrL, hrk⟩ := Nat.Prime.not_coprime_iff_dvd.1 h
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' (G := Lˣ) r (by rwa [Nat.card_units])
  have hζk : (ζ : L) ^ k = 1 := by
    rw [← Units.val_pow_eq_pow_val, orderOf_dvd_iff_pow_eq_one.1 (hζ ▸ hrk), Units.val_one]
  have hζ1 : (ζ : L) ≠ 1 := fun h1 ↦ hr.one_lt.ne' <| by
    rw [← hζ, orderOf_eq_one_iff, Units.ext_iff, h1, Units.val_one]
  rw [hcard, ← one_pow 2, Nat.sq_sub_sq] at hrL
  have hrq : ¬ r ∣ q + 1 := fun hrq ↦ by
    have := natCard_add_one_le_two hL ha hinj hζ1 hζk <| by
      rw [← Units.val_pow_eq_pow_val, orderOf_dvd_iff_pow_eq_one.1 (hζ ▸ hrq), Units.val_one]
    omega
  -- So `r ∣ q - 1`, and `ζ` lies in `K`. Then `q ≤ 3`, which forces `r = 2` and `q = 3`, so that
  -- `r ∣ q + 1` after all.
  have hrq' : r ∣ q - 1 := (hr.dvd_mul.1 hrL).resolve_left hrq
  have h2 := natCard_sub_one_le_two hinj hζ1 hζk <| by
    simpa using TauCeti.FiniteField.pow_mem_range_algebraMap_of_orderOf_dvd (K := K) (m := 1)
      (a := (ζ : L)) (by rwa [orderOf_units, hζ, one_mul])
  have := Nat.le_of_dvd (by omega) hrq'
  have := hr.two_le
  obtain rfl : r = 2 := by omega
  exact hrq (by rw [show q + 1 = 2 * 2 by omega]; exact dvd_mul_right 2 2)

end Extension

/-- **Dickson permutation polynomials** (Lidl–Niederreiter, Theorem 7.16). Over a finite field `K`
with `q` elements and for `a ≠ 0`, the Dickson polynomial `D_k(X, a) = dickson 1 a k` is a
permutation polynomial of `K` exactly when `k` is coprime to `q² - 1`. -/
theorem isPermutationPolynomial_dickson_iff [Finite K] (k : ℕ) {a : K} (ha : a ≠ 0) :
    IsPermutationPolynomial (dickson 1 a k) ↔ Nat.Coprime k (Nat.card K ^ 2 - 1) := by
  -- Work in Mathlib's quadratic extension `L` of `K`, which has `q²` elements.
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  set L := FiniteField.Extension K p 2
  have hL : finrank K L = 2 := FiniteField.finrank_extension K p 2
  have hcard : Nat.card L = Nat.card K ^ 2 := hL ▸ Module.natCard_eq_pow_finrank (K := K)
  rw [isPermutationPolynomial_iff, ← Finite.injective_iff_bijective, Nat.coprime_comm, ← hcard]
  exact ⟨coprime_of_injective hL ha, injective_dickson_eval_of_coprime hL ha⟩

end Polynomial
