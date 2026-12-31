/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
-- Proof-only: Bézout's identity for `Finset.gcd` over the Euclidean domain `ℤ`.
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Greatest common divisors of finite families

Natural numbers `f i`, `i ∈ s`, have greatest common divisor `1` in `ℕ` if and only if some
integer combination of them is `1`. Mathlib's `Finset.gcd_eq_sum_mul` gives the forward direction
for the gcd computed in `ℤ`; this file transfers it to the gcd in `ℕ`, where the hypothesis is
usually established, for instance by `Finset.gcd_div_eq_one`.

An element of a monoid has power one for the greatest common divisor of `f i`, `i ∈ s`, exactly
when it has power one for every `f i` (`Finset.pow_gcd_eq_one`), the finite form of Mathlib's
`pow_gcd_eq_one` for two exponents.

For natural-valued families, subtracting one entry from another preserves the gcd under the
hypotheses of `Finset.gcd_update_sub`, and `gcd = 1` with `1 < ∑ w` forces two distinct positive
entries (`Finset.exists_two_pos_of_gcd_eq_one_of_one_lt_sum`). In a normalized GCD monoid, a
finite family's gcd vanishes exactly when the family is zero (`Finset.gcd_univ_eq_zero_iff`), and
the gcd of a two-entry family is the binary gcd (`Finset.gcd_fin_two`).

For a family of natural numbers with least common multiple `L`, the cofactors `L / f i` are coprime
when the family is nonempty and has no zero entry (`Finset.gcd_lcm_div_eq_one`), and their least
common multiple is `L / s.gcd f` (`Finset.lcm_lcm_div_eq_lcm_div_gcd`).

## Main results

* `Finset.gcd_eq_one_iff_exists_sum_natCast_mul_eq_one`: `s.gcd f = 1` in `ℕ` if and only if
  `∑ i ∈ s, f i * c i = 1` for some `c : ι → ℤ`.
* `Finset.natCast_gcd`: the gcd in `ℕ` of natural numbers, cast to `ℤ`, is their gcd in `ℤ`.
* `Finset.pow_gcd_eq_one`: `a ^ s.gcd f = 1` if and only if `a ^ f i = 1` for every `i ∈ s`.
* `Finset.gcd_update_sub`: subtracting `f i` from `f j` (`i ∈ s`, `i ≠ j`, `f i ≤ f j`)
  leaves `s.gcd f` unchanged.
* `Finset.gcd_univ_eq_zero_iff`: on a `Fintype`, `univ.gcd f = 0 ↔ f = 0`.
* `Finset.exists_two_pos_of_gcd_eq_one_of_one_lt_sum`: a primitive family with sum `> 1` has two
  distinct positive entries.
* `Finset.gcd_fin_two`: `univ.gcd ![a, b] = gcd a b`.
* `Finset.gcd_lcm_div_eq_one`: `s.gcd (fun i ↦ s.lcm f / f i) = 1` for nonempty `s` and nonzero
  `f i`.
* `Finset.lcm_lcm_div_eq_lcm_div_gcd`: `s.lcm (fun i ↦ s.lcm f / f i) = s.lcm f / s.gcd f` for
  nonempty `s`.
* `Finset.gcd_prod_dvd_prod_gcd`: `gcd b (∏ i ∈ s, a i) ∣ ∏ i ∈ s, gcd b (a i)`.
* `Finset.associated_prod_gcd_of_dvd_prod`: `∏ i ∈ s, gcd b (a i)` is associated to `b` if `b`
  divides `∏ i ∈ s, a i` and the `a i` are pairwise relatively prime.
-/

public section

namespace Finset

/-- Bézout's identity for natural numbers: `f i`, `i ∈ s`, have greatest common divisor `1` if
and only if some integer combination `∑ i ∈ s, f i * c i` is `1`. -/
theorem gcd_eq_one_iff_exists_sum_natCast_mul_eq_one {ι : Type*} {s : Finset ι} {f : ι → ℕ} :
    s.gcd f = 1 ↔ ∃ c : ι → ℤ, ∑ i ∈ s, (f i : ℤ) * c i = 1 := by
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨c, hc⟩ := s.gcd_eq_sum_mul fun i => (f i : ℤ)
    refine ⟨c, hc ▸ Int.eq_one_of_dvd_one Int.finsetGcd_nonneg ?_⟩
    -- The gcd in `ℤ` divides every `f i`, hence also their gcd `1` in `ℕ`.
    rw [← Nat.cast_one, ← h]
    exact Int.dvd_natCast.2 <| Finset.dvd_gcd fun i hi => Int.dvd_natCast.1 (Finset.gcd_dvd hi)
  · -- The gcd in `ℕ` divides every `f i`, hence also the combination `1`.
    refine Nat.dvd_one.1 <| Int.natCast_dvd_natCast.1 ?_
    rw [Nat.cast_one, ← hc]
    exact Finset.dvd_sum fun i hi => (Int.natCast_dvd_natCast.2 (Finset.gcd_dvd hi)).mul_right _

/-- The greatest common divisor in `ℕ` of natural numbers `f i`, `i ∈ s`, cast to `ℤ`, is their
greatest common divisor in `ℤ`. -/
@[simp, norm_cast]
theorem natCast_gcd {ι : Type*} {s : Finset ι} {f : ι → ℕ} :
    ((s.gcd f : ℕ) : ℤ) = s.gcd (fun i ↦ (f i : ℤ)) :=
  Int.dvd_antisymm (Int.natCast_nonneg _) Int.finsetGcd_nonneg
    (Finset.dvd_gcd fun _ hi ↦ Int.natCast_dvd_natCast.2 (Finset.gcd_dvd hi))
    (Int.dvd_natCast.2 <| Finset.dvd_gcd fun _ hi ↦ Int.dvd_natCast.1 (Finset.gcd_dvd hi))

/-- An element of a monoid has power one for the greatest common divisor of the exponents `f i`,
`i ∈ s`, exactly when it has power one for each of them. -/
theorem pow_gcd_eq_one {M ι : Type*} [Monoid M] (a : M) {s : Finset ι} {f : ι → ℕ} :
    a ^ s.gcd f = 1 ↔ ∀ i ∈ s, a ^ f i = 1 := by
  simp only [← orderOf_dvd_iff_pow_eq_one, Finset.dvd_gcd_iff]

/-- Subtracting `f i` from `f j` (`i ∈ s`, `i ≠ j`, `f i ≤ f j`) leaves the greatest common
divisor of a finite family of natural numbers over `s` unchanged. -/
theorem gcd_update_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) {i j : ι}
    (hi : i ∈ s) (hij : i ≠ j) (hle : f i ≤ f j) :
    s.gcd (Function.update f j (f j - f i)) = s.gcd f := by
  refine Nat.dvd_antisymm (Finset.dvd_gcd fun k hk ↦ ?_) (Finset.dvd_gcd fun k hk ↦ ?_)
  · by_cases hkj : k = j
    · subst hkj
      have hk' := Finset.gcd_dvd hk (f := Function.update f k (f k - f i))
      have hi' := Finset.gcd_dvd hi (f := Function.update f k (f k - f i))
      rw [Function.update_self] at hk'
      rw [Function.update_of_ne hij] at hi'
      simpa [Nat.sub_add_cancel hle] using Nat.dvd_add hk' hi'
    · simpa [hkj] using Finset.gcd_dvd hk (f := Function.update f j (f j - f i))
  · by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self]
      exact Nat.dvd_sub (Finset.gcd_dvd hk) (Finset.gcd_dvd hi)
    · simpa [hkj] using Finset.gcd_dvd hk (f := f)

/-- On a finite type, the gcd of a function is zero exactly when it is zero at every index. -/
@[simp]
theorem gcd_univ_eq_zero_iff {ι α : Type*} [Fintype ι] [CommMonoidWithZero α]
    [NormalizedGCDMonoid α] {f : ι → α} : univ.gcd f = 0 ↔ f = 0 := by
  simp only [gcd_eq_zero_iff, mem_univ, true_implies, funext_iff, Pi.zero_apply]

/-- A primitive family of natural numbers with sum greater than one has two distinct positive
entries. -/
theorem exists_two_pos_of_gcd_eq_one_of_one_lt_sum {σ : Type*} [Fintype σ]
    {w : σ → ℕ} (hgcd : Finset.univ.gcd w = 1) (hsum : 1 < ∑ k : σ, w k) :
    ∃ i j : σ, i ≠ j ∧ 0 < w i ∧ 0 < w j := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := w)
    (by simpa using (by omega : ∑ k : σ, w k ≠ 0))
  by_contra h; push Not at h
  have huniq : ∀ k, k ≠ i₀ → w k = 0 := fun k hk ↦
    Nat.eq_zero_of_le_zero (h i₀ k hk.symm (Nat.pos_of_ne_zero hi₀))
  have hsum_eq : ∑ k : σ, w k = w i₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      Finset.sum_eq_zero fun k hk ↦ huniq k (Finset.mem_erase.mp hk).1, add_zero]
  have hgcd_eq : Finset.univ.gcd w = w i₀ :=
    Nat.dvd_antisymm (Finset.gcd_dvd (Finset.mem_univ i₀))
      (Finset.dvd_gcd fun k _ ↦ if hk : k = i₀ then hk ▸ dvd_rfl else by rw [huniq k hk]; simp)
  omega

/-- The gcd of a two-entry family is the binary gcd of its entries. -/
theorem gcd_fin_two {α : Type*} [CommMonoidWithZero α] [NormalizedGCDMonoid α] (a b : α) :
    univ.gcd (![a, b] : Fin 2 → α) = GCDMonoid.gcd a b := by
  calc
    univ.gcd (![a, b] : Fin 2 → α) = GCDMonoid.gcd a (normalize b) := by
      rw [Fin.univ_succ]
      simp
    _ = GCDMonoid.gcd a b := by
      rw [← gcd_zero_right b, ← gcd_assoc, gcd_zero_right, _root_.normalize_gcd]

/-- The cofactors `L / f i` of a nonempty family of nonzero natural numbers in its least common
multiple `L` are coprime. -/
theorem gcd_lcm_div_eq_one {ι : Type*} {s : Finset ι} {f : ι → ℕ} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, f i ≠ 0) : s.gcd (fun i ↦ s.lcm f / f i) = 1 := by
  set L := s.lcm f
  set g := s.gcd (fun i ↦ L / f i)
  have hL0 : L ≠ 0 := lcm_ne_zero_iff.mpr hf
  have hfL (i : ι) (hi : i ∈ s) : L / f i * f i = L := Nat.div_mul_cancel (dvd_lcm hi)
  obtain ⟨i₀, hi₀⟩ := hs
  have hgL : g ∣ L := (gcd_dvd hi₀).trans (Nat.div_dvd_of_dvd (dvd_lcm hi₀))
  have hg0 : g ≠ 0 := fun h ↦ hL0 (Nat.eq_zero_of_zero_dvd (h ▸ hgL))
  -- Each `f i` divides `L / g`, so `L ∣ L / g`, which forces `g = 1`.
  have hLg : L ∣ L / g := lcm_dvd fun i hi ↦ by
    obtain ⟨t, ht⟩ := gcd_dvd (f := fun i ↦ L / f i) hi
    refine ⟨t, ?_⟩
    rw [← hfL i hi, ht, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg0), mul_comm]
  have h1 : L / g = L := le_antisymm (Nat.div_le_self _ _) (Nat.le_of_dvd
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hgL) (Nat.pos_of_ne_zero hg0)) hLg)
  exact (Nat.div_eq_self.mp h1).resolve_left hL0

/-- The cofactors `L / f i` of a nonempty family of natural numbers in its least common multiple
`L` have least common multiple `L / s.gcd f`. -/
theorem lcm_lcm_div_eq_lcm_div_gcd {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℕ) :
    s.lcm (fun i ↦ s.lcm f / f i) = s.lcm f / s.gcd f := by
  set L := s.lcm f
  set G := s.gcd f
  set M := s.lcm (fun i ↦ L / f i)
  by_cases hL0 : L = 0
  · obtain ⟨i, hi, -⟩ := lcm_eq_zero_iff.mp hL0
    rw [hL0, Nat.zero_div]
    exact lcm_eq_zero_iff.mpr ⟨i, hi, by simp [hL0]⟩
  have hfL (i : ι) (hi : i ∈ s) : L / f i * f i = L := Nat.div_mul_cancel (dvd_lcm hi)
  -- `M ∣ L`; with `h = L / M`, each `f i` is `M / (L / f i) * h`, so `h ∣ G`.
  obtain ⟨h, hh⟩ : M ∣ L := lcm_dvd fun i hi ↦ Nat.div_dvd_of_dvd (dvd_lcm hi)
  have hhG : h ∣ G := dvd_gcd fun i hi ↦ by
    obtain ⟨c, hc⟩ : L / f i ∣ M := dvd_lcm (f := fun i ↦ L / f i) hi
    have hd0 : L / f i ≠ 0 := fun h0 ↦ hL0 (by rw [← hfL i hi, h0, zero_mul])
    refine ⟨c, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) ?_⟩
    rw [hfL i hi]
    conv_lhs => rw [hh, hc]
    ring
  obtain ⟨i₀, hi₀⟩ := hs
  have hGL : G ∣ L := (gcd_dvd hi₀).trans (dvd_lcm hi₀)
  -- Conversely `L / f i ∣ L / G` for each `i`, so `M ∣ L / G ∣ L / h = M`.
  refine Nat.dvd_antisymm (lcm_dvd fun i hi ↦ Nat.div_dvd_div_left (dvd_lcm hi) (gcd_dvd hi)) ?_
  have hLh : L / h = M := by
    rw [hh, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero fun h0 ↦ hL0 (by rw [hh, h0, mul_zero]))]
  exact hLh ▸ Nat.div_dvd_div_left hGL hhG

section Prod

variable {α ι : Type*} [CommMonoidWithZero α] [GCDMonoid α]

/-- The greatest common divisor of `b` and a finite product divides the product of the greatest
common divisors of `b` with the factors. -/
theorem gcd_prod_dvd_prod_gcd (s : Finset ι) (b : α) (a : ι → α) :
    GCDMonoid.gcd b (∏ i ∈ s, a i) ∣ ∏ i ∈ s, GCDMonoid.gcd b (a i) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [prod_empty] using gcd_dvd_right b 1
  | cons i s hi ih =>
    rw [prod_cons, prod_cons]
    exact (gcd_mul_dvd_mul_gcd b _ _).trans (mul_dvd_mul_left _ ih)

/-- If the `a i`, for `i ∈ s`, are pairwise relatively prime and `b` divides their product, then
`b` is associated to the product of the greatest common divisors of `b` with the `a i`. -/
theorem associated_prod_gcd_of_dvd_prod {s : Finset ι} {b : α} {a : ι → α}
    (ha : (s : Set ι).Pairwise (Function.onFun IsRelPrime a)) (hb : b ∣ ∏ i ∈ s, a i) :
    Associated (∏ i ∈ s, GCDMonoid.gcd b (a i)) b :=
  associated_of_dvd_dvd
    (prod_dvd_of_isRelPrime
      (ha.imp fun _ _ h ↦ (h.of_dvd_left (gcd_dvd_right _ _)).of_dvd_right (gcd_dvd_right _ _))
      fun _ _ ↦ gcd_dvd_left _ _)
    ((GCDMonoid.dvd_gcd dvd_rfl hb).trans (gcd_prod_dvd_prod_gcd s b a))

end Prod

end Finset
