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
-- Proof-only: Bézout's identity for `Finset.gcd` over the Euclidean domain `ℤ` and `Nat` gcd/lcm.
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Bézout's identity and division laws for a finite family of natural numbers

Natural numbers `f i`, `i ∈ s`, have greatest common divisor `1` in `ℕ` if and only if some
integer combination of them is `1`. Mathlib's `Finset.gcd_eq_sum_mul` gives the forward direction
for the gcd computed in `ℤ`; this file transfers it to the gcd in `ℕ`, where the hypothesis is
usually established, for instance by `Finset.gcd_div_eq_one`.

An element of a monoid has power one for the greatest common divisor of `f i`, `i ∈ s`, exactly
when it has power one for every `f i` (`Finset.pow_gcd_eq_one`), the finite form of Mathlib's
`pow_gcd_eq_one` for two exponents.

When every `f i` for `i ∈ s` divides `k`, the lcm of `k / f i` over a nonempty `s` is
`k / s.gcd f` (`Finset.lcm_div_eq_div_gcd`), and the gcd of `k / f i` is `k / s.lcm f`
(`Finset.gcd_div_eq_div_lcm`); taking `k = s.lcm f` gives `Finset.lcm_lcm_div` and
`Finset.gcd_lcm_div`.

## Main results

* `Finset.gcd_eq_one_iff_exists_sum_natCast_mul_eq_one`: `s.gcd f = 1` in `ℕ` if and only if
  `∑ i ∈ s, f i * c i = 1` for some `c : ι → ℤ`.
* `Finset.natCast_gcd`: the gcd in `ℕ` of natural numbers, cast to `ℤ`, is their gcd in `ℤ`.
* `Finset.pow_gcd_eq_one`: `a ^ s.gcd f = 1` if and only if `a ^ f i = 1` for every `i ∈ s`.
* `Finset.lcm_div_eq_div_gcd` and `Finset.lcm_lcm_div`: `s.lcm (fun i ↦ k / f i) = k / s.gcd f`
  and `s.lcm (fun i ↦ s.lcm f / f i) = s.lcm f / s.gcd f` for nonempty `s`.
* `Finset.gcd_div_eq_div_lcm` and `Finset.gcd_lcm_div`: `s.gcd (fun i ↦ k / f i) = k / s.lcm f`
  and `s.gcd (fun i ↦ s.lcm f / f i) = 1` for nonempty `s`.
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

/-- If every `f i` for `i ∈ s` divides `k` and `s` is nonempty, then the lcm of `k / f i` is
`k / s.gcd f`. -/
theorem lcm_div_eq_div_gcd {ι : Type*} {s : Finset ι} {f : ι → ℕ} {k : ℕ}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, f i ∣ k) :
    s.lcm (fun i ↦ k / f i) = k / s.gcd f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    have ha_dvd : f a ∣ k := hf a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp
    · have hs_dvd : ∀ i ∈ s, f i ∣ k := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      obtain ⟨i₀, hi₀⟩ := hs'
      rw [Finset.lcm_insert, Finset.gcd_insert, ih ⟨i₀, hi₀⟩ hs_dvd]
      exact Nat.div_lcm_eq_div_gcd ha_dvd ((Finset.gcd_dvd hi₀).trans (hs_dvd i₀ hi₀))

/-- For a nonempty finite family `f : ι → ℕ`,
`s.lcm (fun i ↦ s.lcm f / f i) = s.lcm f / s.gcd f`. -/
theorem lcm_lcm_div {ι : Type*} {s : Finset ι} {f : ι → ℕ} (hs : s.Nonempty) :
    s.lcm (fun i ↦ s.lcm f / f i) = s.lcm f / s.gcd f :=
  lcm_div_eq_div_gcd hs fun _ hi ↦ Finset.dvd_lcm hi

/-- If every `f i` for `i ∈ s` divides `k` and `s` is nonempty, then the gcd of `k / f i` is
`k / s.lcm f`. -/
theorem gcd_div_eq_div_lcm {ι : Type*} {s : Finset ι} {f : ι → ℕ} {k : ℕ}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, f i ∣ k) :
    s.gcd (fun i ↦ k / f i) = k / s.lcm f := by
  rcases Nat.eq_zero_or_pos k with rfl | _hk
  · simp [Finset.gcd_eq_zero_iff]
  · apply Nat.dvd_antisymm
    · set g := s.gcd fun i ↦ k / f i
      have hgk : g ∣ k := by
        obtain ⟨i₀, hi₀⟩ := hs
        exact (Finset.gcd_dvd hi₀).trans (Nat.div_dvd_of_dvd (hf i₀ hi₀))
      refine Nat.dvd_div_of_mul_dvd ?_
      rw [Nat.mul_comm]
      have hfg : ∀ i ∈ s, f i ∣ k / g := fun i hi ↦ by
        have hgi : g ∣ k / f i := Finset.gcd_dvd hi
        have hmul : g * f i ∣ k :=
          (Nat.mul_dvd_mul_right hgi (f i)).trans (Nat.div_mul_cancel (hf i hi)).dvd
        exact (Nat.dvd_div_iff_mul_dvd hgk).mpr hmul
      exact (Nat.dvd_div_iff_mul_dvd hgk).mp (Finset.lcm_dvd hfg)
    · exact Finset.dvd_gcd fun i hi ↦
        Nat.div_dvd_div_left (Finset.lcm_dvd hf) (Finset.dvd_lcm hi)

/-- For a nonempty finite family of nonzero natural numbers, the quotients `s.lcm f / f i` have
greatest common divisor `1`. -/
theorem gcd_lcm_div {ι : Type*} {s : Finset ι} {f : ι → ℕ} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    s.gcd (fun i ↦ s.lcm f / f i) = 1 := by
  have hpos : 0 < s.lcm f := Nat.pos_of_ne_zero fun h ↦ by
    rw [Finset.lcm_eq_zero_iff] at h
    obtain ⟨i, hi, hfi⟩ := h
    exact hf i hi hfi
  rw [gcd_div_eq_div_lcm hs fun _ hi ↦ Finset.dvd_lcm hi, Nat.div_self hpos]

end Finset
