/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusChar

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Order.Interval.Finset.Fin

/-!
# The Borel modulus character of `GL_m` and normalized principal-series factorization

For a finite ordered index type `m`, a monoid `G`, a commutative group `H`, and a base character
`ν : G →* H` (such as the normalized absolute value `x ↦ |x|` on `Fˣ`), the Borel modulus
character `TauCeti.borelModulusChar ν : (m → G) →* H` is

`δ_ℬ(t) = ∏_{i < j} ν (t i) * (ν (t j))⁻¹`.

Collecting occurrences of each coordinate `i : m` expresses `borelModulusChar ν t` as
`∏ i : m, ν (t i) ^ (#{k | i < k} - #{k | k < i})`, which for `m = Fin N` specializes to
`∏ i : Fin N, ν (t i) ^ ((N : ℤ) - 1 - 2 * i)`. When `ν` has a square-root character
`ν_half : G →* H` (meaning `ν x = ν_half x ^ 2` for all `x`, e.g. `ν_half x = |x|^(1/2)`),
`borelModulusChar ν_half` is `δ_ℬ^(1/2)` and `TauCeti.shiftedTorusChar ν θ` factors as

`ξ_θ(t) = δ_ℬ^(1/2)(t) * ∏ i : m, θ i (t i) * ν_half (t i) ^ (|m| - 1)`,

identifying the unnormalized principal series `I_ℬ(ξ_θ)` with the normalized principal series of
the character `t ↦ ∏ i, θ i (t i) * |t i|^((N - 1)/2)`.

## Main definitions

* `TauCeti.borelModulusChar`: the Borel modulus character `(m → G) →* H` sending `t` to
  `∏_{i < j} ν (t i) * (ν (t j))⁻¹`.

## Main results

* `TauCeti.borelModulusChar_apply`, `TauCeti.borelModulusChar_inv_apply`: defining product
  formulas for `δ_ℬ(t)` and `δ_ℬ(t)⁻¹`.
* `TauCeti.borelModulusChar_eq_prod_zpow`, `TauCeti.borelModulusChar_eq_prod_zpow_fin`:
  coordinatewise exponent formula `∏ i, ν (t i) ^ (#{k | i < k} - #{k | k < i})` and its `Fin N`
  specialization `∏ i, ν (t i) ^ ((N : ℤ) - 1 - 2 * i)`.
* `TauCeti.borelModulusChar_mulSingle`, `TauCeti.borelModulusChar_mulSingle_fin`: evaluation on a
  single-coordinate torus element `Pi.mulSingle i x`.
* `TauCeti.borelModulusChar_sq`: `(borelModulusChar ν_half t) ^ 2 = borelModulusChar ν t` when
  `∀ x, ν x = ν_half x ^ 2`.
* `TauCeti.shiftedTorusChar_eq_borelModulusChar_mul`: the normalized principal-series
  factorization
  `shiftedTorusChar ν θ t = borelModulusChar ν_half t * ∏ i, θ i (t i) * ν_half (t i) ^ (|m| - 1)`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* A. Borel and W. Casselman (eds.), *Automorphic Forms, Representations and L-Functions*,
  Proc. Sympos. Pure Math. **33** (1979), Part 1.
-/

public section

open Finset

namespace TauCeti

section BorelModulus

variable {m G H : Type*} [Fintype m] [LT m] [DecidableRel ((· < ·) : m → m → Prop)]
  [Monoid G] [CommGroup H]

/-- The Borel modulus character `δ_ℬ(t) = ∏_{i < j} ν (t i) * (ν (t j))⁻¹` on the diagonal torus
`m → G` relative to a base character `ν : G →* H`. -/
def borelModulusChar (ν : G →* H) : (m → G) →* H where
  toFun t :=
    ∏ p ∈ (Finset.univ : Finset (m × m)).filter (fun p ↦ p.fst < p.snd),
      ν (t p.fst) * (ν (t p.snd))⁻¹
  map_one' := by simp
  map_mul' t₁ t₂ := by
    simp only [Pi.mul_apply, map_mul, mul_inv]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    exact mul_mul_mul_comm _ _ _ _

/-- Defining formula for `TauCeti.borelModulusChar`. -/
theorem borelModulusChar_apply (ν : G →* H) (t : m → G) :
    borelModulusChar ν t =
      ∏ p ∈ (Finset.univ : Finset (m × m)).filter (fun p ↦ p.fst < p.snd),
        ν (t p.fst) * (ν (t p.snd))⁻¹ := by
  rfl

/-- The inverse of the Borel modulus character is `∏_{i < j} ν (t j) * (ν (t i))⁻¹`. -/
theorem borelModulusChar_inv_apply (ν : G →* H) (t : m → G) :
    (borelModulusChar ν t)⁻¹ =
      ∏ p ∈ (Finset.univ : Finset (m × m)).filter (fun p ↦ p.fst < p.snd),
        ν (t p.snd) * (ν (t p.fst))⁻¹ := by
  rw [borelModulusChar_apply, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [mul_inv, inv_inv, mul_comm]

/-- Coordinatewise factorization of `TauCeti.borelModulusChar`:
`δ_ℬ(t) = ∏ i, ν (t i) ^ (#{k | i < k} - #{k | k < i})`. -/
theorem borelModulusChar_eq_prod_zpow (ν : G →* H) (t : m → G) :
    borelModulusChar ν t =
      ∏ i : m, ν (t i) ^
        ((#(Finset.univ.filter fun k : m ↦ i < k) : ℤ) -
          #(Finset.univ.filter fun k : m ↦ k < i)) := by
  rw [borelModulusChar_apply, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have h1 : ∏ p ∈ (Finset.univ : Finset (m × m)).filter (fun p ↦ p.fst < p.snd), ν (t p.fst) =
      ∏ i : m, ν (t i) ^ #(Finset.univ.filter fun k : m ↦ i < k) := by
    rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Finset.prod_ite, Finset.prod_const]
  have h2 : ∏ p ∈ (Finset.univ : Finset (m × m)).filter (fun p ↦ p.fst < p.snd), ν (t p.snd) =
      ∏ j : m, ν (t j) ^ #(Finset.univ.filter fun k : m ↦ k < j) := by
    rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product_right]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Finset.prod_ite, Finset.prod_const]
  rw [h1, h2, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [zpow_sub, zpow_natCast, zpow_natCast]

/-- Evaluation of `TauCeti.borelModulusChar` on a single-coordinate torus element. -/
@[simp]
theorem borelModulusChar_mulSingle [DecidableEq m] (ν : G →* H) (i : m) (x : G) :
    borelModulusChar ν (Pi.mulSingle i x) =
      ν x ^ ((#(Finset.univ.filter fun k : m ↦ i < k) : ℤ) -
        #(Finset.univ.filter fun k : m ↦ k < i)) := by
  rw [borelModulusChar_eq_prod_zpow, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.mulSingle_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- When `ν = ν_half ^ 2`, `borelModulusChar ν_half` is a square root of `borelModulusChar ν`. -/
theorem borelModulusChar_sq {ν ν_half : G →* H} (hν : ∀ x, ν x = ν_half x ^ 2) (t : m → G) :
    (borelModulusChar ν_half t) ^ 2 = borelModulusChar ν t := by
  rw [borelModulusChar_apply, borelModulusChar_apply, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [mul_pow, inv_pow, hν, hν]

end BorelModulus

section FinSpecialization

variable {G H : Type*} [Monoid G] [CommGroup H]

/-- Coordinatewise formula for `TauCeti.borelModulusChar` on `Fin N`:
`δ_ℬ(t) = ∏ i : Fin N, ν (t i) ^ ((N : ℤ) - 1 - 2 * i)`. -/
theorem borelModulusChar_eq_prod_zpow_fin {N : ℕ} (ν : G →* H) (t : Fin N → G) :
    borelModulusChar ν t = ∏ i : Fin N, ν (t i) ^ ((N : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [borelModulusChar_eq_prod_zpow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hgt : #(Finset.univ.filter fun k : Fin N ↦ i < k) = N - 1 - i.val := by
    have hIoi : (Finset.univ.filter fun k : Fin N ↦ i < k) = Finset.Ioi i := by ext; simp
    rw [hIoi, Fin.card_Ioi]
  have hlt : #(Finset.univ.filter fun k : Fin N ↦ k < i) = i.val := by
    have hIio : (Finset.univ.filter fun k : Fin N ↦ k < i) = Finset.Iio i := by ext; simp
    rw [hIio, Fin.card_Iio]
  rw [hgt, hlt]
  congr 1
  omega

/-- Single-coordinate evaluation of `TauCeti.borelModulusChar` on `Fin N`:
`δ_ℬ(Pi.mulSingle i x) = ν x ^ ((N : ℤ) - 1 - 2 * i)`. -/
theorem borelModulusChar_mulSingle_fin {N : ℕ} (ν : G →* H) (i : Fin N) (x : G) :
    borelModulusChar ν (Pi.mulSingle i x) = ν x ^ ((N : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [borelModulusChar_eq_prod_zpow_fin, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.mulSingle_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end FinSpecialization

section ShiftedFactorization

variable {m G H : Type*} [Fintype m] [LinearOrder m] [Monoid G] [CommGroup H]

/-- **Normalized principal-series factorization.** When `ν = ν_half ^ 2`, the unnormalized
principal-series torus character `TauCeti.shiftedTorusChar ν θ` factors as `δ_ℬ^(1/2)` times
`t ↦ ∏ i, θ i (t i) * ν_half (t i) ^ (|m| - 1)`. -/
theorem shiftedTorusChar_eq_borelModulusChar_mul {ν ν_half : G →* H}
    (hν : ∀ x, ν x = ν_half x ^ 2) (θ : m → G →* H) (t : m → G) :
    shiftedTorusChar ν θ t =
      borelModulusChar ν_half t *
        ∏ i : m, θ i (t i) * ν_half (t i) ^ (Fintype.card m - 1) := by
  rw [shiftedTorusChar_apply, borelModulusChar_eq_prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpart : #(Finset.univ.filter fun k : m ↦ i < k) +
      #(Finset.univ.filter fun k : m ↦ k < i) + 1 = Fintype.card m := by
    have hdisj : Disjoint (Finset.univ.filter fun k : m ↦ i < k)
        (Finset.univ.filter fun k : m ↦ k < i) :=
      Finset.disjoint_filter.2 fun k _ h1 h2 ↦ lt_asymm h1 h2
    have hcard : #(Finset.univ.filter fun k : m ↦ i < k) +
        #(Finset.univ.filter fun k : m ↦ k < i) =
        #((Finset.univ.filter fun k : m ↦ i < k) ∪
          (Finset.univ.filter fun k : m ↦ k < i)) :=
      (Finset.card_union_of_disjoint hdisj).symm
    have herase : (Finset.univ.filter fun k : m ↦ i < k) ∪
        (Finset.univ.filter fun k : m ↦ k < i) = Finset.univ.erase i := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true, ne_comm]
      exact lt_or_lt_iff_ne (a := i) (b := k)
    rw [hcard, herase, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card m := Fintype.card_pos_iff.2 ⟨i⟩
    omega
  rw [hν (t i), ← pow_mul, ← zpow_natCast (ν_half (t i)), ← zpow_natCast (ν_half (t i))]
  calc
    θ i (t i) * ν_half (t i) ^ ((2 * #(Finset.univ.filter fun k : m ↦ i < k) : ℕ) : ℤ)
      = ν_half (t i) ^ (((#(Finset.univ.filter fun k : m ↦ i < k) : ℤ) -
          #(Finset.univ.filter fun k : m ↦ k < i)) + ((Fintype.card m - 1 : ℕ) : ℤ)) *
          θ i (t i) := by
        rw [mul_comm]; congr 2; omega
    _ = ν_half (t i) ^ ((#(Finset.univ.filter fun k : m ↦ i < k) : ℤ) -
          #(Finset.univ.filter fun k : m ↦ k < i)) *
          (θ i (t i) * ν_half (t i) ^ ((Fintype.card m - 1 : ℕ) : ℤ)) := by
        rw [zpow_add, mul_right_comm, mul_assoc]

end ShiftedFactorization

end TauCeti
