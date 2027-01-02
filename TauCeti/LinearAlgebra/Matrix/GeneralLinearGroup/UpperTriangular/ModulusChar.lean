/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusChar

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import TauCeti.Algebra.BigOperators.Finset.SymmDiff
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Finset.Basic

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

* `TauCeti.borelModulusChar_apply`, `TauCeti.inv_borelModulusChar_apply`: defining product
  formulas for `δ_ℬ(t)` and `δ_ℬ(t)⁻¹`.
* `TauCeti.borelModulusChar_eq_prod_zpow`, `TauCeti.borelModulusChar_eq_prod_zpow_fin`:
  coordinatewise exponent formula `∏ i, ν (t i) ^ (#{k | i < k} - #{k | k < i})` and its `Fin N`
  specialization `∏ i, ν (t i) ^ ((N : ℤ) - 1 - 2 * i)`.
* `TauCeti.borelModulusChar_mulSingle`, `TauCeti.borelModulusChar_mulSingle_fin`: evaluation on a
  single-coordinate torus element `Pi.mulSingle i x`.
* `TauCeti.borelModulusChar_one`, `TauCeti.borelModulusChar_mul`, `TauCeti.borelModulusChar_inv`,
  `TauCeti.borelModulusChar_pow`: multiplicativity of `borelModulusChar` in the base character `ν`.
* `TauCeti.map_borelModulusChar`: compatibility with homomorphisms of the target.
* `TauCeti.borelModulusChar_mul_borelModulusChar_comp_perm`: for a permutation `w` of `m`, the
  identity `δ_ℬ(t) * δ_ℬ(t ∘ w) = (∏ ν (t i) * (ν (t j))⁻¹) ^ 2`, for the product over the pairs
  with `i < j` and `w⁻¹ i < w⁻¹ j`. For the positive roots `Φ⁺` it says that
  `∑_{Φ⁺} α + ∑_{w Φ⁺} α = 2 ∑_{Φ⁺ ∩ w Φ⁺} α`, because `-Φ⁺` and `Φ⁺` partition the roots.
* `TauCeti.shiftedTorusChar_eq_borelModulusChar_mul`: the normalized principal-series
  factorization `shiftedTorusChar (ν_half ^ 2) θ t = borelModulusChar ν_half t * ∏ i, θ i (t i) *`
  `ν_half (t i) ^ (|m| - 1)`.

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

/-- A homomorphism `f` carries the Borel modulus character of `ν` to that of `f ∘ ν`. -/
theorem map_borelModulusChar {H' : Type*} [CommGroup H'] (f : H →* H') (ν : G →* H) (t : m → G) :
    f (borelModulusChar ν t) = borelModulusChar (f.comp ν) t := by
  simp [borelModulusChar_apply]

/-- The inverse of the Borel modulus character is `∏_{i < j} ν (t j) * (ν (t i))⁻¹`. -/
theorem inv_borelModulusChar_apply (ν : G →* H) (t : m → G) :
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
  have hprod (r : m → m → Prop) [DecidableRel r] :
      ∏ p ∈ (Finset.univ : Finset (m × m)).filter (fun p ↦ r p.fst p.snd), ν (t p.fst) =
        ∏ i : m, ν (t i) ^ #(Finset.univ.filter fun k : m ↦ r i k) := by
    rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Finset.prod_ite, Finset.prod_const]
  have h1 := hprod (· < ·)
  have h2 : ∏ p ∈ (Finset.univ : Finset (m × m)).filter (fun p ↦ p.fst < p.snd), ν (t p.snd) =
      ∏ j : m, ν (t j) ^ #(Finset.univ.filter fun k : m ↦ k < j) := by
    rw [Finset.prod_equiv (Equiv.prodComm m m) (s := (Finset.univ : Finset (m × m)).filter
        fun p ↦ p.fst < p.snd) (t := (Finset.univ : Finset (m × m)).filter fun p ↦ p.snd < p.fst)
        (g := fun p ↦ ν (t p.fst)) (by simp) (by simp)]
    exact hprod (fun i k ↦ k < i)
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

/-- The Borel modulus character of the trivial character is trivial. -/
@[simp]
theorem borelModulusChar_one :
    borelModulusChar (m := m) (1 : G →* H) = (1 : (m → G) →* H) := by
  ext t
  simp [borelModulusChar_apply]

/-- `TauCeti.borelModulusChar` is multiplicative in the base character `ν`. -/
@[simp]
theorem borelModulusChar_mul (ν₁ ν₂ : G →* H) :
    borelModulusChar (m := m) (ν₁ * ν₂) =
      borelModulusChar (m := m) ν₁ * borelModulusChar (m := m) ν₂ := by
  ext t
  simp only [mul_apply, borelModulusChar_apply, mul_inv, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  exact mul_mul_mul_comm _ _ _ _

/-- `TauCeti.borelModulusChar` commutes with inversion of the base character `ν`. -/
@[simp]
theorem borelModulusChar_inv (ν : G →* H) :
    borelModulusChar (m := m) ν⁻¹ = (borelModulusChar (m := m) ν)⁻¹ := by
  ext t
  rw [inv_apply, borelModulusChar_apply, inv_borelModulusChar_apply]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp [mul_comm]

/-- `TauCeti.borelModulusChar` commutes with natural powers of the base character `ν`. -/
@[simp]
theorem borelModulusChar_pow (ν : G →* H) (n : ℕ) :
    borelModulusChar (m := m) (ν ^ n) = borelModulusChar (m := m) ν ^ n := by
  ext t
  simp only [pow_apply, borelModulusChar_apply, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [mul_pow, inv_pow]

end BorelModulus

/-- **The identity of roots for a Weyl group element.** The modulus character at `t`, times its
value at `t ∘ w`, is the square of the product of the `ν (t i) * (ν (t j))⁻¹` over the pairs with
`i < j` and `w⁻¹ i < w⁻¹ j`. -/
theorem borelModulusChar_mul_borelModulusChar_comp_perm {m G H : Type*} [Fintype m] [LinearOrder m]
    [Monoid G] [CommGroup H] (ν : G →* H) (w : Equiv.Perm m) (t : m → G) :
    borelModulusChar ν t * borelModulusChar ν (t ∘ w) =
      (∏ p : m × m with p.1 < p.2 ∧ w.symm p.1 < w.symm p.2, ν (t p.1) * (ν (t p.2))⁻¹) ^ 2 := by
  refine .trans ?_ <| prod_filter_lt_mul_prod_filter_lt_eq_sq (b := id) Function.injective_id
    w.symm.injective (fun p ↦ ν (t p.1) * (ν (t p.2))⁻¹) fun p ↦ by simp
  rw [borelModulusChar_apply, borelModulusChar_apply]
  refine congrArg₂ _ rfl (Finset.prod_equiv (w.prodCongr w) (fun p ↦ ?_) fun p _ ↦ rfl)
  simp

section FinSpecialization

variable {G H : Type*} [Monoid G] [CommGroup H]

/-- Coordinatewise formula for `TauCeti.borelModulusChar` on `Fin N`:
`δ_ℬ(t) = ∏ i : Fin N, ν (t i) ^ ((N : ℤ) - 1 - 2 * i)`. -/
theorem borelModulusChar_eq_prod_zpow_fin {N : ℕ} (ν : G →* H) (t : Fin N → G) :
    borelModulusChar ν t = ∏ i : Fin N, ν (t i) ^ ((N : ℤ) - 1 - 2 * (i : ℤ)) := by
  simp only [borelModulusChar_eq_prod_zpow, Fin.card_filter_lt_sub_card_filter_gt]

/-- Single-coordinate evaluation of `TauCeti.borelModulusChar` on `Fin N`:
`δ_ℬ(Pi.mulSingle i x) = ν x ^ ((N : ℤ) - 1 - 2 * i)`. -/
theorem borelModulusChar_mulSingle_fin {N : ℕ} (ν : G →* H) (i : Fin N) (x : G) :
    borelModulusChar ν (Pi.mulSingle i x) = ν x ^ ((N : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [borelModulusChar_mulSingle, Fin.card_filter_lt_sub_card_filter_gt]

end FinSpecialization

section ShiftedFactorization

variable {m G H : Type*} [Fintype m] [LinearOrder m] [Monoid G] [CommGroup H]

/-- **Normalized principal-series factorization.** The unnormalized principal-series torus character
`TauCeti.shiftedTorusChar (ν_half ^ 2) θ` factors as `δ_ℬ^(1/2)` times
`t ↦ ∏ i, θ i (t i) * ν_half (t i) ^ (|m| - 1)`. -/
theorem shiftedTorusChar_eq_borelModulusChar_mul (ν_half : G →* H) (θ : m → G →* H) (t : m → G) :
    shiftedTorusChar (ν_half ^ 2) θ t =
      borelModulusChar ν_half t *
        ∏ i : m, θ i (t i) * ν_half (t i) ^ (Fintype.card m - 1) := by
  rw [shiftedTorusChar_apply, borelModulusChar_eq_prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpart := (Finset.card_filter_lt_add_card_filter_gt_add_one (Finset.mem_univ i)).trans
    Finset.card_univ
  have hexp : ((2 * #(Finset.univ.filter fun k : m ↦ i < k) : ℕ) : ℤ) =
      ((#(Finset.univ.filter fun k : m ↦ i < k) : ℤ) -
        #(Finset.univ.filter fun k : m ↦ k < i)) + ((Fintype.card m - 1 : ℕ) : ℤ) := by
    omega
  rw [pow_apply, ← pow_mul, ← zpow_natCast (ν_half (t i)), ← zpow_natCast (ν_half (t i)),
    hexp, zpow_add]
  ac_rfl

end ShiftedFactorization

end TauCeti
