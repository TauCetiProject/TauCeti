/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.IntUnitsPower
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# The sign group as a line over `ZMod 2`

Mathlib makes the two-element group `ℤˣ = {±1}`, written additively, a module over `ZMod 2`
(`Mathlib.Data.ZMod.IntUnitsPower`). This file records that it *is* the line `ZMod 2`: the map
sending `-1` to `1` is a `ZMod 2`-linear equivalence, so in particular the dimension is `1`. This
is what lets a family of `±1`-valued characters indexed by a finite set `ι` be read as a linear
map into a `ZMod 2`-space of dimension `#ι`, and lets such a family be compared with a family of
`ZMod 2`-valued sign patterns.

## Main results

* `TauCeti.neg_one_uzpow_eq_one_iff`, `TauCeti.eq_neg_one_uzpow_iff`: the sign `(-1) ^ x : ℤˣ`
  of `x : ZMod 2`, Mathlib's power `Int.instUnitsPow`, is `1` exactly when `x = 0`, and this
  determines it.
* `Finset.prod_uzpow_eq_uzpow_sum`, `TauCeti.neg_one_uzpow_add_one`: a power `u ^ ·` turns finite
  sums of exponents into products, and adding `1` to the exponent flips the sign `(-1) ^ ·`.
* `TauCeti.coe_neg_one_uzpow`, `TauCeti.neg_one_uzpow_injective`,
  `TauCeti.eq_of_neg_one_pow_val_mul_eq`: integer-power expansion and injectivity / right-factor
  cancellation for the sign character `(-1) ^ x.val`, the latter in any monoid with a
  distributive negation, against any `c` with `c ≠ -c`.
* `TauCeti.signCubeEquiv`: the coordinatewise equivalence from signs `ι → ℤˣ` to bits
  `ι → ZMod 2`.
* `TauCeti.additiveIntUnitsLinearEquiv`: the linear equivalence `Additive ℤˣ ≃ₗ[ZMod 2] ZMod 2`.
* `TauCeti.finrank_zmod_two_additive_intUnits`: `Module.finrank (ZMod 2) (Additive ℤˣ) = 1`.
* `TauCeti.uzpow_intCast_eq_negOnePow`: the sign `(-1) ^ (n mod 2)` of a parity is the sign
  `Int.negOnePow n` of any integer lift.
* `TauCeti.uzpow_mul_eq_of_forall_uzpow_eq`: any map between Koszul-signed degree semirings
  that preserves `u ^ ·` for a unit `u : ℤˣ` automatically preserves pairwise powers
  `u ^ (p * q)`.
* `TauCeti.negOnePow_mul_uzpow`: `Int.negOnePow p * (-1) ^ τ = (-1) ^ (p + τ)`.
* `TauCeti.uzpow_mul_intCast_add_one`: the sign `(-1) ^ (τ * i)` changes by `(-1) ^ τ` from `i` to
  `i + 1`.
-/

public section

namespace TauCeti

/-- **The sign group is the line `ZMod 2`.** The additive form of `ℤˣ = {±1}` is isomorphic to
`ZMod 2`, by the map sending `1` to `0` and `-1` to `1`. This is the unique isomorphism between
the two groups, so no choice is involved. -/
def additiveIntUnitsAddEquiv : Additive ℤˣ ≃+ ZMod 2 where
  toFun u := if Additive.toMul u = 1 then 0 else 1
  invFun z := Additive.ofMul (if z = 0 then 1 else -1)
  left_inv u := by
    obtain ⟨v, rfl⟩ := Additive.ofMul.surjective u
    revert v; decide
  right_inv z := by revert z; decide
  map_add' u w := by revert u w; decide

@[simp] theorem additiveIntUnitsAddEquiv_apply (u : Additive ℤˣ) :
    additiveIntUnitsAddEquiv u = if Additive.toMul u = 1 then 0 else 1 :=
  (rfl)

/-- The pointwise equivalence from coordinate signs to bits, sending `1` to `0`. -/
def signCubeEquiv (ι : Type*) : (ι → ℤˣ) ≃ (ι → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ Additive.ofMul.trans additiveIntUnitsAddEquiv.toEquiv

/-- The sign-to-bit equivalence acts coordinatewise by the additive sign-group equivalence. -/
@[simp] theorem signCubeEquiv_apply {ι : Type*} (ε : ι → ℤˣ) (i : ι) :
    signCubeEquiv ι ε i = additiveIntUnitsAddEquiv (Additive.ofMul (ε i)) := (rfl)

/-- The sign `(-1)^n`, read additively in `ZMod 2`, is the parity of `n`. -/
theorem additiveIntUnitsAddEquiv_ofMul_neg_one_pow (n : ℕ) :
    additiveIntUnitsAddEquiv (Additive.ofMul ((-1 : ℤˣ) ^ n)) = n := by
  rw [ofMul_pow, map_nsmul]
  simp

/-- The sign `(-1) ^ x` of `x : ZMod 2` is `1` exactly when `x = 0`. -/
@[simp]
theorem neg_one_uzpow_eq_one_iff (x : ZMod 2) : (-1 : ℤˣ) ^ x = 1 ↔ x = 0 := by
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl <;> simp

/-- The sign `(-1) ^ i` of the parity `i` of an integer `n` is the sign `Int.negOnePow n`. -/
@[simp]
theorem uzpow_intCast_eq_negOnePow (n : ℤ) : (-1 : ℤˣ) ^ (n : ZMod 2) = n.negOnePow := by
  rw [uzpow_intCast, Int.negOnePow_def]

/-- Any function between Koszul-signed degree semirings that preserves `u ^ ·` for a unit
`u : ℤˣ` automatically preserves pairwise powers `u ^ (p * q)`. -/
theorem uzpow_mul_eq_of_forall_uzpow_eq {ι κ : Type*} [CommSemiring ι] [Module ι (Additive ℤˣ)]
    [CommSemiring κ] [Module κ (Additive ℤˣ)] {u : ℤˣ} {f : ι → κ}
    (hf : ∀ p : ι, u ^ f p = u ^ p) (p q : ι) :
    u ^ (f p * f q) = u ^ (p * q) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [uzpow_mul, uzpow_mul, hf p]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ p) with h | h
    · rw [h, one_uzpow, one_uzpow]
    · rw [h, hf q]

/-- The sign `Int.negOnePow p * (-1) ^ τ` is the sign `(-1) ^ (p + τ)` of the sum of the parity
of `p` and `τ`. -/
theorem negOnePow_mul_uzpow (p : ℤ) (τ : ZMod 2) :
    p.negOnePow * (-1 : ℤˣ) ^ τ = (-1 : ℤˣ) ^ ((p : ZMod 2) + τ) := by
  rw [uzpow_add, uzpow_intCast_eq_negOnePow]

/-- The sign `(-1)^(τ * i)` changes by `(-1)^τ` from degree `i` to degree `i + 1`. -/
theorem uzpow_mul_intCast_add_one (τ : ZMod 2) (i : ℤ) :
    (-1 : ℤˣ) ^ (τ * ((i + 1 : ℤ) : ZMod 2)) * (-1 : ℤˣ) ^ τ = (-1 : ℤˣ) ^ (τ * i) := by
  rw [← uzpow_add]
  congr 1
  have h2 : (2 : ZMod 2) = 0 := rfl
  push_cast
  linear_combination τ * h2

/-- Adding `1` to the exponent flips the sign `(-1) ^ x`. -/
theorem neg_one_uzpow_add_one {R : Type*} [CommSemiring R] [Module R (Additive ℤˣ)] (x : R) :
    (-1 : ℤˣ) ^ (x + 1) = -(-1 : ℤˣ) ^ x := by
  rw [uzpow_add, uzpow_one, mul_neg_one]

/-- A power `u ^ ·` of a sign `u : ℤˣ` turns a finite sum of exponents into the product of the
powers. This is `Finset.prod_pow_eq_pow_sum` for the power `Int.instUnitsPow`. -/
theorem _root_.Finset.prod_uzpow_eq_uzpow_sum {ι R : Type*} [CommSemiring R]
    [Module R (Additive ℤˣ)] (s : Finset ι) (f : ι → R) (u : ℤˣ) :
    ∏ i ∈ s, u ^ f i = u ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.prod_cons, uzpow_add, ih]

/-- **Signs are determined by their vanishing.** A sign `u ∈ {±1}` is `(-1) ^ x` for `x : ZMod 2`
exactly when `u = 1` holds precisely when `x = 0`. -/
theorem eq_neg_one_uzpow_iff (u : ℤˣ) (x : ZMod 2) : u = (-1 : ℤˣ) ^ x ↔ (u = 1 ↔ x = 0) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl <;> simp

/-- Coerced to `ℤ`, the sign `(-1) ^ x : ℤˣ` of `x : ZMod 2` is `(-1 : ℤ) ^ x.val`. -/
theorem coe_neg_one_uzpow (x : ZMod 2) : (((-1 : ℤˣ) ^ x : ℤˣ) : ℤ) = (-1 : ℤ) ^ x.val := by
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl
  · simp
  · simp [ZMod.val_one]

/-- The sign `(-1) ^ x : ℤˣ` determines `x : ZMod 2`. -/
theorem neg_one_uzpow_injective : Function.Injective fun x : ZMod 2 ↦ (-1 : ℤˣ) ^ x := by
  intro x y h
  have hxy := (eq_neg_one_uzpow_iff _ y).1 h
  rw [neg_one_uzpow_eq_one_iff] at hxy
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) y with rfl | rfl <;> simp_all

/-- For `x : ZMod 2`, the signed multiple `(-1 : R) ^ x.val * c` determines `x` as soon as
`c ≠ -c`, in any monoid with a distributive negation. The hypothesis cannot be dropped: if
`c = -c`, both classes give the same multiple. -/
theorem eq_of_neg_one_pow_val_mul_eq {R : Type*} [Monoid R] [HasDistribNeg R]
    {x y : ZMod 2} {c : R} (hc : c ≠ -c)
    (h : (-1 : R) ^ x.val * c = (-1 : R) ^ y.val * c) : x = y := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) y with rfl | rfl
  · rfl
  · exact absurd (by simpa [ZMod.val_one] using h) hc
  · exact absurd (by simpa [ZMod.val_one] using h.symm) hc
  · rfl

/-- **The sign group is the line `ZMod 2`, linearly.** `TauCeti.additiveIntUnitsAddEquiv` is
automatically `ZMod 2`-linear, every additive map between `ZMod 2`-modules being so. -/
def additiveIntUnitsLinearEquiv : Additive ℤˣ ≃ₗ[ZMod 2] ZMod 2 :=
  additiveIntUnitsAddEquiv.toLinearEquiv fun c u =>
    _root_.ZMod.map_smul (additiveIntUnitsAddEquiv : Additive ℤˣ →+ ZMod 2) c u

@[simp] theorem additiveIntUnitsLinearEquiv_apply (u : Additive ℤˣ) :
    additiveIntUnitsLinearEquiv u = if Additive.toMul u = 1 then 0 else 1 :=
  (rfl)

/-- The sign group `Additive ℤˣ` is one-dimensional over `ZMod 2`. -/
@[simp] theorem finrank_zmod_two_additive_intUnits :
    Module.finrank (ZMod 2) (Additive ℤˣ) = 1 := by
  rw [additiveIntUnitsLinearEquiv.finrank_eq, Module.finrank_self]

/-- The sum of the coordinates of a finite family of signs, as a `ZMod 2`-linear functional. -/
noncomputable def additiveIntUnitsCoordinateSum (ι : Type*) [Fintype ι] :
    (ι → Additive ℤˣ) →ₗ[ZMod 2] Additive ℤˣ := by
  classical
  exact ∑ i : ι, LinearMap.proj i

/-- The coordinate-sum functional is the sum of the coordinates. -/
theorem additiveIntUnitsCoordinateSum_apply (ι : Type*) [Fintype ι]
    (v : ι → Additive ℤˣ) :
    additiveIntUnitsCoordinateSum ι v = ∑ i : ι, v i := by
  classical
  simp [additiveIntUnitsCoordinateSum]

/-- The space of sign vectors of coordinate sum zero has dimension `#ι - 1`, with natural-number
subtraction. For nonempty `ι` this is a hyperplane, of dimension one less than the number of
coordinates; for empty `ι` the whole space is trivial and the dimension is `0`. -/
theorem finrank_ker_additiveIntUnitsCoordinateSum (ι : Type*) [Fintype ι] :
    Module.finrank (ZMod 2) (LinearMap.ker (additiveIntUnitsCoordinateSum ι)) =
      Fintype.card ι - 1 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- no coordinates: the ambient space is trivial
    rw [Module.finrank_zero_of_subsingleton]
    simp
  let i₀ : ι := Classical.choice hι
  have hpi : Module.finrank (ZMod 2) (ι → Additive ℤˣ) = Fintype.card ι := by
    rw [Module.finrank_pi_fintype, finrank_zmod_two_additive_intUnits]
    simp
  have hsurj : Function.Surjective (additiveIntUnitsCoordinateSum ι) := fun w =>
    ⟨Pi.single i₀ w, by rw [additiveIntUnitsCoordinateSum_apply]; simp⟩
  have hrange :
      Module.finrank (ZMod 2) (LinearMap.range (additiveIntUnitsCoordinateSum ι)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_zmod_two_additive_intUnits]
  have hrn := LinearMap.finrank_range_add_finrank_ker (additiveIntUnitsCoordinateSum ι)
  rw [hpi, hrange] at hrn
  omega

end TauCeti
