/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.GaussSum
public import TauCeti.NumberTheory.HyperKloosterman.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Kloosterman sums over a finite commutative ring

For a finite commutative ring `R`, a multiplicative character `χ : MulChar R R'`, an additive
character `ψ : AddChar R R'` and `a, b ∈ R`, the Kloosterman sum is

  `K(χ, ψ; a, b) = ∑_{x ∈ Rˣ} χ(x) ψ(a x + b x⁻¹)`.

The sum runs over the units of `R`. On a finite field with `q` elements, for complex-valued
characters with `ψ ≠ 1` and for `(a, b) ≠ (0, 0)`, it is the Kloosterman sum of Weil's bound
`|K(χ; a, b)| ≤ 2 √q`. On `ZMod c` with `ZMod.stdAddChar` it is the sum `S_χ(a, b; c)`.

This file proves the elementary identities. With `b = 0` the sum is the Gauss sum of `χ` and
`x ↦ ψ(a x)`, since `χ` vanishes off the units. The substitution `x ↦ x⁻¹` exchanges `a` and `b`
and inverts `χ`, and the substitution `x ↦ u⁻¹ x` for a unit `u` gives
`K(χ; u a, u⁻¹ b) = χ⁻¹(u) K(χ; a, b)`. Over `ℂ`, conjugation inverts both characters, so the sum
with `χ = 1` is real, and the sum with a quadratic `χ` is real or purely imaginary according as
`χ(-1) = 1` or `χ(-1) = -1`. For units `a, b` the sum with `χ = 1` is the rank-two
hyper-Kloosterman sum `TauCeti.hyperKloosterman R 2 ψ (a b)`, through the bijection
`x ↦ (a x, b x⁻¹)` from `Rˣ` onto the pairs of units with product `a b`.

Summed against a multiplicative character `θ` in the second frequency, the Kloosterman sum is a
product of two Gauss sums, `∑_{b ∈ Rˣ} θ(b) K(χ, ψ; a, b) = g(θ, ψ) g(χ θ, ψ_a)` with
`ψ_a = ψ.mulShift a`. For a unit `x`, the sum over `b` is `K(θ, ψ; x⁻¹, 0) = θ(x) g(θ, ψ)`, the
evaluation of `TauCeti.kloostermanSum_unit_zero`: it is the shifted Gauss sum `g(θ, ψ_{x⁻¹})`,
and Mathlib's `gaussSum_mulShift_eq` removes the shift. Fourier inversion of this transform on
`Rˣ` expresses the Kloosterman sum through Gauss sums
(`TauCeti.NumberTheory.KloostermanSum.GaussExpansion`).

## Main definitions

* `TauCeti.kloostermanSum χ ψ a b`: the Kloosterman sum `∑_{x ∈ Rˣ} χ(x) ψ(a x + b x⁻¹)`.

## Main results

* `TauCeti.kloostermanSum_zero_right`: `K(χ, ψ; a, 0)` is the Gauss sum of `χ` and `ψ.mulShift a`.
* `TauCeti.kloostermanSum_unit_zero`, `TauCeti.kloostermanSum_zero_unit`: for a unit `u`,
  `K(χ; u, 0) = χ⁻¹(u) g(χ, ψ)` and `K(χ; 0, u) = χ(u) g(χ⁻¹, ψ)`.
* `TauCeti.sum_mulChar_mul_kloostermanSum`: the multiplicative transform in the second frequency,
  `∑_{b ∈ Rˣ} θ(b) K(χ, ψ; a, b) = g(θ, ψ) g(χ θ, ψ_a)`.
* `TauCeti.kloostermanSum_one_zero_right`: over a finite field, with values in a domain,
  `K(1; a, 0) = -1` for `a ≠ 0` and `ψ ≠ 1`.
* `TauCeti.kloostermanSum_inv_comm`: `K(χ⁻¹; b, a) = K(χ; a, b)`.
* `TauCeti.kloostermanSum_mul_mul_inv`: `K(χ; u a, u⁻¹ b) = χ⁻¹(u) K(χ; a, b)` for a unit `u`.
* `TauCeti.kloostermanSum_unit_left`: `K(χ; u, b) = χ⁻¹(u) K(χ; 1, u b)` for a unit `u`.
* `TauCeti.kloostermanSum_neg_neg`, `TauCeti.kloostermanSum_inv_addChar`:
  `K(χ; -a, -b) = χ(-1) K(χ; a, b)`, and `ψ⁻¹` in place of `ψ` replaces `(a, b)` by `(-a, -b)`.
* `TauCeti.star_kloostermanSum_eq`, `TauCeti.kloostermanSum_inv_eq_conj`: over `ℂ`,
  `conj K(χ, ψ; a, b) = K(χ⁻¹, ψ⁻¹; a, b)` and `K(χ⁻¹, ψ; a, b) = χ(-1) conj K(χ, ψ; a, b)`, as
  Mathlib's `star_gaussSum_eq` and `gaussSum_inv_eq_conj` for Gauss sums.
* `TauCeti.star_kloostermanSum_one`, `TauCeti.star_kloostermanSum_of_isQuadratic`: `K(1; a, b)`
  is real, and `conj K(χ; a, b) = χ(-1) K(χ; a, b)` for a quadratic `χ`.
* `TauCeti.kloostermanSum_one_eq_hyperKloosterman`: for units `a, b`, `K(1, ψ; a, b)` is the
  rank-two hyper-Kloosterman sum at `a b`.
* `TauCeti.kloostermanSum_eq_mul_of_ringEquiv`, `TauCeti.kloostermanSum_eq_prod_of_ringEquiv`:
  over a product of finite commutative rings, for characters that split along the factors, the
  Kloosterman sum is the product of the Kloosterman sums of the factors. Units of a product are
  tuples of units, and inverses are taken componentwise.
* `TauCeti.kloostermanSum_zero_zero`, `TauCeti.kloostermanSum_addChar_one`: the degenerate
  parameters. `K(χ, ψ; 0, 0)` and `K(χ, 1; a, b)` are `∑_{x ∈ Rˣ} χ(x)`, with values in any
  commutative semiring.
* `TauCeti.kloostermanSum_one_zero_zero`, `TauCeti.kloostermanSum_zero_zero_eq_zero`,
  `TauCeti.kloostermanSum_one_addChar_one`, `TauCeti.kloostermanSum_addChar_one_eq_zero`: these
  sums are `#Rˣ` for `χ = 1`, and `0` otherwise when the values lie in a domain.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  §11.7.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Chapter 5, §5.5.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R] [Finite R]

section Semiring

variable {R' : Type*} [CommSemiring R']

/-- The Kloosterman sum `K(χ, ψ; a, b) = ∑_{x ∈ Rˣ} χ(x) ψ(a x + b x⁻¹)` over the units of a finite
commutative ring `R`. -/
noncomputable def kloostermanSum (χ : MulChar R R') (ψ : AddChar R R') (a b : R) : R' := by
  classical
  letI := Fintype.ofFinite R
  exact ∑ x : Rˣ, χ x * ψ (a * x + b * ↑x⁻¹)

/-- The defining sum of `kloostermanSum`, for any `Fintype` instance on `Rˣ`. -/
theorem kloostermanSum_def [Fintype Rˣ] (χ : MulChar R R') (ψ : AddChar R R') (a b : R) :
    kloostermanSum χ ψ a b = ∑ x : Rˣ, χ x * ψ (a * x + b * ↑x⁻¹) := by
  unfold kloostermanSum
  congr!

/-- Shifting the additive character by `u` multiplies both frequencies by `u`. -/
theorem kloostermanSum_mulShift (χ : MulChar R R') (ψ : AddChar R R') (u a b : R) :
    kloostermanSum χ (ψ.mulShift u) a b = kloostermanSum χ ψ (u * a) (u * b) := by
  classical
  let := Fintype.ofFinite R
  simp only [kloostermanSum_def, AddChar.mulShift_apply, mul_add, mul_assoc]

/-- **Symmetry.** The substitution `x ↦ x⁻¹` gives `K(χ⁻¹; b, a) = K(χ; a, b)`. -/
theorem kloostermanSum_inv_comm (χ : MulChar R R') (ψ : AddChar R R') (a b : R) :
    kloostermanSum χ⁻¹ ψ b a = kloostermanSum χ ψ a b := by
  classical
  have := Fintype.ofFinite R
  rw [kloostermanSum_def, kloostermanSum_def]
  refine Fintype.sum_equiv (Equiv.inv Rˣ) _ _ fun x ↦ ?_
  rw [Equiv.inv_apply, MulChar.inv_apply_coe, inv_inv, add_comm]

/-- **Scaling.** For a unit `u`, the substitution `x ↦ u⁻¹ x` gives
`K(χ; u a, u⁻¹ b) = χ⁻¹(u) K(χ; a, b)`. -/
theorem kloostermanSum_mul_mul_inv (χ : MulChar R R') (ψ : AddChar R R') (u : Rˣ) (a b : R) :
    kloostermanSum χ ψ (u * a) (↑u⁻¹ * b) = χ⁻¹ u * kloostermanSum χ ψ a b := by
  classical
  have := Fintype.ofFinite R
  rw [kloostermanSum_def, kloostermanSum_def, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x ↦ ?_
  have hχ : χ⁻¹ u * χ ↑(u * x) = χ x := by
    rw [MulChar.inv_apply_coe, ← map_mul, ← Units.val_mul, inv_mul_cancel_left]
  have harg : a * ↑(u * x) + b * ↑(u * x)⁻¹ = u * a * x + ↑u⁻¹ * b * ↑x⁻¹ := by
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    ring
  rw [Equiv.coe_mulLeft, ← mul_assoc, hχ, harg]

/-- For a unit `u` in the first frequency, `K(χ; u, b) = χ⁻¹(u) K(χ; 1, u b)`: the sum depends on
`u b` and on `χ(u)`. -/
theorem kloostermanSum_unit_left (χ : MulChar R R') (ψ : AddChar R R') (u : Rˣ) (b : R) :
    kloostermanSum χ ψ u b = χ⁻¹ u * kloostermanSum χ ψ 1 (u * b) := by
  rw [← kloostermanSum_mul_mul_inv, mul_one, ← mul_assoc, Units.inv_mul, one_mul]

/-- The substitution `x ↦ -x` gives `K(χ; -a, -b) = χ(-1) K(χ; a, b)`. -/
theorem kloostermanSum_neg_neg (χ : MulChar R R') (ψ : AddChar R R') (a b : R) :
    kloostermanSum χ ψ (-a) (-b) = χ (-1) * kloostermanSum χ ψ a b := by
  have h := kloostermanSum_mul_mul_inv χ ψ (-1) a b
  rw [MulChar.inv_apply_coe] at h
  simpa only [inv_neg, inv_one, Units.val_neg, Units.val_one, neg_one_mul] using h

/-- Replacing `ψ` by `ψ⁻¹` replaces `(a, b)` by `(-a, -b)`. -/
theorem kloostermanSum_inv_addChar (χ : MulChar R R') (ψ : AddChar R R') (a b : R) :
    kloostermanSum χ ψ⁻¹ a b = kloostermanSum χ ψ (-a) (-b) := by
  classical
  have := Fintype.ofFinite R
  simp only [kloostermanSum_def, AddChar.inv_apply, neg_add, neg_mul]

/-- For units `a, b`, the Kloosterman sum with the trivial multiplicative character is the
rank-two hyper-Kloosterman sum at `a b`: `x ↦ (a x, b x⁻¹)` maps `Rˣ` onto the pairs of units
with product `a b`. -/
theorem kloostermanSum_one_eq_hyperKloosterman (ψ : AddChar R R') (a b : Rˣ) :
    kloostermanSum 1 ψ a b = hyperKloosterman R 2 ψ (a * b) := by
  classical
  have := Fintype.ofFinite R
  rw [kloostermanSum_unit_left, inv_one, MulChar.one_apply_coe, one_mul, kloostermanSum_def,
    ← sum_add_mul_prod_inv_eq_hyperKloosterman]
  -- A tuple `y` of length one is the unit `y₀`.
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) Rˣ) _ _ fun y ↦ ?_).symm
  simp only [Equiv.funUnique_apply, Fin.default_eq_zero, Fin.sum_univ_one, Fin.prod_univ_one,
    MulChar.one_apply_coe, one_mul, Units.val_mul]

/-- With both frequencies zero, `K(χ, ψ; 0, 0) = ∑_{x ∈ Rˣ} χ(x)`. -/
theorem kloostermanSum_zero_zero [Fintype Rˣ] (χ : MulChar R R') (ψ : AddChar R R') :
    kloostermanSum χ ψ 0 0 = ∑ x : Rˣ, χ x := by
  simp [kloostermanSum_def]

/-- With the trivial additive character, `K(χ, 1; a, b) = ∑_{x ∈ Rˣ} χ(x)`. -/
theorem kloostermanSum_addChar_one [Fintype Rˣ] (χ : MulChar R R') (a b : R) :
    kloostermanSum χ (1 : AddChar R R') a b = ∑ x : Rˣ, χ x := by
  simp [kloostermanSum_def]

/-- `K(1; 0, 0) = #Rˣ`. -/
@[simp]
theorem kloostermanSum_one_zero_zero (ψ : AddChar R R') :
    kloostermanSum (1 : MulChar R R') ψ 0 0 = Nat.card Rˣ := by
  classical
  have := Fintype.ofFinite R
  simp [kloostermanSum_zero_zero, Nat.card_eq_fintype_card]

/-- With the trivial additive character, `K(1, 1; a, b) = #Rˣ`. -/
@[simp]
theorem kloostermanSum_one_addChar_one (a b : R) :
    kloostermanSum (1 : MulChar R R') (1 : AddChar R R') a b = Nat.card Rˣ := by
  classical
  have := Fintype.ofFinite R
  simp [kloostermanSum_addChar_one, Nat.card_eq_fintype_card]

/-- For `χ ≠ 1` with values in a domain, `K(χ; 0, 0) = 0`. -/
@[simp]
theorem kloostermanSum_zero_zero_eq_zero [IsDomain R'] {χ : MulChar R R'} (hχ : χ ≠ 1)
    (ψ : AddChar R R') : kloostermanSum χ ψ 0 0 = 0 := by
  classical
  have := Fintype.ofFinite R
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
  rw [kloostermanSum_zero_zero]
  refine eq_zero_of_mul_eq_self_left hu ?_
  simpa only [mul_sum, Equiv.coe_mulLeft, Units.val_mul, map_mul] using
    Equiv.sum_comp (Equiv.mulLeft u) fun x : Rˣ ↦ χ x

/-- For `χ ≠ 1` with values in a domain, the Kloosterman sum with the trivial additive character
vanishes. -/
@[simp]
theorem kloostermanSum_addChar_one_eq_zero [IsDomain R'] {χ : MulChar R R'} (hχ : χ ≠ 1)
    (a b : R) : kloostermanSum χ (1 : AddChar R R') a b = 0 := by
  classical
  have := Fintype.ofFinite R
  rw [kloostermanSum_addChar_one, ← kloostermanSum_zero_zero χ 1,
    kloostermanSum_zero_zero_eq_zero hχ]

/-- **Kloosterman sums over a product of rings.** If a ring isomorphism `e : R ≃+* B × C` splits the
multiplicative and additive characters, `χ x = χ₁ (e x).1 * χ₂ (e x).2` and
`ψ x = ψ₁ (e x).1 * ψ₂ (e x).2`, then `K(χ, ψ; a, b)` is the product of the Kloosterman sums of
the factors at the components of `a` and `b`. -/
theorem kloostermanSum_eq_mul_of_ringEquiv {B C : Type*} [CommRing B] [Finite B] [CommRing C]
    [Finite C] (e : R ≃+* B × C) {χ : MulChar R R'} {ψ : AddChar R R'} {χ₁ : MulChar B R'}
    {χ₂ : MulChar C R'} {ψ₁ : AddChar B R'} {ψ₂ : AddChar C R'}
    (hχ : ∀ x, χ x = χ₁ (e x).1 * χ₂ (e x).2) (hψ : ∀ x, ψ x = ψ₁ (e x).1 * ψ₂ (e x).2)
    (a b : R) :
    kloostermanSum χ ψ a b =
      kloostermanSum χ₁ ψ₁ (e a).1 (e b).1 * kloostermanSum χ₂ ψ₂ (e a).2 (e b).2 := by
  classical
  have := Fintype.ofFinite R
  have := Fintype.ofFinite B
  have := Fintype.ofFinite C
  rw [kloostermanSum_def, kloostermanSum_def, kloostermanSum_def, Fintype.sum_mul_sum,
    ← Fintype.sum_prod_type']
  -- A unit of `R` is a pair of units of `B` and `C`, and its inverse the pair of inverses.
  refine Fintype.sum_equiv ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits).toEquiv _ _
    fun x ↦ ?_
  rw [hχ, hψ]
  simp [MulEquiv.prodUnits, ← map_inv, mul_mul_mul_comm]

/-- **Kloosterman sums over a finite product of rings.** If a ring isomorphism
`e : R ≃+* Π i, B i` splits the multiplicative and additive characters,
`χ x = ∏ i, χ' i (e x i)` and `ψ x = ∏ i, ψ' i (e x i)`, then `K(χ, ψ; a, b)` is the product of
the Kloosterman sums of the factors at the components of `a` and `b`. -/
theorem kloostermanSum_eq_prod_of_ringEquiv {ι : Type*} [Fintype ι] {B : ι → Type*}
    [∀ i, CommRing (B i)] [∀ i, Finite (B i)] (e : R ≃+* Π i, B i) {χ : MulChar R R'}
    {ψ : AddChar R R'} {χ' : ∀ i, MulChar (B i) R'} {ψ' : ∀ i, AddChar (B i) R'}
    (hχ : ∀ x, χ x = ∏ i, χ' i (e x i)) (hψ : ∀ x, ψ x = ∏ i, ψ' i (e x i)) (a b : R) :
    kloostermanSum χ ψ a b = ∏ i, kloostermanSum (χ' i) (ψ' i) (e a i) (e b i) := by
  classical
  have := Fintype.ofFinite R
  have := fun i ↦ Fintype.ofFinite (B i)
  simp only [kloostermanSum_def]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits).toEquiv _ _
    fun x ↦ ?_
  rw [hχ, hψ, ← prod_mul_distrib]
  simp [MulEquiv.val_piUnits_apply, MulEquiv.val_inv_piUnits_apply, ← map_inv]

end Semiring

section Ring

variable {R' : Type*} [CommRing R']

/-- With `b = 0` the Kloosterman sum is the Gauss sum of `χ` and `x ↦ ψ(a x)`: the terms off the
units vanish because `χ` does. -/
theorem kloostermanSum_zero_right [Fintype R] (χ : MulChar R R') (ψ : AddChar R R') (a : R) :
    kloostermanSum χ ψ a 0 = gaussSum χ (ψ.mulShift a) := by
  classical
  rw [kloostermanSum_def, MulChar.gaussSum_eq_sum_units]
  simp [AddChar.mulShift_apply]

/-- For a unit `u`, `K(χ; u, 0) = χ⁻¹(u) g(χ, ψ)`. -/
theorem kloostermanSum_unit_zero [Fintype R] (χ : MulChar R R') (ψ : AddChar R R') (u : Rˣ) :
    kloostermanSum χ ψ u 0 = χ⁻¹ u * gaussSum χ ψ := by
  rw [kloostermanSum_zero_right, gaussSum_mulShift_eq]

/-- For a unit `u`, `K(χ; 0, u) = χ(u) g(χ⁻¹, ψ)`. -/
theorem kloostermanSum_zero_unit [Fintype R] (χ : MulChar R R') (ψ : AddChar R R') (u : Rˣ) :
    kloostermanSum χ ψ 0 u = χ u * gaussSum χ⁻¹ ψ := by
  calc kloostermanSum χ ψ 0 u
      = kloostermanSum χ⁻¹ ψ u 0 := (kloostermanSum_inv_comm χ ψ 0 u).symm
    _ = χ u * gaussSum χ⁻¹ ψ := by simpa only [inv_inv] using kloostermanSum_unit_zero χ⁻¹ ψ u

/-- **The multiplicative transform in the second frequency.** For characters `χ`, `θ` and `ψ`,
`∑_{b ∈ Rˣ} θ(b) K(χ, ψ; a, b) = g(θ, ψ) g(χ θ, ψ_a)`, where `ψ_a = ψ.mulShift a`. -/
theorem sum_mulChar_mul_kloostermanSum [Fintype R] [Fintype Rˣ] (χ θ : MulChar R R')
    (ψ : AddChar R R') (a : R) :
    ∑ b : Rˣ, θ b * kloostermanSum χ ψ a b = gaussSum θ ψ * gaussSum (χ * θ) (ψ.mulShift a) := by
  -- Exchange the two sums: for a unit `x`, the sum over `b` is the Gauss sum `g(θ, ψ_{x⁻¹})`.
  calc ∑ b : Rˣ, θ b * kloostermanSum χ ψ a b
      = ∑ x : Rˣ, χ x * ψ (a * x) * gaussSum θ (ψ.mulShift ↑x⁻¹) := by
        simp_rw [MulChar.gaussSum_eq_sum_units, AddChar.mulShift_apply, kloostermanSum_def,
          mul_sum, AddChar.map_add_eq_mul]
        rw [sum_comm]
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun b _ ↦ by rw [mul_comm (b : R)]; ring
    -- Removing the shift, `g(θ, ψ_{x⁻¹}) = θ(x) g(θ, ψ)`.
    _ = ∑ x : Rˣ, (χ * θ) x * ψ.mulShift a x * gaussSum θ ψ := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [gaussSum_mulShift_eq, MulChar.inv_apply_coe, inv_inv, MulChar.mul_apply,
          AddChar.mulShift_apply]
        ring
    _ = gaussSum θ ψ * gaussSum (χ * θ) (ψ.mulShift a) := by
        rw [← sum_mul, mul_comm, MulChar.gaussSum_eq_sum_units (χ * θ)]

/-- Over a finite field, with values in a domain, `K(1; a, 0) = -1` for `a ≠ 0` and a nontrivial
`ψ`. -/
@[simp]
theorem kloostermanSum_one_zero_right {F : Type*} [Field F] [Finite F] [IsDomain R']
    {ψ : AddChar F R'} (hψ : ψ ≠ 1) {a : F} (ha : a ≠ 0) :
    kloostermanSum (1 : MulChar F R') ψ a 0 = -1 := by
  have := Fintype.ofFinite F
  rw [kloostermanSum_zero_right, gaussSum_one_left (AddChar.IsPrimitive.of_ne_one hψ ha)]

end Ring

section Complex

/-- **Conjugation.** Over `ℂ`, conjugation inverts both characters:
`conj K(χ, ψ; a, b) = K(χ⁻¹, ψ⁻¹; a, b)`. -/
theorem star_kloostermanSum_eq (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (a b : R) :
    star (kloostermanSum χ ψ a b) = kloostermanSum χ⁻¹ ψ⁻¹ a b := by
  classical
  have := Fintype.ofFinite R
  simp only [kloostermanSum_def, star_sum, star_mul', MulChar.star_apply', AddChar.inv_apply,
    AddChar.map_neg_eq_conj, RCLike.star_def]

/-- Over `ℂ`, `K(χ⁻¹, ψ; a, b) = χ(-1) conj K(χ, ψ; a, b)`. -/
theorem kloostermanSum_inv_eq_conj (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (a b : R) :
    kloostermanSum χ⁻¹ ψ a b = χ (-1) * starRingEnd ℂ (kloostermanSum χ ψ a b) := by
  rw [starRingEnd_apply, star_kloostermanSum_eq, kloostermanSum_inv_addChar,
    kloostermanSum_neg_neg, ← mul_assoc, ← MulChar.mul_apply]
  simp [MulChar.one_apply isUnit_neg_one]

/-- Over `ℂ`, the Kloosterman sum with the trivial multiplicative character is real. -/
@[simp]
theorem star_kloostermanSum_one (ψ : AddChar R ℂ) (a b : R) :
    star (kloostermanSum 1 ψ a b) = kloostermanSum 1 ψ a b := by
  have h := kloostermanSum_inv_eq_conj (1 : MulChar R ℂ) ψ a b
  rw [inv_one, MulChar.one_apply isUnit_neg_one, one_mul, starRingEnd_apply] at h
  exact h.symm

/-- Over `ℂ`, for a quadratic `χ`, `conj K(χ; a, b) = χ(-1) K(χ; a, b)`: the sum is real if
`χ(-1) = 1` and purely imaginary if `χ(-1) = -1`. -/
theorem star_kloostermanSum_of_isQuadratic {χ : MulChar R ℂ} (hχ : χ.IsQuadratic)
    (ψ : AddChar R ℂ) (a b : R) :
    star (kloostermanSum χ ψ a b) = χ (-1) * kloostermanSum χ ψ a b := by
  have h := kloostermanSum_inv_eq_conj χ ψ a b
  rw [hχ.inv, starRingEnd_apply] at h
  calc star (kloostermanSum χ ψ a b)
      = χ (-1) * (χ (-1) * star (kloostermanSum χ ψ a b)) := by
        rw [← mul_assoc, χ.apply_neg_one_mul_self, one_mul]
    _ = χ (-1) * kloostermanSum χ ψ a b := by rw [← h]

end Complex

end TauCeti
