/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.Algebra.Group.Action.End

import Mathlib.Algebra.Divisibility.Hom

/-!
# Divisibility and units under iterated monoid endomorphisms

Let `h : A →* B` be a homomorphism of commutative monoids intertwined by endomorphisms
`φA : A →* A` and `φB : B →* B` (`φB (h x) = h (φA x)`). If an element `μ : A` satisfies
`h (φA μ) ∣ h μ`, then every iterate `φA^[n] a` of a divisor `a ∣ μ` maps to a divisor of `h μ`
in `B`. Consequently, after composing with any monoid homomorphism `ι : B →* B'` sending `h μ` to a
unit, every `ι (h (φA^[n] a))` (and, under a `MulDistribMulAction` with `g • μ ∣ μ`, every
`ι (h (φA^[n] (g • a)))`) is a unit of `B'`.

In `p`-adic Hodge theory this applies to `A = A_inf`, `φA = φ`, `B = B⁺`, `B' = B_max`, and the
Galois action of `G_K` on `A_inf` so that `φ^n (g • a)` is a unit in `B_max` for every divisor
`a ∣ μ`.

## Main results

* `MonoidHom.map_iterate_dvd_map_of_dvd`: `h (φA^[n] a) ∣ h μ` for every `n : ℕ` and `a ∣ μ`.
* `MonoidHom.isUnit_map_iterate_of_dvd`: `ι (h (φA^[n] a))` is a unit when `ι (h μ)` is a unit.
* `MonoidHom.isUnit_map_iterate_smul_of_dvd`: `ι (h (φA^[n] (g • a)))` is a unit under a
  `G`-action satisfying `g • μ ∣ μ`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.isUnit_smul_of_dvd_mu`).
-/

public section

namespace MonoidHom

variable {A B : Type*} [CommMonoid A] [CommMonoid B]

/-- If `φB` lifts `φA` along `h : A →* B` and `h (φA μ) ∣ h μ`, then `h (φA^[n] a) ∣ h μ` for
every `n : ℕ` and `a ∣ μ`. -/
theorem map_iterate_dvd_map_of_dvd (φA : A →* A) (φB : B →* B) (h : A →* B)
    (hφ : ∀ x : A, φB (h x) = h (φA x)) {μ : A} (hμ : h (φA μ) ∣ h μ)
    {a : A} (ha : a ∣ μ) (n : ℕ) : h (φA^[n] a) ∣ h μ := by
  induction n with
  | zero => exact map_dvd h ha
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← hφ]
    exact (map_dvd φB ih).trans (by rw [hφ]; exact hμ)

/-- In the setting of `MonoidHom.map_iterate_dvd_map_of_dvd`, if `ι : B →* B'` sends `h μ` to a
unit, then `ι (h (φA^[n] a))` is a unit of `B'` for every `n : ℕ` and `a ∣ μ`. -/
theorem isUnit_map_iterate_of_dvd {B' : Type*} [CommMonoid B'] (φA : A →* A) (φB : B →* B)
    (h : A →* B) (ι : B →* B') (hφ : ∀ x : A, φB (h x) = h (φA x)) {μ : A}
    (hμ : h (φA μ) ∣ h μ) (hμ_unit : IsUnit (ι (h μ))) {a : A} (ha : a ∣ μ) (n : ℕ) :
    IsUnit (ι (h (φA^[n] a))) :=
  isUnit_of_dvd_unit (map_dvd ι (φA.map_iterate_dvd_map_of_dvd φB h hφ hμ ha n)) hμ_unit

/-- **Endomorphism-group translates of divisors of `μ` are units.** In the setting of
`MonoidHom.isUnit_map_iterate_of_dvd`, if `G` acts on `A` by monoid endomorphisms with
`g • μ ∣ μ`, then for every `(n, g) ∈ ℕ × G` and every `a ∣ μ`, `ι (h (φA^[n] (g • a)))` is a
unit whenever `ι (h μ)` is a unit. -/
theorem isUnit_map_iterate_smul_of_dvd {G B' : Type*} [Monoid G] [MulDistribMulAction G A]
    [CommMonoid B'] (φA : A →* A) (φB : B →* B) (h : A →* B) (ι : B →* B')
    (hφ : ∀ x : A, φB (h x) = h (φA x)) {μ : A} (hμ : h (φA μ) ∣ h μ)
    (hμg : ∀ g : G, g • μ ∣ μ) (hμ_unit : IsUnit (ι (h μ))) {a : A} (ha : a ∣ μ) (n : ℕ) (g : G) :
    IsUnit (ι (h (φA^[n] (g • a)))) :=
  φA.isUnit_map_iterate_of_dvd φB h ι hφ hμ hμ_unit
    ((map_dvd (MulDistribMulAction.toMonoidHom A g) ha).trans (hμg g)) n

end MonoidHom
