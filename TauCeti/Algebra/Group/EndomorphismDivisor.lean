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
`φA : A →* A` and `φB : B →* B` (`φB (h x) = h (φA x)`). If elements `ξ, τ, μ : A` satisfy
`ξ * τ = μ`, `φA τ = μ`, and `h (φA ξ)` is a unit in `B`, then every iterate `φA^[n] a` of a
divisor `a ∣ μ` maps to a divisor of `h μ` in `B`. Consequently, after composing with any monoid
homomorphism `ι : B →* B'` sending `h μ` to a unit, every `ι (h (φA^[n] a))` (and, under a
`φA`-commuting `MulDistribMulAction` with `g • τ ∣ τ`, every `ι (h (φA^[n] (g • a)))`) is a unit
of `B'`.

In `p`-adic Hodge theory this applies to `A = A_inf`, `φA = φ`, `B = B⁺`, `B' = B_max`, and the
Galois action of `G_K` on `A_inf` so that `φ^n (g • a)` is a unit in `B_max` for every divisor
`a ∣ μ`.

## Main results

* `MonoidHom.map_iterate_dvd_map_of_dvd`: `h (φA^[n] a) ∣ h μ` for every `n : ℕ` and `a ∣ μ`.
* `MonoidHom.isUnit_map_iterate_of_dvd`: `ι (h (φA^[n] a))` is a unit when `ι (h μ)` is a unit.
* `MonoidHom.isUnit_map_iterate_smul_of_dvd`: `ι (h (φA^[n] (g • a)))` is a unit under a
  `φA`-commuting `G`-action satisfying `g • τ ∣ τ`.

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

/-- If `ξ * τ = μ`, `φA τ = μ`, `φB` lifts `φA` along `h : A →* B`, and `h (φA ξ)` is a unit in
`B`, then `h (φA^[n] a) ∣ h μ` for every `n : ℕ` and `a ∣ μ`. -/
theorem map_iterate_dvd_map_of_dvd (φA : A →* A) (φB : B →* B) (h : A →* B)
    (hφ : ∀ x : A, φB (h x) = h (φA x)) {ξ τ μ : A} (hμ : ξ * τ = μ) (hτ : φA τ = μ)
    (hξ : IsUnit (h (φA ξ))) {a : A} (ha : a ∣ μ) (n : ℕ) : h (φA^[n] a) ∣ h μ := by
  induction n with
  | zero => exact map_dvd h ha
  | succ k ih =>
    have hstep := map_dvd φB ih
    rw [hφ, hφ, ← hμ, map_mul, hτ, map_mul] at hstep
    rw [Function.iterate_succ_apply']
    exact hξ.dvd_mul_left.mp hstep

/-- In the setting of `MonoidHom.map_iterate_dvd_map_of_dvd`, if `ι : B →* B'` sends `h μ` to a
unit, then `ι (h (φA^[n] a))` is a unit of `B'` for every `n : ℕ` and `a ∣ μ`. -/
theorem isUnit_map_iterate_of_dvd {B' : Type*} [CommMonoid B'] (φA : A →* A) (φB : B →* B)
    (h : A →* B) (ι : B →* B') (hφ : ∀ x : A, φB (h x) = h (φA x)) {ξ τ μ : A}
    (hμ : ξ * τ = μ) (hτ : φA τ = μ) (hξ : IsUnit (h (φA ξ))) (hμ_unit : IsUnit (ι (h μ)))
    {a : A} (ha : a ∣ μ) (n : ℕ) : IsUnit (ι (h (φA^[n] a))) :=
  isUnit_of_dvd_unit (map_dvd ι (φA.map_iterate_dvd_map_of_dvd φB h hφ hμ hτ hξ ha n)) hμ_unit

/-- **Endomorphism-group translates of divisors of `μ` are units.** In the setting of
`MonoidHom.isUnit_map_iterate_of_dvd` (so `ξ * τ = μ`, `φA τ = μ`, `φB` lifts `φA` along `h`, and
`h (φA ξ)` is a unit), if `G` acts on `A` by monoid endomorphisms commuting with `φA` and
satisfying `g • τ ∣ τ`, then for every `(n, g) ∈ ℕ × G` and every `a ∣ μ`, `ι (h (φA^[n] (g • a)))`
is a unit whenever `ι (h μ)` is a unit. -/
theorem isUnit_map_iterate_smul_of_dvd {G B' : Type*} [Monoid G] [MulDistribMulAction G A]
    [CommMonoid B'] (φA : A →* A) (φB : B →* B) (h : A →* B) (ι : B →* B')
    (hφ : ∀ x : A, φB (h x) = h (φA x)) (hcomm : ∀ (g : G) (x : A), g • φA x = φA (g • x))
    {ξ τ μ : A} (hμ : ξ * τ = μ) (hτ : φA τ = μ) (hτg : ∀ g : G, g • τ ∣ τ)
    (hξ : IsUnit (h (φA ξ))) (hμ_unit : IsUnit (ι (h μ))) {a : A} (ha : a ∣ μ) (n : ℕ) (g : G) :
    IsUnit (ι (h (φA^[n] (g • a)))) := by
  have hga : g • a ∣ μ := by
    have h1 : g • a ∣ g • μ := map_dvd (MulDistribMulAction.toMonoidHom A g) ha
    have h2 : g • μ ∣ μ := by
      rw [← hτ, hcomm]
      exact map_dvd φA (hτg g)
    exact h1.trans h2
  exact φA.isUnit_map_iterate_of_dvd φB h ι hφ hμ hτ hξ hμ_unit hga n

end MonoidHom
