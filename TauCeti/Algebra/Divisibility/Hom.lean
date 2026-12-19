/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Hom
public import Mathlib.Algebra.Regular.Basic

/-!
# Descent of power divisibility along monoid homomorphisms

If `h : A → B` is a monoid homomorphism between commutative monoids, `h ξ` is regular in `B`, and
divisibility by `ξ` descends along `h` (`h ξ ∣ h a → ξ ∣ a`), then divisibility by every power
`ξ ^ n` descends along `h` (`h ξ ^ n ∣ h a → ξ ^ n ∣ a`).

## Main results

* `TauCeti.pow_dvd_of_map_pow_dvd`: power-divisibility descent along a `MonoidHomClass`.

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`
  (`New.Period.xi_pow_dvd_of_algebraMap_BPlus_dvd`).
-/

public section

namespace TauCeti

/-- If `h ξ` is regular and `h ξ ∣ h a → ξ ∣ a`, then `h ξ ^ n ∣ h a → ξ ^ n ∣ a` for all `n`. -/
theorem pow_dvd_of_map_pow_dvd {F A B : Type*} [CommMonoid A] [CommMonoid B] [FunLike F A B]
    [MonoidHomClass F A B] (h : F) {ξ : A} (hreg : IsRegular (h ξ))
    (h1 : ∀ a : A, h ξ ∣ h a → ξ ∣ a) : ∀ {n : ℕ} {a : A}, h ξ ^ n ∣ h a → ξ ^ n ∣ a
  | 0, _, _ => by rw [pow_zero]; exact one_dvd _
  | n + 1, a, hdvd => by
    obtain ⟨b, rfl⟩ := h1 a ((dvd_pow_self (h ξ) (Nat.succ_ne_zero n)).trans hdvd)
    obtain ⟨w, hw⟩ := hdvd
    rw [pow_succ', mul_assoc, map_mul] at hw
    exact pow_succ' ξ n ▸ mul_dvd_mul_left ξ (pow_dvd_of_map_pow_dvd h hreg h1 ⟨w, hreg.left hw⟩)

end TauCeti
