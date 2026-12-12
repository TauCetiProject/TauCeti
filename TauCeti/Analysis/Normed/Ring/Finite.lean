/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Ring homomorphisms on finite-order units

The values of a unit-valued character of a finite monoid have norm one after
applying a ring homomorphism into a ring with a multiplicative norm.
-/

public section

/-- A unit-valued character on a finite monoid has norm-one values after applying a ring
homomorphism into a ring with a multiplicative seminorm that takes value one at one. -/
theorem RingHom.norm_apply_monoidHom_units_eq_one_of_finite {Q R K : Type*}
    [Monoid Q] [Finite Q] [Semiring R] [SeminormedRing K] [NormMulClass K] [NormOneClass K]
    (place : R →+* K) (χ : Q →* Rˣ) (q : Q) : ‖place (χ q : R)‖ = 1 := by
  have hχ : IsOfFinOrder (χ q) := by
    apply finite_powers.1
    refine (Set.finite_range χ).subset ?_
    intro x hx
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff x (χ q)).1 hx
    exact ⟨q ^ n, map_pow χ q n⟩
  let f := (normHom : K →*₀ ℝ).toMonoidHom.comp
    (place.toMonoidHom.comp (Units.coeHom R))
  exact (f.isOfFinOrder hχ).eq_one (norm_nonneg _)
