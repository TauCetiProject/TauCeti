/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.HolomorphicAtCusp
public import TauCeti.RingTheory.LaurentSeries.ChangeParameter

/-!
# Holomorphy of Tate expansions after a change of parameter

For a weakly holomorphic modular form of the Weierstrass coordinate-change action, one may test
holomorphy on the Tate curve after extending coefficients from `ℤ` to any characteristic-zero
ring and replacing `q` by `(a t)^d` for a unit `a` and a positive integer `d`.
-/

public section

open TauCeti TauCeti.LaurentSeries
open scoped PowerSeries LaurentSeries

namespace WeierstrassCurve.IsWeaklyHolomorphicModularForm

/-- The Tate expansion over `R` in the parameter `q = (a t)^d` has no negative powers exactly
when the weakly holomorphic modular form comes from an integral modular form. -/
theorem rescale_expand_specializeElliptic_tateCurve_mem_range_iff
    {k : ℤ} {f : Universal.EllipticRing} (hf : IsWeaklyHolomorphicModularForm k f)
    {R : Type*} [CommRing R] [CharZero R] (a : Rˣ) (d : ℕ+) :
    rescale a (LaurentSeries.expand R d
      (((tateCurve.baseChange ℤ⸨X⸩).map
        (HahnSeries.mapRingHom (Int.castRingHom R))).specializeElliptic f)) ∈
      Set.range (algebraMap R⟦X⟧ R⸨X⸩) ↔
        ∃ p, IsIntegralModularForm k.toNat p ∧ f = algebraMap _ _ p := by
  rw [specializeElliptic_map, RingHom.comp_apply, HahnSeries.mapRingHom_apply,
    LaurentSeries.coe_algebraMap, rescale_mem_range_ofPowerSeries_iff,
    expand_mem_range_ofPowerSeries_iff, map_mem_range_ofPowerSeries_iff (φ := Int.castRingHom R)
      (by simp)]
  exact hf.specializeElliptic_tateCurve_mem_range_iff

end WeierstrassCurve.IsWeaklyHolomorphicModularForm
