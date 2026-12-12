/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.HolomorphicAtCusp
public import TauCeti.RingTheory.LaurentSeries.Substitution.Lattice

/-!
# Holomorphy of Tate expansions after a change of parameter

For a weakly holomorphic modular form of the Weierstrass coordinate-change action, one may test
holomorphy on the Tate curve after extending coefficients from `ℤ` to any characteristic-zero
ring and replacing `q` by `φ(t)^d`, where `φ` is a formal coordinate and `d` is positive.
Rescaling by a unit is the case `φ(t) = a t`.
-/

public section

open TauCeti TauCeti.LaurentSeries
open scoped PowerSeries LaurentSeries

namespace WeierstrassCurve.IsWeaklyHolomorphicModularForm

/-- After the ramified change `q = φ(t)^d`, the Tate expansion over `R` has no pole exactly
when the weakly holomorphic modular form comes from an integral modular form. -/
theorem substAlgEquiv_expand_specializeElliptic_tateCurve_mem_range_iff
    {k : ℤ} {f : Universal.EllipticRing} (hf : IsWeaklyHolomorphicModularForm k f)
    {R : Type*} [CommRing R] [CharZero R] (φ : FormalCoordinate R) (d : ℕ+) :
    substAlgEquiv φ (LaurentSeries.expand R d
      (((tateCurve.baseChange ℤ⸨X⸩).map
        (HahnSeries.mapRingHom (Int.castRingHom R))).specializeElliptic f)) ∈
      Set.range (algebraMap R⟦X⟧ R⸨X⸩) ↔
        ∃ p, IsIntegralModularForm k.toNat p ∧ f = algebraMap _ _ p := by
  have hcast : ∀ z, Int.castRingHom R z = 0 → z = 0 := by simp
  have hd : 0 < (d : ℤ) := by exact_mod_cast d.pos
  have hφ (g : R⸨X⸩) : substAlgEquiv φ g ∈ Set.range (HahnSeries.ofPowerSeries ℤ R) ↔
      g ∈ Set.range (HahnSeries.ofPowerSeries ℤ R) := by
    simpa only [Set.mem_range, ← mem_lattice_zero_iff] using
      (substAlgEquiv_mem_lattice_iff φ (f := g) (a := 0))
  rw [LaurentSeries.coe_algebraMap, hφ]
  simpa only [LaurentSeries.coe_algebraMap, mem_range_ofPowerSeries_iff_zero_le_order,
    specializeElliptic_map, RingHom.comp_apply, HahnSeries.mapRingHom_apply,
    LaurentSeries.order_expand, mul_nonneg_iff_of_pos_left hd, HahnSeries.order_map_eq _ hcast]
    using hf.specializeElliptic_tateCurve_mem_range_iff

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
  simpa only [substAlgEquiv_homothety] using
    hf.substAlgEquiv_expand_specializeElliptic_tateCurve_mem_range_iff
      (FormalCoordinate.homothety a) d

end WeierstrassCurve.IsWeaklyHolomorphicModularForm
