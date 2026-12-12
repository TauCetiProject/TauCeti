/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.HolomorphicAtCusp
public import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
public import TauCeti.RingTheory.LaurentSeries.Substitution.Lattice
public import TauCeti.RingTheory.LaurentSeries.Substitution.Order

/-!
# Holomorphy of Tate expansions after a change of parameter

For a weakly holomorphic modular form of the Weierstrass coordinate-change action, one may test
holomorphy on the Tate curve after extending coefficients from `ℤ` to any characteristic-zero
ring and replacing `q` by `t^d u(t)`, where `u` is a unit power series and `d` is positive.
This includes every positive power of a formal coordinate.
Over a characteristic-zero field, one may replace `q` by any nonzero power series with
vanishing constant coefficient.
-/

public section

open TauCeti TauCeti.LaurentSeries
open scoped PowerSeries LaurentSeries

namespace WeierstrassCurve.IsWeaklyHolomorphicModularForm

private theorem zero_le_order_specializeElliptic_tateCurve_iff
    {k : ℤ} {f : Universal.EllipticRing} (hf : IsWeaklyHolomorphicModularForm k f)
    (R : Type*) [CommRing R] [CharZero R] :
    0 ≤ (((tateCurve.baseChange ℤ⸨X⸩).map
      (HahnSeries.mapRingHom (Int.castRingHom R))).specializeElliptic f).order ↔
        ∃ p, IsIntegralModularForm k.toNat p ∧ f = algebraMap _ _ p := by
  rw [specializeElliptic_map, RingHom.comp_apply,
    HahnSeries.order_mapRingHom_of_injective _ (Int.cast_injective (α := R))]
  simpa only [LaurentSeries.coe_algebraMap, mem_range_ofPowerSeries_iff_zero_le_order] using
    hf.specializeElliptic_tateCurve_mem_range_iff

open PowerSeries in
/-- Let the change of Tate parameter be `q = t^d u(t)`, with positive `d` and a unit power
series `u`. For any Laurent-series homomorphism extending this substitution, its value on the
Tate expansion is a power series exactly when the weakly holomorphic form is integral. -/
theorem map_specializeElliptic_tateCurve_mem_range_iff
    {k : ℤ} {f : Universal.EllipticRing} (hf : IsWeaklyHolomorphicModularForm k f)
    {R : Type*} [CommRing R] [CharZero R] (d : ℕ+) (u : R⟦X⟧ˣ)
    (σ : R⸨X⸩ →+* R⸨X⸩) (hσ : ∀ p : R⟦X⟧,
      σ p = ((p.subst ((X : R⟦X⟧) ^ (d : ℕ) * (u : R⟦X⟧)) : R⟦X⟧) : R⸨X⸩)) :
    σ (((tateCurve.baseChange ℤ⸨X⸩).map
      (HahnSeries.mapRingHom (Int.castRingHom R))).specializeElliptic f) ∈
      Set.range (algebraMap R⟦X⟧ R⸨X⸩) ↔
        ∃ p, IsIntegralModularForm k.toNat p ∧ f = algebraMap _ _ p := by
  have hd : 0 < (d : ℤ) := by exact_mod_cast d.pos
  rw [LaurentSeries.coe_algebraMap, mem_range_ofPowerSeries_iff_zero_le_order,
    order_map_of_subst_X_pow_mul d u σ hσ, mul_nonneg_iff_of_pos_left hd]
  exact hf.zero_le_order_specializeElliptic_tateCurve_iff R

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
  have hlattice (g : R⸨X⸩) :
      g ∈ Set.range (HahnSeries.ofPowerSeries ℤ R) ↔ g ∈ lattice R R 0 :=
    (mem_lattice_zero_iff (f := g)).symm
  let g := ((tateCurve.baseChange ℤ⸨X⸩).map
    (HahnSeries.mapRingHom (Int.castRingHom R))).specializeElliptic f
  calc
    _ ↔ LaurentSeries.expand R d g ∈ Set.range (algebraMap R⟦X⟧ R⸨X⸩) := by
      simp only [g, LaurentSeries.coe_algebraMap, hlattice, substAlgEquiv_mem_lattice_iff]
    _ ↔ _ := by
      apply hf.map_specializeElliptic_tateCurve_mem_range_iff d 1
        (LaurentSeries.expand R d).toRingHom
      intro p
      simp [LaurentSeries.expand_coe, PowerSeries.expand_apply]

/-- Over a characteristic-zero field, replacing the Tate parameter by any nonzero power series
of positive order detects whether a weakly holomorphic form comes from an integral form. -/
theorem substAlgHom_specializeElliptic_tateCurve_mem_range_iff
    {k : ℤ} {f : Universal.EllipticRing} (hf : IsWeaklyHolomorphicModularForm k f)
    {K : Type*} [Field K] [CharZero K] {ψ : K⟦X⟧} (hψ : PowerSeries.constantCoeff ψ = 0)
    (hψ₀ : ψ ≠ 0) :
    substAlgHom hψ hψ₀ (((tateCurve.baseChange ℤ⸨X⸩).map
      (HahnSeries.mapRingHom (Int.castRingHom K))).specializeElliptic f) ∈
      Set.range (algebraMap K⟦X⟧ K⸨X⸩) ↔
        ∃ p, IsIntegralModularForm k.toNat p ∧ f = algebraMap _ _ p := by
  let d : ℕ+ := ⟨ψ.order.toNat, Nat.pos_of_ne_zero (PowerSeries.toNat_order_ne_zero hψ hψ₀)⟩
  let u := PowerSeries.Unit_of_divided_by_X_pow_order ψ
  apply hf.map_specializeElliptic_tateCurve_mem_range_iff d u
    (substAlgHom hψ hψ₀).toRingHom
  intro p
  simp [d, u, PowerSeries.Unit_of_divided_by_X_pow_order_nonzero hψ₀,
    PowerSeries.X_pow_order_mul_divXPowOrder, TauCeti.LaurentSeries.substAlgHom_coe]

end WeierstrassCurve.IsWeaklyHolomorphicModularForm
