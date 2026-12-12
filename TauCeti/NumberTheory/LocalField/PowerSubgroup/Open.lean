/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Algebra.Group.PowMonoidHom
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import Mathlib.GroupTheory.IndexNSmul

/-!
# Openness of power subgroups of a local field

When the image of a natural number `n` in a nonarchimedean local field `K` is nonzero, the
`n`-th powers in `Kˣ` contain an open deep-unit subgroup. This applies to every nonzero `n` in
mixed characteristic and to exponents prime to the characteristic in equal characteristic.
The resulting openness and closedness, and the criterion for a subgroup of finite exponent,
are used when passing from finite quotients of `Kˣ` to continuous characters. The same deep-unit
identity shows that the `n`-th power map is open at `1` (`TauCeti.nhds_one_le_map_pow`): the
`n`-th powers of the units in any neighbourhood of `1` form a neighbourhood of `1`, so units close
to `1` have `n`-th roots close to `1`.

The deep-unit power identity used here is `unitFiltration_le_range_powMonoidHom`; its proof
uses the binomial expansion and completeness of `K`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter V, §3.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5.
-/

public section

open IsNonarchimedeanLocalField Topology

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The subgroup of `n`-th powers of a nonarchimedean local field is open whenever
`(n : K) ≠ 0`. -/
theorem isOpen_range_powMonoidHom {n : ℕ} (hn : (n : K) ≠ 0) :
    IsOpen ((powMonoidHom n : Kˣ →* Kˣ).range : Set Kˣ) := by
  have hle : unitFiltration K (natCastValuation K n hn + 1 + natCastValuation K n hn) ≤
      (powMonoidHom n : Kˣ →* Kˣ).range := unitFiltration_le_range_powMonoidHom hn
    (i := natCastValuation K n hn + 1) fun p hp hpK hpn =>
      natCastValuation_lt_sub_one_mul_of_lt_of_dvd hn
        (Nat.lt_succ_self _) hp hpK hpn
  exact Subgroup.isOpen_mono hle (isOpen_unitFiltration _)

/-- **Units near `1` have `n`-th roots near `1`** whenever `(n : K) ≠ 0`: the `n`-th power map of
`Kˣ` sends every neighbourhood of `1` to a neighbourhood of `1`. -/
theorem nhds_one_le_map_pow {n : ℕ} (hn : (n : K) ≠ 0) :
    𝓝 (1 : Kˣ) ≤ (𝓝 1).map (· ^ n) := by
  intro s hs
  obtain ⟨i, -, hi⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.1 (Filter.mem_map.1 hs)
  -- At a depth `j ≥ i` beyond `v_K(n)`, the `n`-th powers of `U(K, j)` fill `U(K, j + v_K(n))`.
  set j := max i (natCastValuation K n hn + 1)
  have hj := map_powMonoidHom_unitFiltration hn (i := j) fun p hp hpK hpn ↦
    natCastValuation_lt_sub_one_mul_of_lt_of_dvd hn
      ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hp hpK hpn
  refine Filter.mem_of_superset (unitFiltration_mem_nhds_one (j + natCastValuation K n hn)) ?_
  rw [← hj]
  rintro _ ⟨x, hx, rfl⟩
  simpa only [powMonoidHom_apply, Set.mem_preimage] using
    hi (unitFiltration_antitone (le_max_left _ _) hx)

/-- The subgroup of `n`-th powers is closed whenever `(n : K) ≠ 0`. -/
theorem isClosed_range_powMonoidHom {n : ℕ} (hn : (n : K) ≠ 0) :
    IsClosed ((powMonoidHom n : Kˣ →* Kˣ).range : Set Kˣ) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_range_powMonoidHom hn)

/-- In characteristic zero, the quotient of `Kˣ` by its `n`-th powers is discrete for every
nonzero `n`, since the `n`-th powers are open. -/
instance instDiscreteTopologyQuotientRangePowMonoidHom [CharZero K] {n : ℕ} [NeZero n] :
    DiscreteTopology (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :=
  QuotientGroup.discreteTopology (isOpen_range_powMonoidHom (Nat.cast_ne_zero.2 (NeZero.ne n)))

variable (K) in
/-- When two is nonzero, the local square-class quotient is discrete, since the squares are open.
This theorem applies to the literal quotient, with its quotient topology. -/
theorem discreteTopology_localSquareClasses (h2 : (2 : K) ≠ 0) :
    DiscreteTopology (Kˣ ⧸ Subgroup.square Kˣ) := by
  apply QuotientGroup.discreteTopology
  rw [square_eq_range_powMonoidHom]
  exact isOpen_range_powMonoidHom h2

/-- A subgroup of `Kˣ` is open if the exponent of its quotient is nonzero in `K`. -/
theorem isOpen_of_natCast_exponent_ne_zero {H : Subgroup Kˣ}
    (hH : (Monoid.exponent (Kˣ ⧸ H) : K) ≠ 0) : IsOpen (H : Set Kˣ) := by
  refine Subgroup.isOpen_mono ?_ (isOpen_range_powMonoidHom hH)
  rintro _ ⟨y, rfl⟩
  simpa [← QuotientGroup.eq_one_iff] using Monoid.pow_exponent_eq_one (y : Kˣ ⧸ H)

/-- A subgroup of `Kˣ` is open if its index is nonzero in `K`. -/
theorem isOpen_of_natCast_index_ne_zero {H : Subgroup Kˣ} (hH : (H.index : K) ≠ 0) :
    IsOpen (H : Set Kˣ) := by
  have hExp : (Monoid.exponent (Kˣ ⧸ H) : K) ≠ 0 := by
    exact ne_zero_of_dvd_ne_zero (by simpa only [H.index_eq_card] using hH)
      (Nat.cast_dvd_cast Group.exponent_dvd_nat_card)
  exact isOpen_of_natCast_exponent_ne_zero hExp

end TauCeti
