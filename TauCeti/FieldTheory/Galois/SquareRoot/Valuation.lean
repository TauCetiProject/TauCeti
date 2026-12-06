/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Basic

/-!
# Valuation criteria for automorphisms fixing a square root

Let `v : Valuation L Γ₀` be a valuation on a commutative ring `L`, and let `g : L →+* L` satisfy
`(v.comap g).IsEquiv v`. If `g y = y` and `g c = -c`, then `g` swaps `a = y + c` and `a' = y - c`,
forcing `v a' = v a`, whence `v (2 * y) = v (a' + a) ≤ v a` and
`v (4 * y ^ 2) ≤ v a * v a' = v (y ^ 2 - c ^ 2)` (`Valuation.val_four_mul_sq_le_of_apply_eq_neg`).

Consequently, `v (y ^ 2 - c ^ 2) < v (4 * y ^ 2)` forces `s = 1` whenever `g c = s • c` with
`s : ℤˣ` (`Valuation.eq_one_of_apply_eq_zsmul_of_sq_sub_lt`), and when `L` has no zero divisors and
`g (c ^ 2) = c ^ 2`, it forces `g c = c` (`Valuation.apply_eq_self_of_sq_sub_lt`). Applying this
to `c * u` and `y = 1` gives the multiplicative form `v (1 - c ^ 2 * u ^ 2) < v 4`
(`Valuation.apply_eq_self_of_one_sub_mul_sq_lt`). These specialize to any `ValuationSubring A` with
`A.comap g = A` (via `ValuationSubring.isEquiv_comap_valuation`) and to ideal-power congruences
`1 - x * u ^ 2 ∈ w.asIdeal ^ k` with `(4 : R) ∉ w.asIdeal ^ k` at a height-one prime `w` of a
Dedekind domain (`IsDedekindDomain.HeightOneSpectrum.apply_eq_self_of_one_sub_mul_sq_mem_pow`).

## Main results

* `Valuation.val_four_mul_sq_le_of_apply_eq_neg`: if `(v.comap g).IsEquiv v`, `g c = -c`, and
  `g y = y`, then `v (4 * y ^ 2) ≤ v (y ^ 2 - c ^ 2)`.
* `Valuation.eq_one_of_apply_eq_zsmul_of_sq_sub_lt`: sign triviality (`s = 1` when `g c = s • c`)
  under the valuation bound.
* `Valuation.apply_eq_self_of_sq_sub_lt`, `Valuation.apply_eq_self_of_one_sub_mul_sq_lt`:
  valuation-equivalence criteria forcing `g c = c`.
* `ValuationSubring.isEquiv_comap_valuation`, `ValuationSubring.apply_eq_self_of_sq_sub_lt`,
  `ValuationSubring.apply_eq_self_of_one_sub_mul_sq_lt`: the same criteria when `A.comap g = A`.
* `IsDedekindDomain.HeightOneSpectrum.apply_eq_self_of_one_sub_mul_sq_mem_pow`: ideal-power
  congruence criterion over a Dedekind domain.

## References

* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter II, §4 (Hensel's lemma for
  quadratic polynomials).

## Provenance

Adapted from `New.apply_sqrt_eq_self_of_mem_pow` in `src/Lib/GaloisRep/Main/QuadraticStep.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) (commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from a valuation subring of `ℚ̄` over a number field to arbitrary valuations on
commutative rings, valuation subrings, Dedekind domain ideal-power congruences, and square-root
sign characters.
-/

public section

namespace Valuation

section Sign

variable {L Γ₀ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ₀]

/-- If `(v.comap g).IsEquiv v`, `g c = -c`, and `g y = y`, then
`v (4 * y ^ 2) ≤ v (y ^ 2 - c ^ 2)`. -/
theorem val_four_mul_sq_le_of_apply_eq_neg (v : Valuation L Γ₀) {g : L →+* L}
    (hv : (v.comap g).IsEquiv v) {c y : L} (hneg : g c = -c) (hy : g y = y) :
    v (4 * y ^ 2) ≤ v (y ^ 2 - c ^ 2) := by
  set a : L := y + c
  set a' : L := y - c
  have hga : g a = a' := by simp [a, a', hy, hneg, sub_eq_add_neg]
  have hga' : g a' = a := by simp [a, a', hy, hneg]
  have hval : v a' = v a := by
    rcases le_total (v a) (v a') with h | h
    · exact le_antisymm (by simpa [Valuation.comap_apply, hga, hga'] using (hv a a').mpr h) h
    · exact le_antisymm h (by simpa [Valuation.comap_apply, hga, hga'] using (hv a' a).mpr h)
  have htwo : v (a' + a) ≤ v a := v.map_add_le hval.le le_rfl
  have hsum : (4 : L) * y ^ 2 = (a' + a) * (a' + a) := by simp only [a, a']; ring
  have hprod : y ^ 2 - c ^ 2 = a * a' := by simp only [a, a']; ring
  simpa only [hsum, hprod, map_mul, hval] using mul_le_mul' htwo htwo

/-- **Sign triviality from a valuation bound.** If `(v.comap g).IsEquiv v`, `g y = y`,
`v (y ^ 2 - c ^ 2) < v (4 * y ^ 2)`, and `g c = s • c` with `s : ℤˣ`, then `s = 1`. -/
theorem eq_one_of_apply_eq_zsmul_of_sq_sub_lt (v : Valuation L Γ₀) {g : L →+* L}
    (hv : (v.comap g).IsEquiv v) {c y : L} (hy : g y = y) (hlt : v (y ^ 2 - c ^ 2) < v (4 * y ^ 2))
    {s : ℤˣ} (hg : g c = (s : ℤ) • c) : s = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rfl
  · exact (hlt.not_ge (v.val_four_mul_sq_le_of_apply_eq_neg hv (by simpa using hg) hy)).elim

end Sign

section SquareRoot

variable {L Γ₀ : Type*} [CommRing L] [NoZeroDivisors L] [LinearOrderedCommGroupWithZero Γ₀]

/-- **Valuation criterion for fixing a square root.** If `(v.comap g).IsEquiv v`,
`g (c ^ 2) = c ^ 2`, `g y = y`, and `v (y ^ 2 - c ^ 2) < v (4 * y ^ 2)`, then `g c = c`. -/
theorem apply_eq_self_of_sq_sub_lt (v : Valuation L Γ₀) {g : L →+* L}
    (hv : (v.comap g).IsEquiv v) {c y : L} (hc : g (c ^ 2) = c ^ 2) (hy : g y = y)
    (hlt : v (y ^ 2 - c ^ 2) < v (4 * y ^ 2)) : g c = c :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hc])).resolve_right fun hneg ↦
    hlt.not_ge (v.val_four_mul_sq_le_of_apply_eq_neg hv hneg hy)

/-- **Multiplicative valuation criterion for fixing a square root.** If `(v.comap g).IsEquiv v`,
`g (c ^ 2) = c ^ 2`, `g u = u`, and `v (1 - c ^ 2 * u ^ 2) < v 4`, then `g c = c`. -/
theorem apply_eq_self_of_one_sub_mul_sq_lt (v : Valuation L Γ₀) {g : L →+* L}
    (hv : (v.comap g).IsEquiv v) {c u : L} (hc : g (c ^ 2) = c ^ 2) (hu : g u = u)
    (hlt : v (1 - c ^ 2 * u ^ 2) < v (4 : L)) : g c = c := by
  have hu_ne : u ≠ 0 := by
    rintro rfl
    have h4 : v (4 : L) ≤ 1 := by simpa using v.map_natCast_le_one 4
    exact hlt.not_ge (by simpa using h4)
  have hcu : g (c * u) = c * u :=
    v.apply_eq_self_of_sq_sub_lt hv (y := 1)
      (by rw [mul_pow, map_mul, hc, map_pow, hu]) (map_one g) (by simpa [mul_pow] using hlt)
  exact mul_right_cancel₀ hu_ne (by simpa [map_mul, hu] using hcu)

end SquareRoot

end Valuation

namespace ValuationSubring

variable {L : Type*} [Field L]

/-- If a ring endomorphism `g : L →+* L` stabilizes a valuation subring `A` (`A.comap g = A`),
then `A.valuation.comap g` is equivalent to `A.valuation`. -/
theorem isEquiv_comap_valuation (A : ValuationSubring L) {g : L →+* L} (hA : A.comap g = A) :
    (A.valuation.comap g).IsEquiv A.valuation :=
  Valuation.isEquiv_iff_val_le_one.mpr fun {z} ↦ by
    simpa [Valuation.comap_apply, valuation_le_one_iff] using SetLike.ext_iff.mp hA z

/-- A ring endomorphism `g : L →+* L` preserving a valuation subring `A` (`A.comap g = A`) fixes a
square root `c` whenever `g (c ^ 2) = c ^ 2`, `g y = y`, and
`A.valuation (y ^ 2 - c ^ 2) < A.valuation (4 * y ^ 2)`. -/
theorem apply_eq_self_of_sq_sub_lt (A : ValuationSubring L) {g : L →+* L} (hA : A.comap g = A)
    {c y : L} (hc : g (c ^ 2) = c ^ 2) (hy : g y = y)
    (hlt : A.valuation (y ^ 2 - c ^ 2) < A.valuation (4 * y ^ 2)) : g c = c :=
  A.valuation.apply_eq_self_of_sq_sub_lt (A.isEquiv_comap_valuation hA) hc hy hlt

/-- Multiplicative form of `ValuationSubring.apply_eq_self_of_sq_sub_lt`: if `A.comap g = A`,
`g (c ^ 2) = c ^ 2`, `g u = u`, and `A.valuation (1 - c ^ 2 * u ^ 2) < A.valuation 4`, then
`g c = c`. -/
theorem apply_eq_self_of_one_sub_mul_sq_lt (A : ValuationSubring L) {g : L →+* L}
    (hA : A.comap g = A) {c u : L} (hc : g (c ^ 2) = c ^ 2) (hu : g u = u)
    (hlt : A.valuation (1 - c ^ 2 * u ^ 2) < A.valuation (4 : L)) : g c = c :=
  A.valuation.apply_eq_self_of_one_sub_mul_sq_lt (A.isEquiv_comap_valuation hA) hc hu hlt

end ValuationSubring

namespace IsDedekindDomain.HeightOneSpectrum

/-- **Ideal-power criterion for fixing a square root over a Dedekind domain.** Let `w` be a
height-one prime of a Dedekind domain `R` with fraction field `K`, let `L` be a commutative
`K`-algebra without zero divisors equipped with a valuation `v` extending `w.valuation K`, and let
`g : L →ₐ[K] L` preserve the equivalence class of `v`. If `c ^ 2 = algebraMap R L x`,
`1 - x * u ^ 2 ∈ w.asIdeal ^ k`, and `(4 : R) ∉ w.asIdeal ^ k`, then `g c = c`. -/
theorem apply_eq_self_of_one_sub_mul_sq_mem_pow {R K L Γ₀ : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing L]
    [NoZeroDivisors L] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [LinearOrderedCommGroupWithZero Γ₀] (w : HeightOneSpectrum R) (v : Valuation L Γ₀)
    (hvw : (v.comap (algebraMap K L)).IsEquiv (w.valuation K)) {g : L →ₐ[K] L}
    (hv : (v.comap (g : L →+* L)).IsEquiv v) {c : L} {x u : R} {k : ℕ}
    (hc : c ^ 2 = algebraMap R L x) (hu : 1 - x * u ^ 2 ∈ w.asIdeal ^ k)
    (h4 : (4 : R) ∉ w.asIdeal ^ k) : g c = c := by
  have hlt_w : w.valuation K (algebraMap R K (1 - x * u ^ 2)) <
      w.valuation K (algebraMap R K 4) := by
    rw [w.valuation_of_algebraMap, w.valuation_of_algebraMap]
    exact lt_of_le_of_lt ((w.intValuation_le_pow_iff_mem _ k).mpr hu)
      (lt_of_not_ge fun h ↦ h4 ((w.intValuation_le_pow_iff_mem 4 k).mp h))
  have hlt : v (1 - c ^ 2 * (algebraMap R L u) ^ 2) < v (4 : L) := by
    have hlt_v : v (algebraMap K L (algebraMap R K (1 - x * u ^ 2))) <
        v (algebraMap K L (algebraMap R K 4)) :=
      (Valuation.isEquiv_iff_val_lt_val.mp hvw).mpr hlt_w
    simpa [← IsScalarTower.algebraMap_apply R K L, hc, map_ofNat] using hlt_v
  exact v.apply_eq_self_of_one_sub_mul_sq_lt hv
    (by simp [hc, IsScalarTower.algebraMap_apply R K L])
    (by simp [IsScalarTower.algebraMap_apply R K L]) hlt

end IsDedekindDomain.HeightOneSpectrum
