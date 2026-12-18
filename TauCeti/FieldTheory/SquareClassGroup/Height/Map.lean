/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.SquareClassGroup.Height.Basic
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove

import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import TauCeti.RingTheory.RamificationInertia.AbsNorm

/-!
# The height of a square class under a finite extension

Let `B / A` be a finite torsion-free extension of Dedekind domains, with fraction fields `L / K`.
For a prime `w` of `B` above the prime `v` of `A`, the valuation of a unit `u` of `K` at `w` is
`e(w | v)` times its valuation at `v`. So `w` lies in the odd support of the image of `u` in `L`
exactly when `v` lies in the odd support of `u` and the ramification index `e(w | v)` is odd.

At a prime `v` of the odd support of a class `s` over which every prime of `B` is unramified,
the primes `w | v` all lie in the odd support of the image `s_L` of `s`, and their norms multiply
to `N v ^ [L : K]`. Comparing the heights of `s` and `s_L`, only the ramified primes can be
lost: if every prime of `B` outside a finite set `T` of primes of `A` is unramified, then

```
H_A(s) ^ [L : K] ≤ (∏_{v ∈ T} N v) ^ [L : K] · H_B(s_L).
```

This is how the height over a number field of the image of a rational square class is bounded
below, which shows that each coset of the image of `ℚˣ / ℚˣ²` contains few classes of small
height.

## Main results

* `TauCeti.mem_oddSupport_map`: the odd support of the image of a unit.
* `TauCeti.SquareClassGroup.oddSupport_squareClassMap`: the odd support of the image of a square
  class.
* `TauCeti.SquareClassGroup.prod_absNorm_pow_finrank_le_height_squareClassMap`: unramified primes
  of the odd support contribute their norms to the power `[L : K]` to the height of the image.
* `TauCeti.SquareClassGroup.height_pow_finrank_le_mul_height_squareClassMap`:
  `H_A(s) ^ [L : K] ≤ (∏_{v ∈ T} N v) ^ [L : K] · H_B(s_L)`.
-/

public section

namespace TauCeti

open IsDedekindDomain Module

variable {A K B L : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra A B] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [IsScalarTower A B L] [Module.IsTorsionFree A B]

/-- A prime `w` of `B` lies in the odd support of the image in `L` of a unit `u` of `K` exactly
when `u` has odd valuation at the prime `v` of `A` below `w` and the ramification index
`e(w | v)` is odd: the valuation of `u` at `w` is `e(w | v)` times its valuation at `v`. -/
theorem mem_oddSupport_map [Algebra.IsIntegral A B] {u : Kˣ} {w : HeightOneSpectrum B} :
    w ∈ oddSupport B (Units.map (algebraMap K L).toMonoidHom u) ↔
      w.under A ∈ oddSupport A u ∧ Odd (w.asIdeal.ramificationIdx A) := by
  have h : w.valuationOfNeZero (Units.map (algebraMap K L).toMonoidHom u) =
      (w.under A).valuationOfNeZero u ^ w.asIdeal.ramificationIdx A := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq_iff]
    simp [← HeightOneSpectrum.valuation_liesOver L (w.under A) w]
  rw [mem_oddSupport, mem_oddSupport, h, toAdd_pow, nsmul_eq_mul, Int.odd_mul, Int.odd_natCast,
    and_comm]

namespace SquareClassGroup

/-- The odd support of the image of a square class of `K` in `L` consists of the primes `w` of `B`
above the odd support of the class at which the ramification index is odd. -/
theorem oddSupport_squareClassMap [Algebra.IsIntegral A B] (s : SquareClassGroup K) :
    ((algebraMap K L).squareClassMap s).oddSupport B =
      {w | w.under A ∈ s.oddSupport A ∧ Odd (w.asIdeal.ramificationIdx A)} := by
  ext w
  rw [← squareClass_toMul_out s, RingHom.squareClassMap_apply, oddSupport_squareClass,
    oddSupport_squareClass]
  exact mem_oddSupport_map

variable [Module.Finite A B] [Ring.HasFiniteQuotients B]

/-- **Unramified primes of the odd support contribute their norms to the power `[L : K]`.** If `S`
is a finite set of primes in the odd support of a square class `s` of `K`, and every prime of `B`
above `S` is unramified, then `(∏_{v ∈ S} N v) ^ [L : K]` is at most the height of the image of
`s` in `L`: the primes of `B` above `S` lie in its odd support, with norms multiplying to
`(∏_{v ∈ S} N v) ^ [L : K]`. -/
theorem prod_absNorm_pow_finrank_le_height_squareClassMap (s : SquareClassGroup K)
    {S : Finset (HeightOneSpectrum A)} (hS : ↑S ⊆ s.oddSupport A)
    (hram : ∀ w : HeightOneSpectrum B, w.under A ∈ S → w.asIdeal.ramificationIdx A = 1) :
    (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ finrank K L ≤
      height B ((algebraMap K L).squareClassMap s) := by
  classical
  have hW := HeightOneSpectrum.primesAbove_finite A B S.finite_toSet
  -- The primes above `S` lie in the odd support of the image of `s`.
  have hsub : hW.toFinset ⊆
      (((algebraMap K L).squareClassMap s).oddSupport_finite (R := B)).toFinset := by
    intro w hw
    rw [Set.Finite.mem_toFinset, HeightOneSpectrum.mem_primesAbove_iff] at hw
    rw [Set.Finite.mem_toFinset, oddSupport_squareClassMap (A := A)]
    exact ⟨hS hw, by rw [hram w hw]; exact odd_one⟩
  rw [height_eq_prod, IsFractionRing.finrank_eq A K B L]
  refine le_of_eq_of_le ?_ (Finset.prod_le_prod_of_subset_of_one_le hsub fun w _ _ ↦
    (NumberField.HeightOneSpectrum.one_lt_absNorm w).le)
  -- Group the primes above `S` by the prime of `A` below them.
  rw [← Finset.prod_pow, ← Finset.prod_fiberwise_of_maps_to (s := hW.toFinset) (t := S)
    (g := HeightOneSpectrum.under A) fun w hw ↦ by
      rwa [Set.Finite.mem_toFinset, HeightOneSpectrum.mem_primesAbove_iff] at hw]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have := Fintype.ofFinite {w : HeightOneSpectrum B // w.asIdeal.LiesOver v.asIdeal}
  have hmem (w : HeightOneSpectrum B) :
      w ∈ {w ∈ hW.toFinset | w.under A = v} ↔ w.asIdeal.LiesOver v.asIdeal := by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, HeightOneSpectrum.mem_primesAbove_iff,
      HeightOneSpectrum.under_eq_iff_liesOver]
    exact ⟨And.right, fun h ↦ ⟨HeightOneSpectrum.under_eq_iff_liesOver.mpr h ▸ hv, h⟩⟩
  rw [Finset.prod_subtype _ hmem,
    ← HeightOneSpectrum.finprod_absNorm_pow_ramificationIdx (B := B) v, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [hram w.val (by rw [HeightOneSpectrum.under_eq_iff_liesOver.mpr w.property]; exact hv),
    pow_one]

variable [Ring.HasFiniteQuotients A]

/-- **The height of the image of a square class under a finite extension.** Let `T` be a finite
set of primes of `A` outside which every prime of `B` is unramified. For every square class `s`
of `K`, `H_A(s) ^ [L : K] ≤ (∏_{v ∈ T} N v) ^ [L : K] · H_B(s_L)`, where `s_L` is the image of
`s` in `L`. -/
theorem height_pow_finrank_le_mul_height_squareClassMap (T : Finset (HeightOneSpectrum A))
    (hT : ∀ w : HeightOneSpectrum B, w.under A ∉ T → w.asIdeal.ramificationIdx A = 1)
    (s : SquareClassGroup K) :
    height A s ^ finrank K L ≤
      (∏ v ∈ T, Ideal.absNorm v.asIdeal) ^ finrank K L *
        height B ((algebraMap K L).squareClassMap s) := by
  classical
  set S := (s.oddSupport_finite (R := A)).toFinset
  -- Split the odd support of `s` into its primes in `T` and the unramified rest.
  have hT' : ∏ v ∈ S with v ∈ T, Ideal.absNorm v.asIdeal ≤ ∏ v ∈ T, Ideal.absNorm v.asIdeal :=
    Finset.prod_le_prod_of_subset_of_one_le (fun v hv ↦ (Finset.mem_filter.mp hv).2)
      fun v _ _ ↦ (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have hrest := prod_absNorm_pow_finrank_le_height_squareClassMap (L := L) (B := B) s
    (S := S.filter (· ∉ T)) (fun v hv ↦ by
      rw [Finset.coe_filter] at hv
      exact (Set.Finite.mem_toFinset _).mp hv.1)
    fun w hw ↦ hT w (Finset.mem_filter.mp hw).2
  rw [height_eq_prod, ← Finset.prod_filter_mul_prod_filter_not S (· ∈ T), mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hT' _) hrest

end SquareClassGroup

end TauCeti
