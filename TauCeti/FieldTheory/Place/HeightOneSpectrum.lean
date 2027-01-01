/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Place.Discrete
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

import Mathlib.Analysis.Normed.Field.Ultra
import TauCeti.RingTheory.DedekindDomain.Prufer

/-!
# The places of the height one primes of a Dedekind domain

Let `A` be a Dedekind domain with fraction field `K`. Every height one prime `v` of `A` gives a
place of `K`, the class of the `v`-adic absolute values `b ^ (-ord_v)`: the base `b > 1` changes
the absolute value by a positive power and so does not change the place. This file defines the
resulting map `IsDedekindDomain.HeightOneSpectrum.fieldPlace` from the height one primes of `A`
to `TauCeti.Field.Place K` and determines its image.

The map is injective, and a place `w` of `K` is the place of a height one prime of `A` exactly
when its absolute values are at most `1` on `A`
(`IsDedekindDomain.HeightOneSpectrum.range_fieldPlace`). Such a place is nonarchimedean, because
its absolute values are bounded on the natural numbers, and the condition says that its valuation
ring contains `A`. So the height one primes of `A` are the nonarchimedean places of `K` whose
valuation ring contains `A`; the other places of `K`, for instance the archimedean ones of a
number field or the place at infinity of `k(t)` for `A = k[t]`, are not seen by `A`.

The place of `v` is discrete, its valuation ring is the valuation ring of the `v`-adic valuation,
that is, the localization of `A` at `v`, and its normalized valuation and order are the `v`-adic
valuation and its order.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.fieldPlace`: the place of the fraction field attached to a
  height one prime.

## Main results

* `TauCeti.Field.Place.mk_adicAbv`: the place of a height one prime is the place of its adic
  absolute value to any base.
* `IsDedekindDomain.HeightOneSpectrum.valuation_fieldPlace` and
  `IsDedekindDomain.HeightOneSpectrum.ord_fieldPlace`: the normalized valuation and the order of
  the place of `v` are the `v`-adic valuation and its order.
* `IsDedekindDomain.HeightOneSpectrum.rep_fieldPlace_algebraMap_lt_one_iff`: the elements of `A`
  at which the place of `v` is less than `1` are those of `v`.
* `IsDedekindDomain.HeightOneSpectrum.fieldPlace_injective`: distinct height one primes give
  distinct places.
* `IsDedekindDomain.HeightOneSpectrum.isTrivialOn_fieldPlace`: when `A` is an algebra over a
  field `k`, the place of a height one prime is trivial on `k`.
* `IsDedekindDomain.HeightOneSpectrum.range_fieldPlace`: the places of height one primes of `A` are
  the places that are at most `1` on `A`.

## References

* J. W. S. Cassels, *Global fields*, in J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number
  Theory*, Academic Press, 1967, Chapter II, §§1 to 4.
-/

public section

open TauCeti.Field
open scoped NNReal WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K]
  [IsFractionRing A K] (v : HeightOneSpectrum A)

/-- The **place of a height one prime** `v` of a Dedekind domain with fraction field `K`: the
place of `K` defined by the `v`-adic valuation, equivalently by the `v`-adic absolute value
`b ^ (-ord_v)` to any base `b > 1` (`TauCeti.Field.Place.mk_adicAbv`). -/
noncomputable def fieldPlace : Place K :=
  (v.valuation K).fieldPlace

/-- The place of a height one prime is the place of its adic valuation. -/
theorem fieldPlace_def : v.fieldPlace K = (v.valuation K).fieldPlace :=
  (rfl)

/-- The place of a height one prime is nonarchimedean. -/
@[simp]
theorem not_isArchimedean_fieldPlace : ¬ (v.fieldPlace K).IsArchimedean :=
  (v.valuation K).not_isArchimedean_fieldPlace

/-- The place of a height one prime is discrete. -/
@[simp]
theorem isDiscrete_fieldPlace : (v.fieldPlace K).IsDiscrete :=
  (v.valuation K).isDiscrete_fieldPlace

/-- The valuation ring of the place of a height one prime `v` is the valuation ring of the
`v`-adic valuation. -/
@[simp]
theorem valuationSubring_fieldPlace :
    (v.fieldPlace K).valuationSubring (v.not_isArchimedean_fieldPlace K) =
      (v.valuation K).valuationSubring :=
  (v.valuation K).valuationSubring_fieldPlace

/-- The normalized valuation of the place of a height one prime `v` is the `v`-adic valuation. -/
@[simp]
theorem valuation_fieldPlace :
    (v.fieldPlace K).valuation (v.isDiscrete_fieldPlace K) = v.valuation K :=
  (v.valuation K).valuation_fieldPlace (v.valuation_surjective K)

/-- The order at the place of a height one prime `v` is the order of the `v`-adic valuation. -/
theorem ord_fieldPlace (x : Kˣ) :
    (v.fieldPlace K).ord (v.isDiscrete_fieldPlace K) x = (v.valuation K).ord (x : K) :=
  (v.valuation K).ord_fieldPlace (v.valuation_surjective K) x

variable {K} in
/-- The place of a height one prime `v` compares two elements as the `v`-adic valuation does. -/
@[simp]
theorem rep_fieldPlace_le_iff {x y : K} :
    (v.fieldPlace K).rep x ≤ (v.fieldPlace K).rep y ↔ v.valuation K x ≤ v.valuation K y :=
  (v.valuation K).rep_fieldPlace_le_iff

variable {K} in
/-- The place of a height one prime `v` compares two elements strictly as the `v`-adic valuation
does. -/
@[simp]
theorem rep_fieldPlace_lt_iff {x y : K} :
    (v.fieldPlace K).rep x < (v.fieldPlace K).rep y ↔ v.valuation K x < v.valuation K y :=
  (v.valuation K).rep_fieldPlace_lt_iff

variable {K} in
/-- The place of a height one prime `v` is at most `1` exactly where the `v`-adic valuation is. -/
@[simp]
theorem rep_fieldPlace_le_one_iff {x : K} :
    (v.fieldPlace K).rep x ≤ 1 ↔ v.valuation K x ≤ 1 :=
  (v.valuation K).rep_fieldPlace_le_one_iff

variable {K} in
/-- The place of a height one prime `v` is less than `1` exactly where the `v`-adic valuation
is. -/
@[simp]
theorem rep_fieldPlace_lt_one_iff {x : K} :
    (v.fieldPlace K).rep x < 1 ↔ v.valuation K x < 1 :=
  (v.valuation K).rep_fieldPlace_lt_one_iff

-- High `simp` priority: this is tried before `rep_fieldPlace_le_one_iff`, which would only restate
-- the goal in terms of the `v`-adic valuation.
/-- The place of a height one prime of `A` is at most `1` on `A`. -/
@[simp high]
theorem rep_fieldPlace_algebraMap_le_one (a : A) : (v.fieldPlace K).rep (algebraMap A K a) ≤ 1 :=
  (v.valuation K).rep_fieldPlace_le_one_iff.mpr (v.valuation_le_one a)

-- High `simp` priority: this is tried before `rep_fieldPlace_lt_one_iff`, which would only restate
-- the left-hand side in terms of the `v`-adic valuation.
/-- The place of a height one prime `v` of `A` is less than `1` at exactly those elements of `A`
that lie in `v`. -/
@[simp high]
theorem rep_fieldPlace_algebraMap_lt_one_iff {a : A} :
    (v.fieldPlace K).rep (algebraMap A K a) < 1 ↔ a ∈ v.asIdeal :=
  (v.valuation K).rep_fieldPlace_lt_one_iff.trans (v.valuation_lt_one_iff_mem a)

/-- If `A` is an algebra over a field `k`, the place of a height one prime of `A` is trivial on
`k`. -/
theorem isTrivialOn_fieldPlace (k : Type*) [Field k] [Algebra k A] [Algebra k K]
    [IsScalarTower k A K] : (v.fieldPlace K).IsTrivialOn k :=
  Place.isTrivialOn_iff_forall_le_one.2 fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k A K]
    exact v.rep_fieldPlace_algebraMap_le_one K _

/-- Distinct height one primes of a Dedekind domain give distinct places of its fraction field. -/
theorem fieldPlace_injective :
    Function.Injective (fieldPlace K : HeightOneSpectrum A → Place K) := fun _ _ h ↦
  eq_of_valuation_isEquiv_valuation (Valuation.fieldPlace_eq_fieldPlace_iff.mp h)

/-- Two height one primes give the same place if and only if they are equal. -/
@[simp]
theorem fieldPlace_inj {v w : HeightOneSpectrum A} : v.fieldPlace K = w.fieldPlace K ↔ v = w :=
  (fieldPlace_injective K).eq_iff

/-- **The places of the height one primes of a Dedekind domain `A`** are the places of its
fraction field whose absolute values are at most `1` on `A`. Such a place is nonarchimedean, and
the condition says that its valuation ring contains `A`. -/
theorem range_fieldPlace :
    Set.range (fieldPlace K : HeightOneSpectrum A → Place K) =
      {w | ∀ a : A, w.rep (algebraMap A K a) ≤ 1} := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨v, rfl⟩ a
    exact v.rep_fieldPlace_algebraMap_le_one K a
  · -- The place is bounded on the natural numbers, so it has a valuation ring, which contains `A`.
    have hna : ¬ w.IsArchimedean := Place.isArchimedean_iff.not.mpr <| not_not.mpr <|
      AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one.mpr fun n ↦ by
        simpa using hw (n : A)
    obtain ⟨v, hv, -⟩ := ValuationSubring.existsUnique_heightOneSpectrum_valuationSubring_eq
      (Place.valuationSubring_ne_top hna) fun a ↦ (Place.mem_valuationSubring_iff hna).mpr (hw a)
    exact ⟨v, Place.eq_of_valuationSubring_eq _ hna ((v.valuationSubring_fieldPlace K).trans hv)⟩

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.Field.Place

open IsDedekindDomain

variable {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K]
  [IsFractionRing A K] (v : HeightOneSpectrum A)

/-- The place of the `v`-adic absolute value `b ^ (-ord_v)`, to any base `b > 1`, is the place of
the height one prime `v`. -/
@[simp]
theorem mk_adicAbv {b : ℝ≥0} (hb : 1 < b) :
    mk (v.adicAbv hb) (v.isNontrivial_adicAbv hb) = v.fieldPlace K := by
  rw [v.fieldPlace_def K, Valuation.fieldPlace_def, mk_eq_mk]
  exact fun _ _ ↦
    (v.adicAbv_le_adicAbv_iff hb).trans (Valuation.toRealAbsoluteValue_le_iff _).symm

end TauCeti.Field.Place
