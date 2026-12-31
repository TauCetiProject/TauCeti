/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Valuation
public import TauCeti.FieldTheory.Place.HeightOneSpectrum

import Mathlib.NumberTheory.RatFunc.Ostrowski

/-!
# Places of the rational function field

Let `k` be a field. This file describes the places of the rational function field `k(X)` that are
trivial on `k`, in the language of `TauCeti.Field.Place`. Besides the places of the height one
primes of `k[X]` (`IsDedekindDomain.HeightOneSpectrum.fieldPlace`), that is, of the monic
irreducible polynomials, there is the place at infinity `TauCeti.Field.Place.inftyPlace k`, the
place of Mathlib's valuation at infinity `RatFunc.inftyValuation`, at which a nonzero `f` has order
`-f.intDegree`.

**Ostrowski's theorem** for `k(X)` (`TauCeti.Field.Place.eq_inftyPlace_or_eq_fieldPlace`) says that
these are all the places trivial on `k`, and they are pairwise distinct; this is the bijection
`TauCeti.Field.Place.ratFuncPlaceEquiv`. Over a finite field every place of `k(X)` is trivial on
`k` (`TauCeti.Field.Place.isTrivialOn_of_finite`), and the classification covers all places of
`k(X)` (`TauCeti.Field.Place.ratFuncPlaceEquivOfFinite`). It is deduced from Mathlib's Ostrowski
theorem for valuations, `RatFunc.valuation_isEquiv_infty_or_adic`, applied to the valuation of a
representative: a place trivial on `k` is nonarchimedean, so its representatives are valuations.

The value of a polynomial `f` of positive degree at a place trivial on `k` is greater than `1`
exactly at the place at infinity and less than `1` exactly at the places of the primes containing
`f` (`TauCeti.Field.Place.rep_polynomial_ne_one_iff`). This is what evaluating a product formula
for `k(X)` at a polynomial uses, as evaluating one for `ℚ` at a prime uses
`TauCeti.Field.Place.rep_prime_ne_one_iff`.

## Main definitions

* `TauCeti.Field.Place.inftyPlace`: the place at infinity of `k(X)`.
* `TauCeti.Field.Place.ratFuncPlaceEquiv`: the places of `k(X)` trivial on `k`, indexed by the
  height one primes of `k[X]` and one extra point at infinity, and
  `TauCeti.Field.Place.ratFuncPlaceEquivOfFinite`: all places of `k(X)` for a finite field `k`.

## Main results

* `TauCeti.Field.Place.eq_inftyPlace_or_eq_fieldPlace`: Ostrowski's theorem for `k(X)`.
* `TauCeti.Field.Place.inftyPlace_ne_fieldPlace`: the place at infinity is not the place of a
  height one prime.
* `TauCeti.Field.Place.one_lt_rep_polynomial_iff` and
  `TauCeti.Field.Place.rep_polynomial_lt_one_iff`: where a polynomial is large and where it is
  small.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section I.2, Theorem 1.2.2.
* The theorem for valuations is `Mathlib/NumberTheory/RatFunc/Ostrowski.lean` (María Inés de
  Frutos-Fernández, Xavier Généreux).
-/

public section

noncomputable section

open IsDedekindDomain Polynomial
open scoped WithZero

namespace TauCeti.Field.Place

variable (k : Type*) [Field k]

/-! ### The place at infinity -/

/-- The **place at infinity** of the rational function field `k(X)`: the place of Mathlib's
valuation at infinity `RatFunc.inftyValuation`, at which a nonzero `f` has order `-f.intDegree`
(`TauCeti.Field.Place.ord_inftyPlace`). -/
def inftyPlace : Place (RatFunc k) :=
  letI := Classical.decEq (RatFunc k)
  (RatFunc.inftyValuation k).fieldPlace

/-- The place at infinity is the place of the valuation at infinity, for any decidable equality on
`k(X)`. -/
theorem inftyPlace_def [inst : DecidableEq (RatFunc k)] :
    inftyPlace k = (RatFunc.inftyValuation k).fieldPlace := by
  cases Subsingleton.elim inst (Classical.decEq (RatFunc k))
  exact (rfl)

/-- The place at infinity is nonarchimedean. -/
@[simp]
theorem not_isArchimedean_inftyPlace : ¬ (inftyPlace k).IsArchimedean := by
  classical
  rw [inftyPlace_def]
  exact Valuation.not_isArchimedean_fieldPlace _

/-- The place at infinity is discrete. -/
@[simp]
theorem isDiscrete_inftyPlace : (inftyPlace k).IsDiscrete := by
  classical
  rw [inftyPlace_def]
  exact Valuation.isDiscrete_fieldPlace _

/-- The normalized valuation of the place at infinity is the valuation at infinity. -/
theorem valuation_inftyPlace [DecidableEq (RatFunc k)] :
    (inftyPlace k).valuation (isDiscrete_inftyPlace k) = RatFunc.inftyValuation k := by
  have hsurj : Function.Surjective (RatFunc.inftyValuation k) := fun γ ↦ by
    rcases eq_or_ne γ 0 with rfl | hγ
    · exact ⟨0, map_zero _⟩
    · exact ⟨RatFunc.X ^ WithZero.log γ, by
        rw [RatFunc.inftyValuation.X_zpow, WithZero.exp_log hγ]⟩
  simp_rw [inftyPlace_def]
  exact Valuation.valuation_fieldPlace _ hsurj

/-- The order of a nonzero rational function at the place at infinity is minus its degree. -/
theorem ord_inftyPlace (f : (RatFunc k)ˣ) :
    (inftyPlace k).ord (isDiscrete_inftyPlace k) f = -(f : RatFunc k).intDegree := by
  classical
  rw [ord_def, valuation_inftyPlace, Valuation.ord_def, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_ne_zero (F := k) f.ne_zero, WithZero.log_exp]

variable {k}

/-- The place at infinity compares two rational functions as the valuation at infinity does. -/
@[simp]
theorem rep_inftyPlace_le_iff [DecidableEq (RatFunc k)] {f g : RatFunc k} :
    (inftyPlace k).rep f ≤ (inftyPlace k).rep g ↔
      RatFunc.inftyValuation k f ≤ RatFunc.inftyValuation k g := by
  simp_rw [inftyPlace_def]
  exact Valuation.rep_fieldPlace_le_iff _

/-- The place at infinity compares two rational functions strictly as the valuation at infinity
does. -/
@[simp]
theorem rep_inftyPlace_lt_iff [DecidableEq (RatFunc k)] {f g : RatFunc k} :
    (inftyPlace k).rep f < (inftyPlace k).rep g ↔
      RatFunc.inftyValuation k f < RatFunc.inftyValuation k g := by
  simp_rw [inftyPlace_def]
  exact Valuation.rep_fieldPlace_lt_iff _

/-- At the place at infinity a polynomial of positive degree has value greater than `1`. -/
theorem one_lt_rep_inftyPlace_polynomial {f : k[X]} (hf : 0 < f.natDegree) :
    1 < (inftyPlace k).rep (algebraMap k[X] (RatFunc k) f) := by
  classical
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hf
  rw [← (inftyPlace k).rep.map_one, rep_inftyPlace_lt_iff, map_one, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial k hf0, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  exact_mod_cast hf

/-- At the place at infinity a nonzero polynomial has value at least `1`. -/
theorem one_le_rep_inftyPlace_polynomial {f : k[X]} (hf : f ≠ 0) :
    1 ≤ (inftyPlace k).rep (algebraMap k[X] (RatFunc k) f) := by
  classical
  rw [← (inftyPlace k).rep.map_one, rep_inftyPlace_le_iff, map_one, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial k hf, ← WithZero.exp_zero, WithZero.exp_le_exp]
  exact_mod_cast f.natDegree.zero_le

variable (k)

/-- The place at infinity is trivial on `k`. -/
theorem isTrivialOn_inftyPlace : (inftyPlace k).IsTrivialOn k := by
  classical
  refine isTrivialOn_iff_forall_le_one.2 fun c ↦ ?_
  rw [← (inftyPlace k).rep.map_one, rep_inftyPlace_le_iff, map_one]
  exact Valuation.IsTrivialOn.valuation_algebraMap_le_one _ c

/-- The place at infinity is not the place of a height one prime of `k[X]`: the variable `X` has
value greater than `1` at the former and at most `1` at the latter. -/
theorem inftyPlace_ne_fieldPlace (p : HeightOneSpectrum k[X]) :
    inftyPlace k ≠ p.fieldPlace (RatFunc k) := fun h ↦ by
  have hX := one_lt_rep_inftyPlace_polynomial (k := k) (f := X) (by simp)
  rw [h] at hX
  exact hX.not_ge (p.rep_fieldPlace_algebraMap_le_one (RatFunc k) X)

/-- The place of a height one prime of `k[X]` is not the place at infinity. -/
theorem fieldPlace_ne_inftyPlace (p : HeightOneSpectrum k[X]) :
    p.fieldPlace (RatFunc k) ≠ inftyPlace k :=
  (inftyPlace_ne_fieldPlace k p).symm

/-! ### Ostrowski's theorem -/

variable {k}

/-- **Ostrowski's theorem** for the rational function field: a place of `k(X)` trivial on `k` is
the place at infinity or the place of a height one prime of `k[X]`. The prime is unique
(`IsDedekindDomain.HeightOneSpectrum.fieldPlace_injective`), and the two cases exclude each other
(`TauCeti.Field.Place.inftyPlace_ne_fieldPlace`). -/
theorem eq_inftyPlace_or_eq_fieldPlace {v : Place (RatFunc k)} (hv : v.IsTrivialOn k) :
    v = inftyPlace k ∨ ∃ p : HeightOneSpectrum k[X], v = p.fieldPlace (RatFunc k) := by
  classical
  have hna := hv.not_isArchimedean
  -- The representative of `v` is nonarchimedean, so it is a valuation `u` trivial on `k` and
  -- nontrivial, to which Mathlib's Ostrowski theorem for valuations applies.
  let u := v.rep.toValuation (not_not.1 (isArchimedean_iff.not.1 hna))
  have hu (f : RatFunc k) : (u f : ℝ) = v.rep f := AbsoluteValue.coe_toValuation_apply _ f
  have : u.IsTrivialOn k :=
    ⟨fun c hc ↦ NNReal.eq <| by rw [hu, NNReal.coe_one, isTrivialOn_def.1 hv c hc]⟩
  have : u.IsNontrivial := by
    obtain ⟨f, hf0, hf1⟩ := v.isNontrivial_rep
    exact ⟨f, fun h ↦ hf0 (v.rep.eq_zero.1 (by rw [← hu, h, NNReal.coe_zero])),
      fun h ↦ hf1 (by rw [← hu, h, NNReal.coe_one])⟩
  -- A valuation equivalent to `u` with values in `ℤᵐ⁰` has `v` as its place.
  have key (w : Valuation (RatFunc k) ℤᵐ⁰) [w.IsNontrivial] (h : u.IsEquiv w) :
      v = w.fieldPlace := by
    rw [eq_fieldPlace_iff hna, ← (Valuation.isEquiv_iff_valuationSubring _ _).1 h,
      AbsoluteValue.valuationSubring_toValuation]
    ext f
    rw [mem_valuationSubring_iff, AbsoluteValue.mem_valuationSubring_iff]
  rcases lt_or_ge 1 (u RatFunc.X) with hlt | hle
  · exact .inl ((key _ (RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X hlt)).trans
      (inftyPlace_def k).symm)
  · obtain ⟨p, hp⟩ := RatFunc.valuation_isEquiv_adic_of_valuation_X_le_one hle
    exact .inr ⟨p, (key _ hp).trans (p.fieldPlace_def _).symm⟩

/-- A polynomial of positive degree has value greater than `1` at a place of `k(X)` trivial on `k`
exactly when the place is the place at infinity. -/
theorem one_lt_rep_polynomial_iff {v : Place (RatFunc k)} (hv : v.IsTrivialOn k) {f : k[X]}
    (hf : 0 < f.natDegree) :
    1 < v.rep (algebraMap k[X] (RatFunc k) f) ↔ v = inftyPlace k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ one_lt_rep_inftyPlace_polynomial hf⟩
  rcases eq_inftyPlace_or_eq_fieldPlace hv with rfl | ⟨p, rfl⟩
  · rfl
  · exact absurd h (p.rep_fieldPlace_algebraMap_le_one (RatFunc k) f).not_gt

/-- A nonzero polynomial `f` has value less than `1` at a place of `k(X)` trivial on `k` exactly
when the place is the place of a height one prime of `k[X]` containing `f`. -/
theorem rep_polynomial_lt_one_iff {v : Place (RatFunc k)} (hv : v.IsTrivialOn k) {f : k[X]}
    (hf : f ≠ 0) :
    v.rep (algebraMap k[X] (RatFunc k) f) < 1 ↔
      ∃ p : HeightOneSpectrum k[X], v = p.fieldPlace (RatFunc k) ∧ f ∈ p.asIdeal := by
  rcases eq_inftyPlace_or_eq_fieldPlace hv with rfl | ⟨q, rfl⟩
  · simp only [(one_le_rep_inftyPlace_polynomial hf).not_gt, false_iff, not_exists, not_and]
    exact fun p h ↦ absurd h (inftyPlace_ne_fieldPlace k p)
  · simp

/-- **The places at which a polynomial is not a unit.** A polynomial `f` of positive degree has
value different from `1` at a place of `k(X)` trivial on `k` exactly when the place is the place at
infinity or the place of a height one prime of `k[X]` containing `f`. -/
theorem rep_polynomial_ne_one_iff {v : Place (RatFunc k)} (hv : v.IsTrivialOn k) {f : k[X]}
    (hf : 0 < f.natDegree) :
    v.rep (algebraMap k[X] (RatFunc k) f) ≠ 1 ↔
      v = inftyPlace k ∨
        ∃ p : HeightOneSpectrum k[X], v = p.fieldPlace (RatFunc k) ∧ f ∈ p.asIdeal := by
  rw [ne_iff_lt_or_gt, rep_polynomial_lt_one_iff hv (ne_zero_of_natDegree_gt hf),
    one_lt_rep_polynomial_iff hv hf, or_comm]

/-! ### The classification as a bijection -/

variable (k)

/-- **The places of `k(X)` trivial on `k`**, indexed by the height one primes of `k[X]` and one
extra point at infinity: `none` goes to the place at infinity and a prime to its place. -/
def ratFuncPlaceEquiv :
    Option (HeightOneSpectrum k[X]) ≃ {v : Place (RatFunc k) // v.IsTrivialOn k} :=
  Equiv.ofBijective
    (fun o ↦ o.elim ⟨inftyPlace k, isTrivialOn_inftyPlace k⟩
      fun p ↦ ⟨p.fieldPlace (RatFunc k), p.isTrivialOn_fieldPlace (RatFunc k) k⟩) <| by
    constructor
    · rintro (_ | p) (_ | q) h <;>
        simp only [Option.elim_none, Option.elim_some, Subtype.mk.injEq,
          HeightOneSpectrum.fieldPlace_inj] at h
      · rfl
      · exact absurd h (inftyPlace_ne_fieldPlace k q)
      · exact absurd h (fieldPlace_ne_inftyPlace k p)
      · rw [h]
    · rintro ⟨v, hv⟩
      rcases eq_inftyPlace_or_eq_fieldPlace hv with rfl | ⟨p, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some p, rfl⟩

@[simp]
theorem coe_ratFuncPlaceEquiv_none :
    (ratFuncPlaceEquiv k none : Place (RatFunc k)) = inftyPlace k :=
  (rfl)

@[simp]
theorem coe_ratFuncPlaceEquiv_some (p : HeightOneSpectrum k[X]) :
    (ratFuncPlaceEquiv k (some p) : Place (RatFunc k)) = p.fieldPlace (RatFunc k) :=
  (rfl)

/-- **The places of `k(X)` for a finite field `k`**, indexed by the height one primes of `k[X]` and
one extra point at infinity: over a finite field every place is trivial on `k`. -/
def ratFuncPlaceEquivOfFinite [Finite k] : Option (HeightOneSpectrum k[X]) ≃ Place (RatFunc k) :=
  (ratFuncPlaceEquiv k).trans (Equiv.subtypeUnivEquiv (isTrivialOn_of_finite ·))

@[simp]
theorem ratFuncPlaceEquivOfFinite_none [Finite k] :
    ratFuncPlaceEquivOfFinite k none = inftyPlace k :=
  (rfl)

@[simp]
theorem ratFuncPlaceEquivOfFinite_some [Finite k] (p : HeightOneSpectrum k[X]) :
    ratFuncPlaceEquivOfFinite k (some p) = p.fieldPlace (RatFunc k) :=
  (rfl)

end TauCeti.Field.Place
