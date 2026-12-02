/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.Irreducible
public import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing

/-!
# Newton polygons of Eisenstein polynomials over a discrete valuation ring

Let `R` be a discrete valuation ring and `w` a real additive valuation on an `R`-algebra `K`
that restricts to the normalised valuation `IsDiscreteValuationRing.addVal R` of `R`, so that
uniformisers of `R` have value `1`. For a field `K` with a rank-one discrete valuation whose ring
of integers is `R`, `Valuation.normalizedRealAddVal` is such a `w`
(`Valuation.Integers.normalizedRealAddVal_algebraMap_eq_map_addVal`).

A polynomial `f` over `R` that is Eisenstein at the maximal ideal in the sense of Mathlib's
`Polynomial.IsEisensteinAt` has, after mapping to `K`, a leading coefficient of value `0`, other
coefficients of value at least `1`, and, when its degree `d` is positive, a constant
coefficient of value exactly `1`, since it lies in the maximal ideal but not in its square. So its
Newton polygon is the segment from `(0, 1)` to `(d, 0)`: it has the single slope `-1 / d`, with
multiplicity `d`. When `K` is the fraction field of `R`, the valuation `w` takes integer values on
`K`, and `-1` is coprime to `d`, so the Newton polygon irreducibility criterion shows that `f` is
irreducible over `K`. This is the Eisenstein criterion over the fraction field, read through the
Newton polygon.

The degree must be positive for irreducibility: the constant `1` satisfies
`Polynomial.IsEisensteinAt` at the maximal ideal, vacuously below its degree, but it is a unit.

## Main results

* `Polynomial.IsEisensteinAt.newtonSlopes_map_eq_replicate`: an Eisenstein polynomial of degree
  `d` has the single Newton slope `-1 / d`, with multiplicity `d`.
* `Polynomial.IsEisensteinAt.irreducible_map`: an Eisenstein polynomial of positive degree is
  irreducible over the fraction field.

## References

* J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer, 1999, Chapter II,
  Proposition 6.3 and its corollary.
* K. S. Kedlaya, [*Newton polygons*](https://kskedlaya.org/18.787/newton-poly.pdf),
  MIT 18.787, fall 2007, §5. Kedlaya plots coefficient points at negative indices, so his
  slopes have the opposite sign.
-/

public section

open IsLocalRing

namespace Polynomial.IsEisensteinAt

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {f : R[X]}

section Ring

variable [Ring K] [Algebra R K] {w : AddValuation K (WithTop ℝ)}
  (hw : ∀ r : R, w (algebraMap R K r) = (IsDiscreteValuationRing.addVal R r).map ((↑) : ℕ → ℝ))
include hw

/-- The leading coefficient of an Eisenstein polynomial is a unit, so it maps to an element of
value `0`. -/
private theorem addValuation_algebraMap_leadingCoeff
    (hf : f.IsEisensteinAt (maximalIdeal R)) :
    w (algebraMap R K f.leadingCoeff) = 0 := by
  rw [hw, ENat.map_natCast_eq_zero, IsDiscreteValuationRing.addVal_eq_zero_iff]
  exact notMem_maximalIdeal.mp hf.leading

/-- Mapping an Eisenstein polynomial to `K` preserves its degree. -/
private theorem natDegree_map_eq (hf : f.IsEisensteinAt (maximalIdeal R)) :
    (f.map (algebraMap R K)).natDegree = f.natDegree :=
  natDegree_map_of_leadingCoeff_ne_zero _ fun h => by
    simpa [h] using addValuation_algebraMap_leadingCoeff hw hf

/-- The three valuation conditions of `Polynomial.newtonSlopes_eq_replicate_of_eisenstein` and
`Polynomial.irreducible_of_eisenstein`, for an Eisenstein polynomial of positive degree mapped to
`K`. -/
private theorem eisenstein_conditions_map (hf : f.IsEisensteinAt (maximalIdeal R))
    (hd : 0 < f.natDegree) :
    w (f.map (algebraMap R K)).leadingCoeff = 0 ∧ w ((f.map (algebraMap R K)).coeff 0) = 1 ∧
      ∀ n, 0 < n → n < (f.map (algebraMap R K)).natDegree →
        1 ≤ w ((f.map (algebraMap R K)).coeff n) := by
  rw [natDegree_map_eq hw hf]
  refine ⟨?_, ?_, fun n _ hn => ?_⟩
  · rw [leadingCoeff, natDegree_map_eq hw hf, coeff_map]
    exact addValuation_algebraMap_leadingCoeff hw hf
  · rw [coeff_map, hw, IsDiscreteValuationRing.addVal_uniformizer (hf.irreducible_coeff_zero hd),
      ENat.map_one, Nat.cast_one, WithTop.coe_one]
  · rw [coeff_map, hw]
    simpa using ENat.monotone_map_iff.mpr (Nat.mono_cast (α := ℝ)) (hf.one_le_addVal_coeff hn)

/-- **Newton polygons of Eisenstein polynomials.** Let `w` restrict to the normalised valuation of
the discrete valuation ring `R`. A polynomial of degree `d` over `R` that is Eisenstein at the
maximal ideal has, over `K`, the single Newton slope `-1 / d`, with multiplicity `d`: its Newton
polygon is the segment from `(0, 1)` to `(d, 0)`. In degree `0` both sides are empty. -/
theorem newtonSlopes_map_eq_replicate (hf : f.IsEisensteinAt (maximalIdeal R)) :
    (f.map (algebraMap R K)).newtonSlopes w =
      Multiset.replicate f.natDegree (-(f.natDegree : ℝ)⁻¹) := by
  rcases Nat.eq_zero_or_pos f.natDegree with hd | hd
  · rw [hd, Multiset.replicate_zero,
      eq_C_of_natDegree_eq_zero ((natDegree_map_eq hw hf).trans hd), newtonSlopes_C]
  obtain ⟨hlead, h0, hmem⟩ := eisenstein_conditions_map hw hf hd
  rw [newtonSlopes_eq_replicate_of_eisenstein hlead h0 hmem, natDegree_map_eq hw hf]

end Ring

section Field

variable [Field K] [Algebra R K] [IsFractionRing R K] {w : AddValuation K (WithTop ℝ)}
  (hw : ∀ r : R, w (algebraMap R K r) = (IsDiscreteValuationRing.addVal R r).map ((↑) : ℕ → ℝ))
include hw

/-- **Eisenstein criterion over the fraction field, through Newton polygons.** Let `w` restrict
to the normalised valuation of the discrete valuation ring `R`. A polynomial of positive degree
over `R` that is Eisenstein at the maximal ideal is irreducible over the fraction field `K`: its
Newton polygon is a single segment of slope `-1 / d`, and `w` takes integer values on `K`. Mathlib
reaches the same conclusion over `R` (`Polynomial.IsEisensteinAt.irreducible`), and over `K` with
Gauss's lemma. The degree hypothesis is needed: the constant `1` is Eisenstein at the maximal
ideal and a unit. -/
theorem irreducible_map (hf : f.IsEisensteinAt (maximalIdeal R)) (hd : 0 < f.natDegree) :
    Irreducible (f.map (algebraMap R K)) := by
  obtain ⟨hlead, h0, hmem⟩ := eisenstein_conditions_map hw hf hd
  refine irreducible_of_eisenstein (fun x hx => ?_) hlead h0 hmem
  -- Write `x = a / b`; then `w a = w x + w b`, where `w a` and `w b` are natural numbers.
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : algebraMap R K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
    (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr ha0)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (nonZeroDivisors.ne_zero hb))
  have hsum : w (algebraMap R K a) = w (algebraMap R K a / algebraMap R K b) +
      w (algebraMap R K b) := by
    rw [← AddValuation.map_mul, div_mul_cancel₀ _ hb0]
  rw [hw, hw, ← hm, ← hk, ENat.map_natCast, ENat.map_natCast] at hsum
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp
    (w.ne_top_iff.mpr hx : w (algebraMap R K a / algebraMap R K b) ≠ ⊤)
  rw [← ht, ← WithTop.coe_add, WithTop.coe_eq_coe] at hsum
  refine ⟨m - k, ?_⟩
  rw [← ht, WithTop.coe_eq_coe]
  push_cast
  linarith

end Field

end Polynomial.IsEisensteinAt
