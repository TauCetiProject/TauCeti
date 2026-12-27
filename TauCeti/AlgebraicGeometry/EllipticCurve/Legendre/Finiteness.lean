/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
public import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Normalization
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
import TauCeti.NumberTheory.UnitEquation.TwoVariables
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Finitely many `j`-invariants with full rational two-torsion

Let `K` be a number field and `S` a finite set of finite places of `K`. There are only finitely
many `j`-invariants of elliptic curves over `K` with all their points of order two defined over
`K` and with `j`-invariant integral at every finite place outside `S`.

Such a curve is a change of variables of a scaled Legendre equation
`y² = x (x - d) (x - d l)`, and its `j`-invariant is the Legendre `j`-invariant
`256 (l² - l + 1)³ / (l² (1 - l)²)`. At a place `v` not above `2` where this is integral, the
parameters `l` and `1 - l` are `v`-adic units: the Legendre equation `y² = x (x - 1) (x - l)` is
`y² = x (x - 1) (x + B)` with `B = -l`, and integrality of its `j`-invariant makes `B` and `1 + B`
units (`WeierstrassCurve.exists_isUnit_of_isInteger_freyCurve_one_j`). So `l` and `1 - l` are
`S'`-units, where `S'` adds the places above `2` to `S`. As `l + (1 - l) = 1`, the two-variable
`S'`-unit equation (`TauCeti.NumberField.finite_setOf_unit_add_unit_eq_one`) leaves only finitely
many parameters `l`, hence finitely many `j`-invariants. This is the first step of Shafarevich's
proof that there are finitely many isomorphism classes of elliptic curves over `K` with good
reduction outside `S`.

## Main results

* `TauCeti.valuation_eq_one_of_isInteger_legendre_j`: away from `2`, a Legendre equation with
  integral `j`-invariant has parameters `l` and `1 - l` of valuation one.
* `TauCeti.finite_setOf_j_of_fullRationalTwo`: over a number field, finitely many `j`-invariants
  of curves with full rational two-torsion are integral outside a given finite set of places.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IX.6, proof of
  Theorem 6.1.
-/

public section

open scoped NumberField

namespace TauCeti

open WeierstrassCurve IsDedekindDomain

/-- **The parameters of a Legendre equation with integral `j`-invariant are units** at every
height-one prime `v` not containing `2`: if the `j`-invariant of `y² = x (x - 1) (x - l)` lies in
the localization at `v`, then `l` and `1 - l` have `v`-adic valuation one. -/
theorem valuation_eq_one_of_isInteger_legendre_j {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}
    (h2 : (2 : R) ∉ v.asIdeal) {l : K} [(legendre l).IsElliptic]
    (hj : IsLocalization.IsInteger (Localization.AtPrime v.asIdeal) (legendre l).j) :
    v.valuation K l = 1 ∧ v.valuation K (1 - l) = 1 := by
  have : (freyCurve 1 (-l)).IsElliptic := legendre_eq_freyCurve l ▸ ‹_›
  replace hj : IsLocalization.IsInteger (Localization.AtPrime v.asIdeal) (freyCurve 1 (-l)).j := by
    simpa only [legendre_eq_freyCurve] using hj
  have h2' : IsUnit (2 : Localization.AtPrime v.asIdeal) := by
    rw [← map_ofNat (algebraMap R (Localization.AtPrime v.asIdeal)) 2,
      IsLocalization.AtPrime.isUnit_to_map_iff _ v.asIdeal]
    exact h2
  obtain ⟨β, hβ, hβ1, hβl⟩ := exists_isUnit_of_isInteger_freyCurve_one_j _ h2' hj
  have hv := v.integers_valuation_of_isLocalizationAtPrime (Localization.AtPrime v.asIdeal) (K := K)
  have hl : l = -algebraMap _ K β := by rw [hβl, neg_neg]
  have hl1 : 1 - l = algebraMap _ K (1 + β) := by rw [hl, map_add, map_one, sub_neg_eq_add]
  rw [hl1, hl, Valuation.map_neg]
  exact ⟨hv.isUnit_iff_valuation_eq_one.mp hβ, hv.isUnit_iff_valuation_eq_one.mp hβ1⟩

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

/-- **Finitely many `j`-invariants with full rational two-torsion and bounded denominators.** Over
a number field `K`, given a finite set `S` of finite places, only finitely many `j`-invariants of
elliptic curves over `K` with full rational two-torsion are integral at every place outside `S`.
-/
theorem finite_setOf_j_of_fullRationalTwo {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    {j : K | ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), W.FullRationalTwo ∧ W.j = j ∧
      ∀ v ∉ S, IsLocalization.IsInteger (Localization.AtPrime v.asIdeal) j}.Finite := by
  -- enlarge `S` by the places above `2`
  set T := S ∪ {v : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∈ v.asIdeal}
  have hT : T.Finite := hS.union (finite_setOf_mem_asIdeal two_ne_zero)
  let f (p : Kˣ × Kˣ) : K := 256 * ((p.1 : K) ^ 2 - p.1 + 1) ^ 3 / ((p.1 : K) ^ 2 * (1 - p.1) ^ 2)
  refine ((NumberField.finite_setOf_unit_add_unit_eq_one hT.toFinset 1 1).image f).subset ?_
  rintro j ⟨W, _, hW, rfl, hj⟩
  obtain ⟨C, d, l, -, hl₀, hl₁, hC⟩ := exists_scaledLegendre_of_full_two_torsion W <| by
    rw [ker_nsmulAddMonoidHom_eq_torsionBy]
    exact_mod_cast (fullRationalTwo_def W).mp hW
  have : (scaledLegendre d l).IsElliptic := hC ▸ inferInstance
  have : (legendre l).IsElliptic := isElliptic_legendre_of_scaledLegendre d l ‹_›
  have hWj : W.j = (legendre l).j := by
    rw [← variableChange_j W C, ← scaledLegendre_j_eq_legendre_j d l]
    simp only [hC]
  have hl₁' : 1 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hl₁)
  -- at every place outside `T`, both `l` and `1 - l` are units
  have hunit (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ (hT.toFinset : Set _)) :
      v.valuation K l = 1 ∧ v.valuation K (1 - l) = 1 := by
    rw [Set.Finite.coe_toFinset, Set.mem_union, not_or, Set.mem_ofPred_eq] at hv
    exact valuation_eq_one_of_isInteger_legendre_j hv.2 (hWj ▸ hj v hv.1)
  refine ⟨(Units.mk0 l hl₀, Units.mk0 (1 - l) hl₁'),
    ⟨fun v hv ↦ (hunit v hv).1, fun v hv ↦ (hunit v hv).2, by simp⟩, ?_⟩
  simp only [f, Units.val_mk0, hWj, legendre_j]

end TauCeti
