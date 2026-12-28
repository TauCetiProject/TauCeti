/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GoodPrimes
public import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.PadicVal.Rat

/-!
# Legendre parameters at primes of good reduction

Let `p` be an odd prime and `l ∈ ℚ` with `l ≠ 0, 1`, and write `a = v_p(l)` and `b = v_p(1 - l)`.
The Legendre equation `y² = x (x - 1) (x - l)` has `j`-invariant
`256 (l² - l + 1)³ / (l² (1 - l)²)`, and `256 = 2⁸` is a `p`-adic unit. Since `l + (1 - l) = 1`,
at most one of `a` and `b` is nonzero unless both are negative and equal, and reading the
numerator in each case gives:

* if `a < 0`, then `b = a` and `v_p(j) = 2a`;
* if `a > 0`, then `b = 0` and `v_p(j) = -2a`;
* if `b > 0`, then `a = 0` and `v_p(j) = -2b`.

So `j` is `p`-integral exactly when `l` and `1 - l` are `p`-adic units. At `p = 2` this fails:
`l = 2` has integral `j = 1728` but `v_2(l) = 1`.

A minimal equation with good reduction has integral `j`-invariant, and `j` is invariant under
changes of variables and under the quadratic twist relating the scaled Legendre equation
`y² = x (x - d) (x - d l)` to the Legendre equation. Hence if a rational elliptic curve with good
reduction at an odd prime `p` is carried by a change of variables to a scaled Legendre equation,
its parameter `l` and `1 - l` are `p`-adic units. Semistability is not needed, and the conclusion
holds for every scale `d` and every ordering of the roots. It concerns `l` only: the scaled
equation itself need not have good reduction, since a twist by a ramified `d` does not. The prime
`2` is excluded here too: `y² = x (x - 1) (x + 9/16)` has good reduction at `2`, being isomorphic
over `ℚ` to `y² + xy + y = x³ + x² - 10x - 10` of conductor `15`, while `v_2(-9/16) = -4`.

Conversely, over any discrete valuation ring `R` in which `2` is a unit, the Legendre equation
with a parameter `m ∈ R` has good reduction exactly when `m` and `m - 1` are units, and its
reduction is the Legendre equation with the residue of `m` as parameter. Over `ℚ_p` this says
that unit parameters make the Legendre equation itself minimal with good reduction.

## Main results

* `TauCeti.padicValRat_legendre_j`: the `p`-adic valuation of the Legendre `j`-invariant at an odd
  prime, with `padicValRat_legendre_j_of_neg`, `padicValRat_legendre_j_of_pos` and
  `padicValRat_legendre_j_of_one_sub_pos` for the three ways the parameters can fail to be units.
* `TauCeti.padicValRat_legendre_j_nonneg_iff`: the Legendre `j`-invariant is `p`-integral at an odd
  prime exactly when `l` and `1 - l` are `p`-adic units.
* `TauCeti.valuation_eq_one_of_isInteger_legendre_j`: over the fraction field of any Dedekind
  domain, at a height-one prime not containing `2`, a Legendre equation with integral `j`-invariant
  has parameters `l` and `1 - l` of valuation one.
* `TauCeti.legendre_units_of_good_reduction`: a rational curve with good reduction at an odd prime
  `p`, carried by a change of variables to `y² = x (x - d) (x - d l)`, has `v_p(l) = 0` and
  `v_p(1 - l) = 0`.
* `TauCeti.hasGoodReduction_baseChange_legendre_iff` and `TauCeti.reduction_baseChange_legendre`:
  over a discrete valuation ring, good reduction and reduction of a Legendre equation with
  integral parameter.
* `TauCeti.hasGoodReduction_baseChange_padic_legendre`,
  `TauCeti.exists_reduction_baseChange_padic_legendre_eq` and
  `TauCeti.hasGoodReductionAt_legendre_iff`: at an odd prime, a rational Legendre equation with
  unit parameters is minimal with good reduction, its reduction is the Legendre equation whose
  parameter is the residue of `l`, neither `0` nor `1`, and the Legendre curve has good reduction
  exactly when its parameters are units.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1.7 for the
  `j`-invariant of the Legendre form, VII.5.5.
* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. 191 (2020), 355–392, Lemma 6.2(i) and the proof of Lemma 6.4.
-/

public section

namespace TauCeti

open WeierstrassCurve IsDedekindDomain

/-! ### The `p`-adic valuation of the Legendre `j`-invariant -/

section Valuation

variable {p : ℕ} [Fact p.Prime] {l : ℚ}

/-- The parameters of an elliptic rational Legendre equation are `l ≠ 0` and `1 - l ≠ 0`. -/
private theorem ne_zero_and_one_sub_ne_zero [(legendre l).IsElliptic] : l ≠ 0 ∧ 1 - l ≠ 0 := by
  obtain ⟨hl₀, hl₁⟩ := (isElliptic_legendre_iff_ne_zero l two_ne_zero).mp ‹_›
  exact ⟨hl₀, sub_ne_zero.mpr (Ne.symm hl₁)⟩

/-- **The `p`-adic valuation of the Legendre `j`-invariant** at an odd prime `p`: since
`j = 256 (l² - l + 1)³ / (l² (1 - l)²)` and `256 = 2⁸` is prime to `p`,
`v_p(j) = 3 v_p(l² - l + 1) - 2 v_p(l) - 2 v_p(1 - l)`. -/
theorem padicValRat_legendre_j [(legendre l).IsElliptic] (hp : p ≠ 2) :
    padicValRat p (legendre l).j =
      3 * padicValRat p (l ^ 2 - l + 1) - 2 * padicValRat p l - 2 * padicValRat p (1 - l) := by
  obtain ⟨hl₀, hl₁⟩ := ne_zero_and_one_sub_ne_zero (l := l)
  -- `l² - l + 1 = (l - 1/2)² + 3/4` is positive
  have hc : l ^ 2 - l + 1 ≠ 0 := by nlinarith [sq_nonneg (2 * l - 1)]
  have h2 : padicValRat p 2 = 0 := by
    simpa using padicValRat.prime_pow_eq_zero (p := p) Nat.prime_two hp 1
  have h256 : padicValRat p 256 = 0 := by
    rw [show (256 : ℚ) = 2 ^ 8 by norm_num, padicValRat.pow, h2, mul_zero]
  rw [legendre_j, padicValRat.div (by positivity) (by positivity),
    padicValRat.mul (by norm_num) (pow_ne_zero 3 hc),
    padicValRat.mul (pow_ne_zero 2 hl₀) (pow_ne_zero 2 hl₁), h256]
  simp only [padicValRat.pow]
  push_cast
  ring

/-- **A pole of the Legendre parameter is a pole of `j`**: at an odd prime, if `v_p(l) < 0`, then
`v_p(j) = 2 v_p(l)`. Here also `v_p(1 - l) = v_p(l)` (`padicValRat.eq_of_add_eq_one_of_neg`). -/
theorem padicValRat_legendre_j_of_neg [(legendre l).IsElliptic] (hp : p ≠ 2)
    (hl : padicValRat p l < 0) : padicValRat p (legendre l).j = 2 * padicValRat p l := by
  obtain ⟨hl₀, hl₁⟩ := ne_zero_and_one_sub_ne_zero (l := l)
  have hb : padicValRat p (1 - l) = padicValRat p l :=
    padicValRat.eq_of_add_eq_one_of_neg (add_sub_cancel l 1) hl
  -- in `l² - l + 1 = l² + (1 - l)`, the term `l²` has the strictly smaller valuation `2 v_p(l)`
  have hc : padicValRat p (l ^ 2 - l + 1) = 2 * padicValRat p l := by
    have h := padicValRat.add_eq_of_lt (p := p) (q := l ^ 2) (r := 1 - l)
      (by nlinarith [sq_nonneg (2 * l - 1)]) (pow_ne_zero 2 hl₀) hl₁
      (by rw [padicValRat.pow, hb]; push_cast; linarith)
    rw [show l ^ 2 + (1 - l) = l ^ 2 - l + 1 by ring, padicValRat.pow] at h
    exact_mod_cast h
  rw [padicValRat_legendre_j hp, hb, hc]
  ring

/-- **A zero of the Legendre parameter is a pole of `j`**: at an odd prime, if `v_p(l) > 0`, then
`v_p(j) = -2 v_p(l)`. Here also `v_p(1 - l) = 0` (`padicValRat.eq_zero_of_add_eq_one_of_pos`). -/
theorem padicValRat_legendre_j_of_pos [(legendre l).IsElliptic] (hp : p ≠ 2)
    (hl : 0 < padicValRat p l) : padicValRat p (legendre l).j = -2 * padicValRat p l := by
  obtain ⟨hl₀, hl₁⟩ := ne_zero_and_one_sub_ne_zero (l := l)
  have hb : padicValRat p (1 - l) = 0 :=
    padicValRat.eq_zero_of_add_eq_one_of_pos (add_sub_cancel l 1) hl
  -- `l² - l + 1 = 1 - l (1 - l)`, and `l (1 - l)` has positive valuation
  have hc : padicValRat p (l ^ 2 - l + 1) = 0 :=
    padicValRat.eq_zero_of_add_eq_one_of_pos (x := l * (1 - l)) (by ring)
      (by rwa [padicValRat.mul hl₀ hl₁, hb, add_zero])
  rw [padicValRat_legendre_j hp, hb, hc]
  ring

/-- **A zero of `1 - l` is a pole of `j`**: at an odd prime, if `v_p(1 - l) > 0`, then
`v_p(j) = -2 v_p(1 - l)`. Here also `v_p(l) = 0` (`padicValRat.eq_zero_of_add_eq_one_of_pos`). -/
theorem padicValRat_legendre_j_of_one_sub_pos [(legendre l).IsElliptic] (hp : p ≠ 2)
    (hl : 0 < padicValRat p (1 - l)) :
    padicValRat p (legendre l).j = -2 * padicValRat p (1 - l) := by
  obtain ⟨hl₀, hl₁⟩ := ne_zero_and_one_sub_ne_zero (l := l)
  have ha : padicValRat p l = 0 :=
    padicValRat.eq_zero_of_add_eq_one_of_pos (sub_add_cancel 1 l) hl
  -- `l² - l + 1 = 1 - l (1 - l)`, and `l (1 - l)` has positive valuation
  have hc : padicValRat p (l ^ 2 - l + 1) = 0 :=
    padicValRat.eq_zero_of_add_eq_one_of_pos (x := l * (1 - l)) (by ring)
      (by rwa [padicValRat.mul hl₀ hl₁, ha, zero_add])
  rw [padicValRat_legendre_j hp, ha, hc]
  ring

/-- **The Legendre `j`-invariant is `p`-integral exactly when the parameters are `p`-adic units**,
at an odd prime `p`: `0 ≤ v_p(j)` if and only if `v_p(l) = 0` and `v_p(1 - l) = 0`. The prime `2`
is excluded: `l = 2` gives `j = 1728`, which is `2`-integral, although `v_2(2) = 1`. -/
theorem padicValRat_legendre_j_nonneg_iff [(legendre l).IsElliptic] (hp : p ≠ 2) :
    0 ≤ padicValRat p (legendre l).j ↔ padicValRat p l = 0 ∧ padicValRat p (1 - l) = 0 := by
  obtain ⟨hl₀, hl₁⟩ := ne_zero_and_one_sub_ne_zero (l := l)
  refine ⟨fun hj ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · rcases lt_trichotomy (padicValRat p l) 0 with ha | ha | ha
    · rw [padicValRat_legendre_j_of_neg hp ha] at hj
      omega
    · refine ⟨ha, le_antisymm ?_ ?_⟩
      · by_contra! hb
        rw [padicValRat_legendre_j_of_one_sub_pos hp hb] at hj
        omega
      · by_contra! hb
        have := padicValRat.eq_of_add_eq_one_of_neg (sub_add_cancel 1 l) hb
        omega
    · rw [padicValRat_legendre_j_of_pos hp ha] at hj
      omega
  · -- `l² - l + 1 = -(l (1 - l)) + 1` is a sum of two terms of valuation zero
    have hc : 0 ≤ padicValRat p (l ^ 2 - l + 1) := by
      have h := padicValRat.min_le_padicValRat_add (p := p) (q := -(l * (1 - l))) (r := 1)
        (by nlinarith [sq_nonneg (2 * l - 1)])
      rw [padicValRat.neg, padicValRat.mul hl₀ hl₁, ha, hb, padicValRat.one, add_zero, min_self,
        show -(l * (1 - l)) + 1 = l ^ 2 - l + 1 by ring] at h
      exact_mod_cast h
    rw [padicValRat_legendre_j hp, ha, hb]
    omega

end Valuation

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

/-! ### Legendre parameters at primes of good reduction -/

/-- **The Legendre parameters are units at a prime of good reduction** (Bennett–Siksek,
Lemma 6.2(i)). Let `E` be a rational curve carried by a change of variables `C` to the scaled
Legendre equation `y² = x (x - d) (x - d l)`. If `E` has good reduction at an odd prime `p`, then
`v_p(l) = 0` and `v_p(1 - l) = 0`. The conclusion does not depend on the scale `d`. -/
theorem legendre_units_of_good_reduction {E : WeierstrassCurve ℚ} {p : Nat.Primes}
    (hp : (p : ℕ) ≠ 2) {C : VariableChange ℚ} {d l : ℚ} (hC : C • E = scaledLegendre d l)
    (hgood : E.HasGoodReductionAt p) :
    padicValRat p l = 0 ∧ padicValRat p (1 - l) = 0 := by
  have := hgood.isElliptic
  have : (scaledLegendre d l).IsElliptic := hC ▸ inferInstance
  have := isElliptic_legendre_of_scaledLegendre d l ‹_›
  have hj : E.j = (legendre l).j := by
    have key (W : WeierstrassCurve ℚ) [W.IsElliptic] (hW : C • E = W) : E.j = W.j := by
      subst hW
      rw [variableChange_j]
    rw [key _ hC, scaledLegendre_j_eq_legendre_j]
  have h := (E.hasGoodReductionAt_iff.1 hgood).isInteger_j
  have hj' : (E.baseChange ℚ_[p]).j = (E.j : ℚ_[p]) := (map_j E _).trans (eq_ratCast _ _)
  rw [j_minimal, hj', PadicInt.isInteger_ratCast_iff, hj] at h
  exact (padicValRat_legendre_j_nonneg_iff hp).mp h

/-! ### Good reduction of the Legendre equation -/

section DiscreteValuationRing

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K] (m : R)

/-- **Good reduction of a Legendre equation with integral parameter**: over a discrete valuation
ring `R` with fraction field `K`, the equation `y² = x (x - 1) (x - m)` with `m ∈ R` has good
reduction exactly when `2`, `m` and `m - 1` are units of `R`. Such an equation is then minimal. -/
theorem hasGoodReduction_baseChange_legendre_iff :
    ((legendre m).baseChange K).HasGoodReduction R ↔ IsUnit (2 * m * (m - 1)) := by
  rw [hasGoodReduction_baseChange_iff_isUnit_algebraMap_Δ, Algebra.algebraMap_self,
    RingHom.id_apply, ← isElliptic_iff, isElliptic_legendre_iff]

/-- **The reduction of a Legendre equation with integral parameter** `m` is the Legendre equation
over the residue field whose parameter is the residue of `m`. -/
theorem reduction_baseChange_legendre [IsMinimal R ((legendre m).baseChange K)] :
    ((legendre m).baseChange K).reduction R = legendre (IsLocalRing.residue R m) := by
  rw [reduction, integralModel_baseChange_self, map_legendre]

end DiscreteValuationRing

section Padic

variable {p : Nat.Primes} {l : ℚ}

/-- At a prime `p`, a rational Legendre parameter `l ≠ 0, 1` with `v_p(l) = 0` and `v_p(1 - l) = 0`
is the image of a unit `m` of `ℤ_[p]` with `1 - m` a unit too. -/
private theorem exists_isUnit_legendre [(legendre l).IsElliptic] (ha : padicValRat p l = 0)
    (hb : padicValRat p (1 - l) = 0) :
    ∃ m : ℤ_[p], (m : ℚ_[p]) = l ∧ IsUnit m ∧ IsUnit (1 - m) ∧
      (legendre l).baseChange ℚ_[p] = (legendre m).baseChange ℚ_[p] := by
  obtain ⟨hl₀, hl₁⟩ := ne_zero_and_one_sub_ne_zero (l := l)
  -- a nonzero rational number of valuation zero has norm `1`, so it is a unit of `ℤ_[p]`
  have hn₀ : ‖(l : ℚ_[p])‖ = 1 := Padic.norm_ratCast_eq_one_iff.mpr ⟨hl₀, ha⟩
  have hn₁ : ‖((1 - l : ℚ) : ℚ_[p])‖ = 1 := Padic.norm_ratCast_eq_one_iff.mpr ⟨hl₁, hb⟩
  set m : ℤ_[p] := ↑(PadicInt.mkUnits hn₀)
  have hm : (m : ℚ_[p]) = l := PadicInt.mkUnits_eq hn₀
  have hm₁ : IsUnit (1 - m) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def]
    push_cast [hm] at hn₁ ⊢
    exact hn₁
  refine ⟨m, hm, (PadicInt.mkUnits hn₀).isUnit, hm₁, ?_⟩
  simp only [WeierstrassCurve.baseChange, map_legendre, PadicInt.algebraMap_apply, hm, eq_ratCast]

/-- **A Legendre equation with unit parameters has good reduction**: if `v_p(l) = 0` and
`v_p(1 - l) = 0`, the equation `y² = x (x - 1) (x - l)` over `ℚ_p` is integral with unit
discriminant `16 l² (1 - l)²`, so it is minimal with good reduction. No hypothesis `p ≠ 2` is
needed: at `p = 2` no `l` has `v_2(l) = v_2(1 - l) = 0`. -/
theorem hasGoodReduction_baseChange_padic_legendre [(legendre l).IsElliptic]
    (ha : padicValRat p l = 0) (hb : padicValRat p (1 - l) = 0) :
    ((legendre l).baseChange ℚ_[p]).HasGoodReduction ℤ_[p] := by
  obtain ⟨m, -, hm, hm₁, he⟩ := exists_isUnit_legendre ha hb
  have h2 : IsUnit (2 : ℤ_[p]) := by
    refine PadicInt.isUnit_two fun hp ↦ ?_
    -- modulo `p = 2`, the residues of `m` and `1 - m` cannot both be units
    let e : ℤ_[p] →+* ZMod 2 := (ZMod.ringEquivCongr hp).toRingHom.comp PadicInt.toZMod
    have key : ∀ x : ZMod 2, x ≠ 0 → 1 - x ≠ 0 → False := by decide
    exact key (e m) (hm.map e).ne_zero (by simpa using (hm₁.map e).ne_zero)
  rw [he, hasGoodReduction_baseChange_legendre_iff]
  exact (h2.mul hm).mul (by simpa using hm₁.neg)

/-- **The reduction of a Legendre equation with unit parameters** at a prime `p` is the Legendre
equation over the residue field whose parameter is the residue of `l`: `l` is the image of some
`m ∈ ℤ_[p]` with `m` and `1 - m` units, and the reduction has the residue of `m` as parameter,
which is therefore neither `0` nor `1`. -/
theorem exists_reduction_baseChange_padic_legendre_eq [(legendre l).IsElliptic]
    (ha : padicValRat p l = 0) (hb : padicValRat p (1 - l) = 0)
    [IsMinimal ℤ_[p] ((legendre l).baseChange ℚ_[p])] :
    ∃ m : ℤ_[p], (m : ℚ_[p]) = l ∧ IsUnit m ∧ IsUnit (1 - m) ∧
      ((legendre l).baseChange ℚ_[p]).reduction ℤ_[p] =
        legendre (IsLocalRing.residue ℤ_[p] m) := by
  obtain ⟨m, hml, hm, hm₁, he⟩ := exists_isUnit_legendre ha hb
  have : IsMinimal ℤ_[p] ((legendre m).baseChange ℚ_[p]) := he ▸ ‹_›
  refine ⟨m, hml, hm, hm₁, ?_⟩
  -- the reduction depends on the equation only, so transport along `he`
  have key (W : WeierstrassCurve ℚ_[p]) [IsMinimal ℤ_[p] W]
      (hW : W = (legendre m).baseChange ℚ_[p]) :
      W.reduction ℤ_[p] = legendre (IsLocalRing.residue ℤ_[p] m) := by
    subst hW
    exact reduction_baseChange_legendre ℤ_[p] m
  exact key _ he

/-- **A rational Legendre curve has good reduction at an odd prime `p` exactly when its parameters
are `p`-adic units**: `v_p(l) = 0` and `v_p(1 - l) = 0`. -/
theorem hasGoodReductionAt_legendre_iff [(legendre l).IsElliptic] (hp : (p : ℕ) ≠ 2) :
    (legendre l).HasGoodReductionAt p ↔ padicValRat p l = 0 ∧ padicValRat p (1 - l) = 0 := by
  refine ⟨fun h ↦ legendre_units_of_good_reduction hp (C := 1) (d := 1)
    (by rw [one_smul, scaledLegendre_one]) h, fun ⟨ha, hb⟩ ↦ ?_⟩
  rw [hasGoodReductionAt_iff]
  exact (hasGoodReduction_baseChange_padic_legendre ha hb).hasGoodReduction_minimal

end Padic

end TauCeti
