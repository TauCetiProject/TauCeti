/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Different
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Involution
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.WeierstrassGaps
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.XPowSubOne
import TauCeti.FieldTheory.RatFunc.Polynomial.Separated
-- Proof-only: an irreducible `Φ₅` forces `5 ≠ 0`, and the irreducible factors of `x⁵ - 1`.
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
-- Proof-only: the places in the support of the different of `y ^ 2 = u` are totally ramified.
import TauCeti.FieldTheory.FunctionField.Different.Radical
-- Proof-only: the count and the total weight of the Weierstrass points.
import TauCeti.FieldTheory.FunctionField.Differential.Weierstrass.Count
-- Proof-only: the rational place of an affine point off the branch locus.
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.RationalPoint
-- Proof-only: the place at infinity of `y ^ n = f(x)` for `n` prime to `deg f`.
import TauCeti.FieldTheory.FunctionField.Radical.Infinity

/-!
# The genus-two field `y² = x⁵ - 1`

Construct the quadratic field given by `y² = x⁵ - 1`. Its constants are exact in every
characteristic. In characteristic other than two and five, it has genus two,
and its different is the sum of the distinct zeros of `y` and its rational place at infinity,
with total degree six. Thus the
finite branch places contribute degree five whether or not the fifth roots of unity are
rational over the constants.

From here on the characteristic is other than two and five.
The Weierstrass gaps at a rational place are `{1, 3}` when the place ramifies over `k(x)` and
`{1, 2}` when it does not. The place at infinity is of the first kind, so it is a Weierstrass
place. An affine point `(a, b)` with `b ≠ 0`, such as `(0, i)` when `i² = -1` in `k`, gives a
rational place of the second kind. These are the two gap sequences possible in genus two.

So, in characteristic other than two and five, a rational place has Weierstrass weight
`1 = g (g - 1) / 2` when it ramifies over `k(x)`, and weight `0` otherwise. The rational
Weierstrass points are the place at infinity and the places over `x = a` for the fifth roots of
unity `a ∈ k`. Over an algebraically closed field of characteristic other than two and five, in
particular over `ℂ`, all places are rational: there are six Weierstrass points, each of weight
one, and the weights add up to `6 = g³ - g`.

When `k` contains a primitive fifth root of unity `ζ`, the places ramified over `k(x)`, which lie
over the zeros `x = ζⁱ` of `x⁵ - 1` and over infinity, are six rational places, all fixed by the
hyperelliptic involution `y ↦ -y`.
Since `6 = 2g + 2`, rigidity in genus two needs `2g + 3` fixed rational places. When instead
`Φ₅ = x⁴ + x³ + x² + x + 1` is irreducible over `k`, as over `ℚ`, only the branch places over
`x = 1` and infinity are rational, and the one over `Φ₅` has degree four.

## Main results

* `TauCeti.GenusTwo.genus_eq_two` and `TauCeti.GenusTwo.degree_different`: the genus is two and
  the different of `F / k(x)` has degree six.
* `TauCeti.GenusTwo.weierstrassGaps_eq_of_one_lt_ramificationIdx` and
  `TauCeti.GenusTwo.weierstrassGaps_eq_of_ramificationIdx_eq_one`: the gaps at a rational place
  are `{1, 3}` or `{1, 2}` according as it ramifies over `k(x)` or not.
* `TauCeti.GenusTwo.weierstrassGaps_eq_of_restrict_eq_infty`: the place at infinity has gaps
  `{1, 3}`.
* `TauCeti.GenusTwo.exists_ne_one_and_card_eq_six_and_forall_smul_eq`: with a primitive fifth
  root of unity in `k`, the involution `y ↦ -y` is a nontrivial automorphism fixing each of the six
  rational places ramified over `k(x)`.
* `TauCeti.GenusTwo.degree_eq_one_iff_of_mem_support_different` and
  `TauCeti.GenusTwo.exists_mem_support_different_restrict_eq_and_degree_eq_four`: when `Φ₅` is
  irreducible, the rational branch places are those over `x = 1` and infinity, and the branch
  place over `Φ₅` has degree four.
* `TauCeti.GenusTwo.exists_weierstrassGaps_eq_of_sq_eq` and
  `TauCeti.GenusTwo.exists_weierstrassGaps_eq_of_sq_eq_neg_one`: the rational place of an affine
  point `(a, b)` with `b ≠ 0`, for instance `(0, i)`, has gaps `{1, 2}`.
* `TauCeti.GenusTwo.weierstrassWeight_eq_one_iff_one_lt_ramificationIdx` and
  `TauCeti.GenusTwo.weierstrassWeight_eq_zero_iff_ramificationIdx_eq_one`: in characteristic other
  than two and five, a rational place has weight `1` or `0` according as it ramifies over `k(x)`
  or not.
* `TauCeti.GenusTwo.weierstrassWeight_ne_zero_iff`: in characteristic other than two and five, the
  rational Weierstrass points lie over infinity or over the fifth roots of unity.
* `TauCeti.GenusTwo.ncard_setOf_weierstrassWeight_ne_zero_eq_six` and
  `TauCeti.GenusTwo.finsum_weierstrassWeight_eq_six`: over an algebraically closed field of
  characteristic other than two and five there are six Weierstrass points, and their weights add
  up to `6 = g³ - g`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Proposition 6.2.3,
  Theorem 1.6.8, Proposition 6.2.4 and Exercise 3.17.
* H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd ed., GTM 71, Springer, 1992, Section III.7,
  for the Weierstrass points of a hyperelliptic Riemann surface and their weights.
-/

public section

noncomputable section

namespace TauCeti.GenusTwo

open _root_.Polynomial
open scoped _root_.IntermediateField
open AlgebraicGeometry

variable (k : Type*) [Field k]

/-- The quintic `x⁵ - 1` has odd degree over every field. -/
theorem odd_natDegree : Odd (X ^ 5 - C 1 : k[X]).natDegree := by
  rw [natDegree_X_pow_sub_C]
  decide

/-- The quintic `x⁵ - 1` is squarefree in characteristic other than five. -/
theorem squarefree (h5 : (5 : k) ≠ 0) : Squarefree (X ^ 5 - C 1 : k[X]) :=
  (separable_X_pow_sub_C (1 : k) h5 one_ne_zero).squarefree

/-- The quadratic equation over `k(x)` defining `y² = x⁵ - 1`. -/
def equationPolynomial : (RatFunc k)[X] :=
  X ^ 2 - C (algebraMap k[X] (RatFunc k) (X ^ 5 - C 1))

/-- The defining polynomial, for computation without unfolding its body. -/
theorem equationPolynomial_def : equationPolynomial k =
    X ^ 2 - C (algebraMap k[X] (RatFunc k) (X ^ 5 - C 1)) := (rfl)

/-- The function field of the affine equation `y² = x⁵ - 1`, obtained by adjoining its root
to `k(x)`. -/
abbrev FunctionField := AdjoinRoot (equationPolynomial k)

/-- Irreducibility supplies the field structure on the root algebra. -/
instance : Fact (Irreducible (equationPolynomial k)) :=
  ⟨irreducible_X_pow_sub_C_algebraMap_ratFunc_of_coprime_natDegree two_ne_zero
    (by rw [natDegree_X_pow_sub_C]; decide)⟩

/-- The `y`-coordinate in the quadratic field. -/
def genY : FunctionField k := AdjoinRoot.root (equationPolynomial k)

/-- The `y`-coordinate is the root in the defining root algebra. -/
theorem genY_def : genY k = AdjoinRoot.root (equationPolynomial k) := (rfl)

/-- The `x`-coordinate in the quadratic field: the image of the variable of `k(x)`. -/
def genX : FunctionField k := algebraMap (RatFunc k) (FunctionField k) RatFunc.X

/-- The `x`-coordinate is the image of the variable of `k(x)`. -/
theorem genX_def : genX k = algebraMap (RatFunc k) (FunctionField k) RatFunc.X := (rfl)

/-- The coordinate `y` satisfies the defining equation. -/
theorem genY_sq : genY k ^ 2 =
    algebraMap (RatFunc k) (FunctionField k) (algebraMap k[X] (RatFunc k) (X ^ 5 - C 1)) := by
  have hroot := root_X_pow_sub_C_pow 2 (algebraMap k[X] (RatFunc k) (X ^ 5 - C 1))
  rw [← equationPolynomial_def] at hroot
  simpa only [genY_def, AdjoinRoot.algebraMap_eq] using hroot

/-- The quadratic field is generated by `y` over `k(x)`. -/
theorem adjoin_genY_eq_top : (RatFunc k)⟮genY k⟯ = ⊤ := by
  rw [genY_def]
  exact IntermediateField.adjoin_root_eq_top (equationPolynomial k)

/-- The field extension over `k(x)` is quadratic. -/
theorem finrank_eq_two : Module.finrank (RatFunc k) (FunctionField k) = 2 :=
  finrank_ratFunc_eq_of_pow_eq_of_coprime (odd_natDegree k).coprime_two_left
    (adjoin_genY_eq_top k) (genY_sq k)

/-- The model is finite-dimensional over the rational function field. -/
instance : FiniteDimensional (RatFunc k) (FunctionField k) :=
  Module.finite_of_finrank_pos (by rw [finrank_eq_two k]; exact Nat.zero_lt_two)

/-- The constructed field is an algebraic function field over `k`. -/
theorem isFunctionField : IsFunctionField k (FunctionField k) :=
  isFunctionField_iff_functionField.mpr inferInstance

/-- **The genus of `y² = x⁵ - 1` is two** in characteristic other than two and five. -/
theorem genus_eq_two (h2 : (2 : k) ≠ 0) (h5 : (5 : k) ≠ 0) :
    genus k (FunctionField k) = 2 :=
  genus_eq_of_sq_eq_X_pow_sub_one (m := 5) h2 (by exact_mod_cast h5) (adjoin_genY_eq_top k)
    (by rw [← C_1]; exact genY_sq k)

/-- The `y`-coordinate is nonzero. -/
@[simp]
theorem genY_ne_zero : genY k ≠ 0 := by
  have hroot := _root_.root_X_pow_sub_C_ne_zero (by decide : 1 < (2 : ℕ))
    (algebraMap k[X] (RatFunc k) (X ^ 5 - C 1))
  rw [← equationPolynomial_def] at hroot
  simpa only [genY_def] using hroot

/-- Away from characteristic two the quadratic model is separable over `k(x)`. -/
instance [NeZero (2 : k)] : Algebra.IsSeparable (RatFunc k) (FunctionField k) :=
  Algebra.isSeparable_of_finrank_eq_two
    (by
      intro h
      exact NeZero.ne (2 : k) (FaithfulSMul.algebraMap_injective k (RatFunc k)
        (by simpa only [map_ofNat, map_zero] using h))) (finrank_eq_two k)

/-- The constants of `y² = x⁵ - 1` are exactly `k` in every characteristic. -/
theorem isIntegrallyClosedIn :
    IsIntegrallyClosedIn k (FunctionField k) := by
  exact isIntegrallyClosedIn_of_pow_eq_of_coprime
    (odd_natDegree k).coprime_two_left (adjoin_genY_eq_top k) (genY_sq k)

section Different

variable [NeZero (2 : k)]

/-- **The different has degree six**: Hurwitz reads `2 · 2 - 2 = -2 · 2 + 6`. -/
theorem degree_different (h5 : (5 : k) ≠ 0) :
    Divisor.degree (Divisor.different k (FunctionField k) (IsFunctionField.ratFunc k)) = 6 := by
  have h := degree_different_ratFunc_of_sq_eq (NeZero.ne (2 : k))
    (squarefree k h5)
    (adjoin_genY_eq_top k) (genY_sq k)
  simp only [natDegree_X_pow_sub_C] at h
  norm_num at h
  exact h

/-- **The different consists of the distinct zeros of `y` and a rational place at infinity**.
The finite part has degree five, independently of the splitting of `x⁵ - 1` over `k`. -/
theorem exists_different_eq_ofFinset (h5 : (5 : k) ≠ 0) :
    ∃ P : Place k (FunctionField k), P.degree = 1 ∧
      P.restrict k (RatFunc k) = Place.infty k ∧
      Divisor.different k (FunctionField k) (IsFunctionField.ratFunc k) =
        WeilDivisor.ofFinset
          (Divisor.zeros (isFunctionField k) (Units.mk0 (genY k) (genY_ne_zero k))).support +
            WeilDivisor.ofPoint P ∧
      Divisor.degree (Divisor.zeros (isFunctionField k)
        (Units.mk0 (genY k) (genY_ne_zero k))) = 5 := by
  have hf := squarefree k h5
  have hodd := odd_natDegree k
  obtain ⟨P, hP, hdegree, -⟩ := Place.existsUnique_restrict_eq_infty_of_pow_eq_of_coprime
    hodd.coprime_two_left (adjoin_genY_eq_top k) (genY_sq k)
  have hgen : (RatFunc k)⟮(Units.mk0 (genY k) (genY_ne_zero k) : FunctionField k)⟯ = ⊤ :=
    by simpa only [Units.val_mk0] using adjoin_genY_eq_top k
  refine ⟨P, hdegree, hP,
    different_ratFunc_eq_ofFinset_add_of_sq_eq_of_odd (NeZero.ne (2 : k))
      hf hodd hgen (genY_sq k) hP, ?_⟩
  have heq := different_ratFunc_eq_zeros_add_of_sq_eq_of_odd (NeZero.ne (2 : k))
    hf hodd hgen (genY_sq k) hP
  have hdeg := congrArg Divisor.degree heq
  rw [Divisor.degree_add, Divisor.degree_ofPoint, hdegree, degree_different k h5] at hdeg
  omega

/-- **The involution of `y² = x⁵ - 1` fixes `2g + 2 = 6` rational places**: if `2 ≠ 0` in `k` and
`k` contains a primitive fifth root of unity, then `x⁵ - 1` splits over `k`, and the involution
`y ↦ -y` of `F / k(x)` is a nontrivial automorphism of `F / k` fixing each of the six places in the
support of the different of `F / k(x)`, all rational. By
`TauCeti.Place.one_lt_ramificationIdx_iff_of_sq_eq` these lie over the zeros `x = ζⁱ` of `x⁵ - 1`
and over infinity. So six fixed rational places do not force an automorphism of this genus-two
field to be the identity, while `2g + 3 = 7` do. -/
theorem exists_ne_one_and_card_eq_six_and_forall_smul_eq {ζ : k} (hζ : IsPrimitiveRoot ζ 5) :
    ∃ σ : FunctionField k ≃ₐ[RatFunc k] FunctionField k,
      σ (genY k) = -genY k ∧ σ.restrictScalars k ≠ 1 ∧
      (Divisor.different k (FunctionField k) (IsFunctionField.ratFunc k)).support.card = 6 ∧
      ∀ P ∈ (Divisor.different k (FunctionField k) (IsFunctionField.ratFunc k)).support,
        P.degree = 1 ∧ σ.restrictScalars k • P = P := by
  have h5 : (5 : k) ≠ 0 := by exact_mod_cast hζ.neZero'.out
  have h := exists_ne_one_and_card_eq_two_mul_genus_add_two_and_forall_smul_eq_of_sq_eq_of_splits
    (NeZero.ne (2 : k)) (squarefree k h5) (X_pow_sub_one_splits hζ) (adjoin_genY_eq_top k)
    (genY_sq k) (odd_natDegree k).pos
  rwa [genus_eq_two k (NeZero.ne (2 : k)) h5] at h

end Different

/-! ### The branch places when `Φ₅` is irreducible -/

section IrreducibleCyclotomic

variable {k}

/-- The cyclotomic polynomial `Φ₅` has degree four. -/
private theorem natDegree_cyclotomic_five : (cyclotomic 5 k).natDegree = 4 := by
  rw [natDegree_cyclotomic, Nat.totient_prime Nat.prime_five]

/-- **When `Φ₅` is irreducible over `k`, only the branch places over `x = 1` and infinity are
rational**: away from characteristic two, if `Φ₅ = x⁴ + x³ + x² + x + 1` is irreducible over `k`, as
over `ℚ` (`Polynomial.cyclotomic.irreducible_rat`), then a place of `y² = x⁵ - 1` ramified over
`k(x)` has degree one exactly when it lies over the place `x = 1` or over the place at infinity of
`k(x)`. The remaining ramified place lies over `Φ₅` and has degree four
(`TauCeti.GenusTwo.exists_mem_support_different_restrict_eq_and_degree_eq_four`). -/
theorem degree_eq_one_iff_of_mem_support_different [NeZero (2 : k)]
    (hΦ : Irreducible (cyclotomic 5 k)) {P : Place k (FunctionField k)}
    (hP : P ∈ (Divisor.different k (FunctionField k) (IsFunctionField.ratFunc k)).support) :
    P.degree = 1 ↔ P.restrict k (RatFunc k) = Place.infty k ∨
      P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (1 : k)) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne 2
  have h2' : ((2 : ℕ) : k) ≠ 0 := by exact_mod_cast h2
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h5 : (5 : k) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_irreducible_cyclotomic (p := 5) (by norm_num) hΦ
  have hram := (Divisor.mem_support_different_iff_one_lt_ramificationIdx_of_pow_eq_of_prime
    (IsFunctionField.ratFunc k) Nat.prime_two (adjoin_genY_eq_top k) (genY_sq k) h2').mp hP
  rw [Place.degree_eq_degree_restrict_of_isTotallyRamified k (RatFunc k)
    (Divisor.isTotallyRamified_of_mem_support_different_of_pow_eq_of_prime
      (IsFunctionField.ratFunc k) Nat.prime_two (adjoin_genY_eq_top k) (genY_sq k) h2' hP)]
  rcases (Place.one_lt_ramificationIdx_iff_of_sq_eq h2 (squarefree k h5) (adjoin_genY_eq_top k)
    (genY_sq k) P).mp hram with ⟨h, -⟩ | ⟨q, hq, hqf, h⟩
  · simp [h]
  · rw [h]
    rw [C_1] at hqf
    rcases associated_X_sub_one_or_cyclotomic_of_dvd_X_pow_sub_one hΦ hq hqf with ha | ha
    · rw [(Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq (irreducible_X_sub_C 1)).mpr
        (by rwa [C_1]), Place.degree_adicOfIrreducible, natDegree_X_sub_C]
      simp
    · rw [(Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq hΦ).mpr ha,
        Place.degree_adicOfIrreducible, natDegree_cyclotomic_five]
      refine ⟨by norm_num, ?_⟩
      rintro (h' | h')
      · exact (Place.adicOfIrreducible_ne_infty _ h').elim
      · have := congrArg Place.degree h'
        rw [Place.degree_adicOfIrreducible, Place.degree_adicOfIrreducible,
          natDegree_cyclotomic_five, natDegree_X_sub_C] at this
        norm_num at this

/-- **When `Φ₅` is irreducible over `k`, the branch place over `Φ₅` has degree four**: away from
characteristic two, if `Φ₅ = x⁴ + x³ + x² + x + 1` is irreducible over `k`, as over `ℚ`, then some
place of `y² = x⁵ - 1` ramified over `k(x)` lies over the place of `Φ₅` and has degree four. The six
rational branch places that a primitive fifth root of unity provides
(`TauCeti.GenusTwo.exists_ne_one_and_card_eq_six_and_forall_smul_eq`) then reduce to two rational
places and one place of degree four. -/
theorem exists_mem_support_different_restrict_eq_and_degree_eq_four [NeZero (2 : k)]
    (hΦ : Irreducible (cyclotomic 5 k)) :
    ∃ P ∈ (Divisor.different k (FunctionField k) (IsFunctionField.ratFunc k)).support,
      P.restrict k (RatFunc k) = Place.adicOfIrreducible hΦ ∧ P.degree = 4 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne 2
  have h2' : ((2 : ℕ) : k) ≠ 0 := by exact_mod_cast h2
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h5 : (5 : k) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_irreducible_cyclotomic (p := 5) (by norm_num) hΦ
  obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional (IsFunctionField.ratFunc k)
    (isFunctionField k) (Place.adicOfIrreducible hΦ)
  replace hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible hΦ := hP
  have hmem : P ∈ (Divisor.different k (FunctionField k) (IsFunctionField.ratFunc k)).support :=
    (Divisor.mem_support_different_iff_one_lt_ramificationIdx_of_pow_eq_of_prime
      (IsFunctionField.ratFunc k) Nat.prime_two (adjoin_genY_eq_top k) (genY_sq k) h2').mpr
      ((Place.one_lt_ramificationIdx_iff_of_sq_eq h2 (squarefree k h5) (adjoin_genY_eq_top k)
        (genY_sq k) P).mpr (Or.inr ⟨_, hΦ,
          ⟨X - 1, by rw [C_1, cyclotomic_prime_mul_X_sub_one]⟩, hP⟩))
  refine ⟨P, hmem, hP, ?_⟩
  rw [Place.degree_eq_degree_restrict_of_isTotallyRamified k (RatFunc k)
    (Divisor.isTotallyRamified_of_mem_support_different_of_pow_eq_of_prime
      (IsFunctionField.ratFunc k) Nat.prime_two (adjoin_genY_eq_top k) (genY_sq k) h2' hmem),
    hP, Place.degree_adicOfIrreducible, natDegree_cyclotomic_five]

end IrreducibleCyclotomic

/-! ### Weierstrass gaps -/

section WeierstrassGaps

/-- **The affine equation in the coordinates `x` and `y`**: `y² = x⁵ - 1`. -/
@[simp]
theorem genY_sq_eq : genY k ^ 2 = genX k ^ 5 - 1 := by
  rw [genY_sq, algebraMap_algebraMap_eq_aeval_algebraMap_X, ← genX_def]
  simp

/-- The coordinate `x` is transcendental over `k`. -/
theorem transcendental_genX : Transcendental k (genX k) :=
  transcendental_algebraMap_X

/-- The field is quadratic over the subfield `k⟮x⟯` generated by `x`. -/
theorem finrank_adjoin_genX : Module.finrank k⟮genX k⟯ (FunctionField k) = 2 := by
  rw [genX_def, finrank_adjoin_algebraMap_X, finrank_eq_two]

/-- The field is finite-dimensional over the subfield `k⟮x⟯` generated by `x`. -/
instance : FiniteDimensional k⟮genX k⟯ (FunctionField k) :=
  Module.finite_of_finrank_pos (by rw [finrank_adjoin_genX]; exact Nat.zero_lt_two)

/-- A place ramifies over `k⟮x⟯` exactly as it does over `k(x)`. -/
private theorem ramificationIdx_adjoin_genX (P : Place k (FunctionField k)) :
    Place.ramificationIdx k⟮genX k⟯ P = Place.ramificationIdx (RatFunc k) P :=
  (Place.ramificationIdx_eq_of_ringEquiv (F := k⟮genX k⟯) (P' := P)
    (σ := (RatFunc.algEquivOfTranscendental _ (transcendental_genX k)).toRingEquiv)
    coe_algEquivOfTranscendental_algebraMap_X_apply).symm

variable {k}

/-- **The ramified rational places of `y² = x⁵ - 1` have gaps `1, 3`**: in characteristic other
than two and five, a rational place ramified over `k(x)` has Weierstrass gaps `{1, 3}`. -/
theorem weierstrassGaps_eq_of_one_lt_ramificationIdx (h2 : (2 : k) ≠ 0) (h5 : (5 : k) ≠ 0)
    {P : Place k (FunctionField k)} (hP : P.degree = 1)
    (hram : 1 < Place.ramificationIdx (RatFunc k) P) : P.weierstrassGaps = {1, 3} := by
  rw [Place.weierstrassGaps_eq_image_range_of_one_lt_ramificationIdx (isFunctionField k)
    (isIntegrallyClosedIn k) (transcendental_genX k) (finrank_adjoin_genX k) hP
    (by rwa [ramificationIdx_adjoin_genX]), genus_eq_two k h2 h5]
  decide

/-- **The unramified rational places of `y² = x⁵ - 1` have gaps `1, 2`**: in characteristic other
than two and five, a rational place unramified over `k(x)` has Weierstrass gaps `{1, 2}`. -/
theorem weierstrassGaps_eq_of_ramificationIdx_eq_one (h2 : (2 : k) ≠ 0) (h5 : (5 : k) ≠ 0)
    {P : Place k (FunctionField k)} (hP : P.degree = 1)
    (hram : Place.ramificationIdx (RatFunc k) P = 1) : P.weierstrassGaps = {1, 2} := by
  rw [Place.weierstrassGaps_eq_Icc_of_ramificationIdx_eq_one (isFunctionField k)
    (isIntegrallyClosedIn k) (transcendental_genX k) (finrank_adjoin_genX k) hP
    (by rwa [ramificationIdx_adjoin_genX]), genus_eq_two k h2 h5]
  decide

/-- **The place at infinity of `y² = x⁵ - 1` is a Weierstrass place**: in characteristic other
than two and five, the place over the place at infinity of `k(x)`, which is rational, has
Weierstrass gaps `{1, 3}`. -/
theorem weierstrassGaps_eq_of_restrict_eq_infty (h2 : (2 : k) ≠ 0) (h5 : (5 : k) ≠ 0)
    {P : Place k (FunctionField k)} (hP : P.restrict k (RatFunc k) = Place.infty k) :
    P.weierstrassGaps = {1, 3} := by
  have : NeZero (2 : k) := ⟨h2⟩
  obtain ⟨Q, -, hQ, huniq⟩ := Place.existsUnique_restrict_eq_infty_of_pow_eq_of_coprime
    (odd_natDegree k).coprime_two_left (adjoin_genY_eq_top k) (genY_sq k)
  obtain rfl := huniq P hP
  exact weierstrassGaps_eq_of_one_lt_ramificationIdx h2 h5 hQ
    ((Place.one_lt_ramificationIdx_iff_of_sq_eq h2 (squarefree k h5) (adjoin_genY_eq_top k)
      (genY_sq k) P).mpr (Or.inl ⟨hP, odd_natDegree k⟩))

/-- **A rational point off the branch locus gives a rational place with gaps `1, 2`**: in
characteristic other than two and five, if `b ≠ 0` and `b² = a⁵ - 1`, then there is a rational
place at which `x - a` and `y - b` both vanish, and its Weierstrass gaps are `{1, 2}`. -/
theorem exists_weierstrassGaps_eq_of_sq_eq (h2 : (2 : k) ≠ 0) (h5 : (5 : k) ≠ 0) {a b : k}
    (hb : b ≠ 0) (hab : b ^ 2 = a ^ 5 - 1) :
    ∃ P : Place k (FunctionField k), P.degree = 1 ∧
      0 < P.ord (genX k - algebraMap k (FunctionField k) a) ∧
      0 < P.ord (genY k - algebraMap k (FunctionField k) b) ∧ P.weierstrassGaps = {1, 2} := by
  obtain ⟨P, -, hdeg, he, hxa, hyb⟩ := Place.exists_ord_sub_pos_of_sq_eq h2 (squarefree k h5)
    (odd_natDegree k).pos (adjoin_genY_eq_top k) (genY_sq k) hb
    (by rw [hab, eval_sub, eval_pow, eval_X, eval_C])
  exact ⟨P, hdeg, by rwa [genX_def], hyb,
    weierstrassGaps_eq_of_ramificationIdx_eq_one h2 h5 hdeg he⟩

/-- **The rational place of the point `(0, i)` has gaps `1, 2`**: in characteristic other than two
and five, if `i² = -1` in `k`, then there is a rational place at which `x` and `y - i` vanish,
and its Weierstrass gaps are `{1, 2}`. -/
theorem exists_weierstrassGaps_eq_of_sq_eq_neg_one (h2 : (2 : k) ≠ 0) (h5 : (5 : k) ≠ 0) {i : k}
    (hi : i ^ 2 = -1) :
    ∃ P : Place k (FunctionField k), P.degree = 1 ∧ 0 < P.ord (genX k) ∧
      0 < P.ord (genY k - algebraMap k (FunctionField k) i) ∧ P.weierstrassGaps = {1, 2} := by
  have hi0 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  simpa using exists_weierstrassGaps_eq_of_sq_eq h2 h5 (a := 0) hi0 (by rw [hi]; ring)

end WeierstrassGaps

/-! ### Weierstrass points -/

section WeierstrassPoints

variable {k}

/-- **`y² = x⁵ - 1` is hyperelliptic** in characteristic other than two and five. -/
theorem isHyperellipticFunctionField (h2 : (2 : k) ≠ 0) (h5 : (5 : k) ≠ 0) :
    IsHyperellipticFunctionField k (FunctionField k) :=
  isHyperellipticFunctionField_of_sq_eq h2 (squarefree k h5) (by rw [natDegree_X_pow_sub_C])
    (adjoin_genY_eq_top k) (genY_sq k)

/-- **A rational place has Weierstrass weight one exactly when it ramifies over `k(x)`**: in
characteristic other than two and five, the ramified rational places of `y² = x⁵ - 1` have the
maximal weight `g (g - 1) / 2 = 1`. -/
theorem weierstrassWeight_eq_one_iff_one_lt_ramificationIdx (h2 : (2 : k) ≠ 0)
    (h5 : (5 : k) ≠ 0) {P : Place k (FunctionField k)} (hP : P.degree = 1) :
    P.weierstrassWeight = 1 ↔ 1 < Place.ramificationIdx (RatFunc k) P := by
  have h := Place.weierstrassWeight_eq_genus_choose_two_iff_one_lt_ramificationIdx
    (isFunctionField k) (isIntegrallyClosedIn k) (transcendental_genX k) (finrank_adjoin_genX k)
    (genus_eq_two k h2 h5).ge hP
  rwa [genus_eq_two k h2 h5, Nat.choose_self, ramificationIdx_adjoin_genX] at h

/-- **A rational place has Weierstrass weight zero exactly when it is unramified over `k(x)`**,
in characteristic other than two and five. -/
theorem weierstrassWeight_eq_zero_iff_ramificationIdx_eq_one (h2 : (2 : k) ≠ 0)
    (h5 : (5 : k) ≠ 0) {P : Place k (FunctionField k)} (hP : P.degree = 1) :
    P.weierstrassWeight = 0 ↔ Place.ramificationIdx (RatFunc k) P = 1 := by
  have h := Place.weierstrassWeight_eq_zero_iff_ramificationIdx_eq_one
    (isFunctionField k) (isIntegrallyClosedIn k) (transcendental_genX k) (finrank_adjoin_genX k)
    (genus_eq_two k h2 h5).ge hP
  rwa [ramificationIdx_adjoin_genX] at h

/-- **The Weierstrass points of `y² = x⁵ - 1` have weight one**: in characteristic other than two
and five, a rational place of nonzero Weierstrass weight has weight `g (g - 1) / 2 = 1`. -/
theorem weierstrassWeight_eq_one_of_ne_zero (h2 : (2 : k) ≠ 0) (h5 : (5 : k) ≠ 0)
    {P : Place k (FunctionField k)} (hP : P.degree = 1) (hw : P.weierstrassWeight ≠ 0) :
    P.weierstrassWeight = 1 := by
  have h := weierstrassWeight_eq_genus_choose_two_of_isHyperellipticFunctionField
    (isFunctionField k) (isIntegrallyClosedIn k) (isHyperellipticFunctionField h2 h5) hP hw
  rwa [genus_eq_two k h2 h5, Nat.choose_self] at h

/-- The characteristic of `k` is zero or at least `2g - 1 = 3`, the hypothesis of
`TauCeti.Place.natCast_injOn_weierstrassGaps`. -/
private theorem ringChar_eq_zero_or_le (h2 : (2 : k) ≠ 0) (h5 : (5 : k) ≠ 0) :
    ringChar k = 0 ∨ 2 * genus k (FunctionField k) - 1 ≤ ringChar k := by
  rw [genus_eq_two k h2 h5]
  have h1 := CharP.ringChar_ne_one (R := k)
  have h2' : ringChar k ≠ 2 := fun h ↦ h2 (by exact_mod_cast (ringChar.spec k 2).mpr (by rw [h]))
  omega

/-- **The rational Weierstrass points of `y² = x⁵ - 1` are its rational branch places**: in
characteristic other than two and five, a rational place has nonzero Weierstrass weight exactly
when it lies over the place at infinity of `k(x)` or over `x = a` for a fifth root of unity `a`
in `k`. -/
theorem weierstrassWeight_ne_zero_iff (h2 : (2 : k) ≠ 0) (h5 : (5 : k) ≠ 0)
    {P : Place k (FunctionField k)} (hP : P.degree = 1) :
    P.weierstrassWeight ≠ 0 ↔ P.restrict k (RatFunc k) = Place.infty k ∨
      ∃ a : k, a ^ 5 = 1 ∧
        P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C a) := by
  have : NeZero (2 : k) := ⟨h2⟩
  have hpos := Place.ramificationIdx_pos (RatFunc k) P
  have hram : ¬Place.ramificationIdx (RatFunc k) P = 1 ↔
      1 < Place.ramificationIdx (RatFunc k) P := by omega
  rw [Ne, weierstrassWeight_eq_zero_iff_ramificationIdx_eq_one h2 h5 hP, hram,
    Place.one_lt_ramificationIdx_iff_of_sq_eq_of_degree_eq_one h2 (squarefree k h5)
      (adjoin_genY_eq_top k) (genY_sq k) hP]
  simp only [odd_natDegree k, and_true]
  simp [sub_eq_zero]

variable [IsAlgClosed k]

/-- **`y² = x⁵ - 1` has six Weierstrass points** over an algebraically closed field of
characteristic other than two and five: `2g + 2 = 6`, as for every hyperelliptic function field of
genus two. -/
theorem ncard_setOf_weierstrassWeight_ne_zero_eq_six (h2 : (2 : k) ≠ 0) (h5 : (5 : k) ≠ 0) :
    {P : Place k (FunctionField k) | P.weierstrassWeight ≠ 0}.ncard = 6 := by
  have h := (isHyperellipticFunctionField_iff_ncard_setOf_weierstrassWeight_ne_zero_eq
    (isFunctionField k) (isIntegrallyClosedIn k)
    (fun P ↦ P.natCast_injOn_weierstrassGaps (ringChar_eq_zero_or_le h2 h5))
    (genus_eq_two k h2 h5).ge).mp (isHyperellipticFunctionField h2 h5)
  rwa [genus_eq_two k h2 h5] at h

/-- **The Weierstrass weights of `y² = x⁵ - 1` add up to `6 = g³ - g`** over an algebraically
closed field of characteristic other than two and five. -/
theorem finsum_weierstrassWeight_eq_six (h2 : (2 : k) ≠ 0) (h5 : (5 : k) ≠ 0) :
    ∑ᶠ P : Place k (FunctionField k), P.weierstrassWeight = 6 := by
  rw [_root_.TauCeti.finsum_weierstrassWeight (isFunctionField k) (isIntegrallyClosedIn k)
    (fun P ↦ P.natCast_injOn_weierstrassGaps (ringChar_eq_zero_or_le h2 h5)),
    genus_eq_two k h2 h5]
  rfl

end WeierstrassPoints

end TauCeti.GenusTwo
