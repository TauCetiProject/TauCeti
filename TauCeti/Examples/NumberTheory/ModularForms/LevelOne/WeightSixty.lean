/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.WeightSixty
public import TauCeti.FieldTheory.GaloisGroups.Reduction

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic.ReduceModChar
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.FieldTheory.GaloisGroups.Quintic

/-!
# The Galois group of the weight-sixty Hecke polynomial

The integral characteristic polynomial of `T₂` on the five-dimensional space of level-one
cusp forms of weight 60 is `heckeCharpolySixtyTwo` by
`TauCeti.charpoly_heckeTCuspLevelOne_sixty_two`. Its Galois group over `ℚ` is the full symmetric
group on its five roots and hence is not solvable.

* Modulo 83 there is no linear or quadratic factor. To exclude the latter, dividing by
  `X² + aX + b` and eliminating `b` between the two remainder coefficients gives a polynomial
  in `a` with no zero in `𝔽₈₃`. This proves irreducibility, so the Galois action is transitive.
* Modulo 37 the polynomial is separable with three linear factors and one irreducible
  quadratic. The Galois group therefore contains a transposition. The degree is prime,
  so `TauCeti.surjective_galActionHom_of_prime_natDegree` gives the full symmetric group.
* Modulo 17 there are two repeated factors. The gcd with the derivative is `X² + X + 9`,
  so 17 divides the discriminant and the same factorization criterion does not apply.

## Main results

* `TauCeti.irreducible_heckeCharpolySixtyTwo` proves irreducibility over `ℚ`.
* `TauCeti.surjective_galActionHom_heckeCharpolySixtyTwo` gives the full symmetric group.
* `TauCeti.not_isSolvable_gal_heckeCharpolySixtyTwo` rules out solvability.

## References

* B. L. van der Waerden, *Algebra* I, Springer, §61.
-/

public section

open Polynomial

namespace TauCeti

/-- The characteristic polynomial of `T₂` in weight 60 at level one is monic over `ℤ`. -/
@[simp]
theorem monic_heckeCharpolySixtyTwo : heckeCharpolySixtyTwo.Monic := by
  rw [heckeCharpolySixtyTwo_def]
  monicity!

/-- The characteristic polynomial of `T₂` in weight 60 at level one has degree five. -/
@[simp]
theorem natDegree_heckeCharpolySixtyTwo : heckeCharpolySixtyTwo.natDegree = 5 := by
  rw [heckeCharpolySixtyTwo_def]
  compute_degree!

-- Compute the integer coefficient map once for the three reductions.
private theorem map_heckeCharpolySixtyTwo (R : Type*) [Ring R] :
    heckeCharpolySixtyTwo.map (Int.castRingHom R) =
      X ^ 5 + 449691864 * X ^ 4 - 2209450184054433792 * X ^ 3 -
        736010060393513697870348288 * X ^ 2 + 810634763334812972416233648439689216 * X +
        263222216157060824115203098902237248565018624 := by
  rw [heckeCharpolySixtyTwo_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, map_ofNat, Polynomial.map_ofNat]

local instance : Fact (Nat.Prime 83) := ⟨by decide⟩

private theorem map_heckeCharpolySixtyTwo_eightyThree :
    heckeCharpolySixtyTwo.map (Int.castRingHom (ZMod 83)) =
      X ^ 5 + 22 * X ^ 4 + 12 * X ^ 3 + 26 * X ^ 2 + 39 * X + 15 := by
  rw [map_heckeCharpolySixtyTwo]
  reduce_mod_char

private theorem noRoot_mod_eightyThree :
    ∀ x : ZMod 83, x ^ 5 + 22 * x ^ 4 + 12 * x ^ 3 + 26 * x ^ 2 + 39 * x + 15 ≠ 0 := by
  decide

-- Elimination of the constant coefficient b from the two remainder equations for a
-- hypothetical divisor X² + aX + b gives this expression in a alone.
private theorem quadraticObstruction_ne_zero :
    ∀ a : ZMod 83,
      let c := 22 - a
      let d := 12 - a * c
      let e := 26 - a * d
      let t := a - c
      let u := a * t + d
      let v := 39 - a * e
      let l := -t * u - e
      let m := t * v + 15
      m ^ 2 + u * m * l + v * l ^ 2 ≠ 0 := by
  decide

-- Write the remainder as (b² − u b + v) X + (−t b² − e b + 15). Adding t times
-- its linear coefficient to its constant coefficient gives the linear relation l b + m = 0.
private theorem noQuadraticFactor_mod_eightyThree (a b : ZMod 83) :
    ¬ X ^ 2 + C a * X + C b ∣ X ^ 5 + 22 * X ^ 4 + 12 * X ^ 3 + 26 * X ^ 2 + 39 * X + 15 := by
  intro h
  have hz := quadraticObstruction_ne_zero a
  extract_lets c d e t u v l m at hz
  let r := b ^ 2 - u * b + v
  let s := -t * b ^ 2 - e * b + 15
  let q := X ^ 3 + C c * X ^ 2 + C (d - b) * X + C (e + t * b)
  have hdvd : X ^ 2 + C a * X + C b ∣ C r * X + C s := by
    convert dvd_sub h (dvd_mul_right _ q) using 1
    simp only [r, s, q, c, d, e, t, u, v, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring
  have hdeg : (C r * X + C s).natDegree < (X ^ 2 + C a * X + C b).natDegree := by
    have hq : (X ^ 2 + C a * X + C b).natDegree = 2 := by compute_degree!
    rw [hq]
    compute_degree!
  have hzero := eq_zero_of_dvd_of_natDegree_lt hdvd hdeg
  have hr : r = 0 := by simpa using congrArg (fun p : (ZMod 83)[X] ↦ p.coeff 1) hzero
  have hs : s = 0 := by simpa using congrArg (fun p : (ZMod 83)[X] ↦ p.coeff 0) hzero
  have hm : m = -l * b := by
    dsimp only [l, m]
    dsimp only [r, s] at hr hs
    linear_combination hs + t * hr
  apply hz
  rw [hm]
  dsimp only [r] at hr
  linear_combination l ^ 2 * hr

/-- Reduction of the level-one weight-60 characteristic polynomial of `T₂` modulo 83
gives an irreducible quintic. -/
theorem irreducible_heckeCharpolySixtyTwo_mod_eightyThree :
    Irreducible (heckeCharpolySixtyTwo.map (Int.castRingHom (ZMod 83))) := by
  refine Monic.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd
    (monic_heckeCharpolySixtyTwo.map _) ?_ ?_ ?_
  · rw [monic_heckeCharpolySixtyTwo.natDegree_map, natDegree_heckeCharpolySixtyTwo]
    decide
  · rw [map_heckeCharpolySixtyTwo_eightyThree]
    simpa [IsRoot] using noRoot_mod_eightyThree
  · rw [map_heckeCharpolySixtyTwo_eightyThree]
    exact noQuadraticFactor_mod_eightyThree

local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

/-- Modulo 37 the three linear factors leave a single irreducible quadratic. -/
theorem map_heckeCharpolySixtyTwo_thirtySeven :
    heckeCharpolySixtyTwo.map (Int.castRingHom (ZMod 37)) =
      (X - C 16) * (X - C 22) * (X - C 23) * (X ^ 2 + C 30 * X + C 34) := by
  rw [map_heckeCharpolySixtyTwo]
  simp only [C_ofNat]
  reduce_mod_char
  ring_nf
  reduce_mod_char

/-- The three linear factors and one irreducible quadratic at 37 give type `(1,1,1,2)`. -/
@[simp]
theorem factorDegrees_heckeCharpolySixtyTwo_thirtySeven :
    heckeCharpolySixtyTwo.factorDegrees 37 = {1, 1, 1, 2} := by
  let q : (ZMod 37)[X] := X ^ 2 + C 30 * X + C 34
  have hd : q.natDegree = 2 := by dsimp [q]; compute_degree!
  have hi : Irreducible q := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hd]
      decide
    · have hchar : ringChar (ZMod 37) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
      have hs : ¬ IsSquare (discrim (1 : ZMod 37) 30 34) := by
        have hdisc : discrim (1 : ZMod 37) 30 34 = 24 := by decide
        have hpow : (24 : ZMod 37) ^ (37 / 2) = -1 := by decide
        rw [hdisc, FiniteField.isSquare_iff hchar (by decide : (24 : ZMod 37) ≠ 0),
          ZMod.card, hpow]
        decide
      rw [isSquare_iff_exists_sq, not_exists] at hs
      simpa [q, IsRoot, sq] using quadratic_ne_zero_of_discrim_ne_sq hs
  have hq : ∀ f ∈ ({X - C 16, X - C 22, X - C 23, q} : Multiset (ZMod 37)[X]),
      Irreducible f := by
    intro f hf
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [irreducible_X_sub_C _, irreducible_X_sub_C _, irreducible_X_sub_C _, hi]
  have hm : heckeCharpolySixtyTwo.map (Int.castRingHom (ZMod 37)) =
      ({X - C 16, X - C 22, X - C 23, q} : Multiset (ZMod 37)[X]).prod := by
    rw [map_heckeCharpolySixtyTwo_thirtySeven]
    simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, mul_assoc]
    rfl
  rw [factorDegrees_eq_map_natDegree_of_map_eq_prod hq hm]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, natDegree_X_sub_C,
    hd]

/-- The reduction at 37 is separable by a Bézout identity with its derivative. -/
theorem separable_heckeCharpolySixtyTwo_thirtySeven :
    (heckeCharpolySixtyTwo.map (Int.castRingHom (ZMod 37))).Separable := by
  rw [map_heckeCharpolySixtyTwo_thirtySeven]
  refine ⟨3 * X ^ 3 - 4 * X ^ 2 - 14 * X + 16,
    -8 * X ^ 4 + 6 * X ^ 3 + 12 * X ^ 2 - 6 * X - 7, ?_⟩
  simp only [derivative_mul, derivative_add, derivative_sub, derivative_X,
    derivative_X_pow, C_ofNat, Nat.cast_ofNat, derivative_ofNat]
  ring_nf
  reduce_mod_char

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The reduction at 17 has two double roots and one simple root. -/
theorem map_heckeCharpolySixtyTwo_seventeen :
    heckeCharpolySixtyTwo.map (Int.castRingHom (ZMod 17)) =
      (X - 6) ^ 2 * (X - 10) ^ 2 * (X - 9) := by
  rw [map_heckeCharpolySixtyTwo]
  reduce_mod_char
  ring_nf
  reduce_mod_char

/-- The repeated factors modulo 17 give a quadratic gcd with the derivative. -/
theorem gcd_heckeCharpolySixtyTwo_derivative_seventeen :
    let f := heckeCharpolySixtyTwo.map (Int.castRingHom (ZMod 17))
    gcd f (derivative f) = X ^ 2 + X + 9 := by
  intro f
  have hfac : f = (X - 6) ^ 2 * (X - 10) ^ 2 * (X - 9) :=
    map_heckeCharpolySixtyTwo_seventeen
  have hm : (X ^ 2 + X + 9 : (ZMod 17)[X]).Monic := by monicity!
  have hd : derivative f = (X ^ 2 + X + 9) * (5 * X ^ 2 + X + 8) := by
    rw [hfac]
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_ofNat,
      Nat.cast_ofNat, C_ofNat]
    reduce_mod_char
    ring_nf
    reduce_mod_char
  have hf : f = (X ^ 2 + X + 9) * (X ^ 3 + 9 * X ^ 2 + 4) := by
    rw [hfac]
    reduce_mod_char
    ring_nf
    reduce_mod_char
  refine (gcd_eq_normalize ?_ (dvd_gcd (Dvd.intro _ hf.symm) (Dvd.intro _ hd.symm))).trans
    hm.normalize_eq_self
  have h : (6 * X + 7) * f + (9 * X ^ 2 + 3 * X + 3) * derivative f =
      X ^ 2 + X + 9 := by
    rw [hd, hf]
    ring_nf
    reduce_mod_char
  rw [← h]
  exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)

/-- The prime 17 divides the discriminant, so the good-prime hypothesis fails. -/
theorem seventeen_dvd_discr_heckeCharpolySixtyTwo :
    17 ∣ heckeCharpolySixtyTwo.discr := by
  by_contra h
  have hsep := (monic_heckeCharpolySixtyTwo.separable_map_zmod_iff_not_dvd_discr 17).mpr h
  have hu := (separable_def _ |>.mp hsep).isUnit_of_dvd' (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  rw [gcd_heckeCharpolySixtyTwo_derivative_seventeen] at hu
  have hd : (X ^ 2 + X + 9 : (ZMod 17)[X]).natDegree = 2 := by compute_degree!
  exact (by decide : (2 : ℕ) ≠ 0) (hd.symm.trans (natDegree_eq_zero_of_isUnit hu))

/-- Irreducibility modulo 83 gives irreducibility over the rationals. -/
theorem irreducible_heckeCharpolySixtyTwo :
    Irreducible (heckeCharpolySixtyTwo.map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    monic_heckeCharpolySixtyTwo.isPrimitive).mp <|
      Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 83)) _
        monic_heckeCharpolySixtyTwo irreducible_heckeCharpolySixtyTwo_mod_eightyThree

attribute [local instance] Gal.splits_ℚ_ℂ

/-- The Galois group of the weight-sixty Hecke polynomial induces every permutation of
its five complex roots. -/
theorem surjective_galActionHom_heckeCharpolySixtyTwo :
    Function.Surjective (Gal.galActionHom (heckeCharpolySixtyTwo.map (Int.castRingHom ℚ)) ℂ) := by
  have h := monic_heckeCharpolySixtyTwo
  refine surjective_galActionHom_of_prime_natDegree h irreducible_heckeCharpolySixtyTwo
    (by rw [natDegree_heckeCharpolySixtyTwo]; decide) 37
    ((h.separable_map_zmod_iff_not_dvd_discr 37).mp separable_heckeCharpolySixtyTwo_thirtySeven)
    ?_ ?_ <;> rw [factorDegrees_heckeCharpolySixtyTwo_thirtySeven] <;> decide

/-- The splitting field of the weight-sixty Hecke polynomial has nonsolvable Galois group. -/
theorem not_isSolvable_gal_heckeCharpolySixtyTwo :
    ¬ Group.IsSolvable (heckeCharpolySixtyTwo.map (Int.castRingHom ℚ)).Gal := by
  have hirr := irreducible_heckeCharpolySixtyTwo
  have hdeg : (heckeCharpolySixtyTwo.map (Int.castRingHom ℚ)).natDegree = 5 := by
    rw [monic_heckeCharpolySixtyTwo.natDegree_map, natDegree_heckeCharpolySixtyTwo]
  have h := hasGaloisLabel_five_four_of_surjective_galActionHom
    (PerfectField.separable_of_irreducible hirr) hirr hdeg
    surjective_galActionHom_heckeCharpolySixtyTwo
  rw [h.isSolvable_iff_five]
  decide

end TauCeti
