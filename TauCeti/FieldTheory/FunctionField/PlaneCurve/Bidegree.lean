/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.FieldTheory.FunctionField.PlaneCurve.ConstantField
import TauCeti.FieldTheory.RatFunc.Polynomial.Relation

/-!
# The bidegree of the irreducible relation between two functions

Let `x` and `y` be elements of a field `F` over `k`, with `y` algebraic over `k(x)`. Then `x` and
`y` satisfy an irreducible polynomial relation `φ(x, y) = 0`, with `φ ∈ k[X₀, X₁]`. If `x` is
transcendental over `k`, every relation is a multiple of `φ`
(`TauCeti.ker_aeval_eq_span_singleton_of_irreducible`), in particular the one obtained from the
minimal polynomial of `y` over `k(x)` by clearing denominators. So the degree of `φ` in `X₁` is the
degree of `y` over `k(x)`. Exchanging the variables, the degree of `φ` in `X₀` is the degree of `x`
over `k(y)` when `y` is transcendental.

In an algebraic function field `F / k` of one variable both degrees are bounded by field degrees:
two functions `x` and `y`, one of them transcendental, satisfy an irreducible relation whose degree
in `X₁` is at most `[F : k(x)]` and whose degree in `X₀` is at most `[F : k(y)]`. If `x` is
algebraic over `k`, then `[F : k(x)]` is infinite and `Module.finrank` is `0`; the relation is then
the minimal polynomial of `x` over `k`, which does not involve `X₁`.

## Main results

* `Irreducible.natDegree_minpoly_adjoin_eq_degreeOf_one`,
  `Irreducible.natDegree_minpoly_adjoin_eq_degreeOf_zero`: the degrees of an irreducible relation in
  its two variables are the degrees of `y` over `k(x)` and of `x` over `k(y)`.
* `IsAlgebraic.exists_irreducible_aeval_eq_zero`: if `y` is algebraic over `k(x)`, then `x` and `y`
  satisfy an irreducible relation.
* `TauCeti.IsFunctionField.exists_irreducible_aeval_eq_zero_degreeOf_le`: the irreducible relation
  between two functions of a function field, one of them transcendental, with both degrees bounded.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009, §1.1.
-/

public section

open MvPolynomial Polynomial.Bivariate
open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {φ : MvPolynomial (Fin 2) k} {x y : F}

/-- The value at `(x, y)` of the polynomial in two variables corresponding to `p ∈ k[X][Y]` is
`p(x, y)`. -/
private theorem aeval_equivMvPolynomial_eq_aevalAeval (p : Polynomial (Polynomial k)) (x y : F) :
    aeval ![x, y] (equivMvPolynomial k p) = Polynomial.aevalAeval x y p := by
  rw [← aevalAeval_comp_equivMvPolynomial_symm, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply]

/-- Exchanging the two variables exchanges the two coordinates of the point. -/
private theorem aeval_rename_swap (φ : MvPolynomial (Fin 2) k) (x y : F) :
    aeval ![y, x] (rename (Equiv.swap 0 1) φ) = aeval ![x, y] φ := by
  have h : ![y, x] ∘ Equiv.swap 0 1 = ![x, y] := funext fun i ↦ by fin_cases i <;> simp
  rw [aeval_rename, h]

/-- Exchanging the two variables preserves irreducibility. -/
private theorem irreducible_rename_swap (hφ : Irreducible φ) :
    Irreducible (rename (Equiv.swap 0 1) φ) :=
  (MulEquiv.irreducible_iff (renameEquiv k (Equiv.swap (0 : Fin 2) 1))).mpr hφ

/-- **The degree in `X₁` of an irreducible relation.** If `x` is transcendental over `k` and
`φ(x, y) = 0` for an irreducible `φ ∈ k[X₀, X₁]`, then `y` has degree `deg_{X₁} φ` over `k(x)`. -/
theorem _root_.Irreducible.natDegree_minpoly_adjoin_eq_degreeOf_one (hφ : Irreducible φ)
    (hx : Transcendental k x) (h : aeval ![x, y] φ = 0) :
    (minpoly k⟮x⟯ y).natDegree = φ.degreeOf 1 := by
  -- `k(x)` is a fraction field of `k[X]`, with `X ↦ x`
  let _ : Algebra (Polynomial k) k⟮x⟯ :=
    (Polynomial.aeval (IntermediateField.AdjoinSimple.gen k x)).toAlgebra
  have : IsFractionRing (Polynomial k) k⟮x⟯ := hx.isFractionRing_adjoin_simple
  have : IsScalarTower k (Polynomial k) k⟮x⟯ := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have hX : algebraMap k⟮x⟯ F (algebraMap (Polynomial k) k⟮x⟯ Polynomial.X) = x := by
    simp [RingHom.algebraMap_toAlgebra]
  have hinj := IsFractionRing.injective (Polynomial k) k⟮x⟯
  have hev (p : Polynomial (Polynomial k)) :
      Polynomial.aeval y (p.map (algebraMap (Polynomial k) k⟮x⟯)) =
        aeval ![x, y] (equivMvPolynomial k p) := by
    rw [aeval_map_eq_aeval_equivMvPolynomial, hX]
  -- `φ(x, X₁)` is a nonzero polynomial over `k(x)` with root `y`
  have hmap : ((equivMvPolynomial k).symm φ).map (algebraMap (Polynomial k) k⟮x⟯) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).2
      ((map_ne_zero_iff _ (equivMvPolynomial k).symm.injective).2 hφ.ne_zero)
  have hroot : Polynomial.aeval y
      (((equivMvPolynomial k).symm φ).map (algebraMap (Polynomial k) k⟮x⟯)) = 0 := by
    rw [hev, AlgEquiv.apply_symm_apply, h]
  refine le_antisymm ((Polynomial.natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero _ y hmap hroot)).trans
      ((Polynomial.natDegree_map_eq_of_injective hinj _).trans
        (natDegree_equivMvPolynomial_symm_eq_degreeOf φ)).le) ?_
  -- clearing denominators in the minimal polynomial of `y` gives a relation, which `φ` divides
  let q := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial k)) (minpoly k⟮x⟯ y)
  have hq0 : equivMvPolynomial k q ≠ 0 := (map_ne_zero_iff _ (equivMvPolynomial k).injective).2 <|
    IsFractionRing.integerNormalization_eq_zero_iff.not.2 <|
      minpoly.ne_zero (IsAlgebraic.isIntegral ⟨_, hmap, hroot⟩)
  have hq : aeval ![x, y] (equivMvPolynomial k q) = 0 := by
    rw [← hev, Polynomial.aeval_def, Polynomial.eval₂_map]
    exact IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors (Polynomial k))
      (algebraMap k⟮x⟯ F) (minpoly k⟮x⟯ y) (minpoly.aeval k⟮x⟯ y)
  obtain ⟨r, hr⟩ : φ ∣ equivMvPolynomial k q := Ideal.mem_span_singleton.1 <| by
    rw [← ker_aeval_eq_span_singleton_of_irreducible hφ hx h]
    exact RingHom.mem_ker.2 hq
  calc φ.degreeOf 1 ≤ (equivMvPolynomial k q).degreeOf 1 := by
        rw [hr, degreeOf_mul_eq hφ.ne_zero (right_ne_zero_of_mul (hr ▸ hq0))]
        exact Nat.le_add_right _ _
    _ = q.natDegree := degreeOf_one_equivMvPolynomial q
    _ ≤ (minpoly k⟮x⟯ y).natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦
        (IsFractionRing.coeff_integerNormalization_eq_zero_iff _ n).2 <|
          Polynomial.coeff_eq_zero_of_natDegree_lt hn

/-- **The degree in `X₀` of an irreducible relation.** If `y` is transcendental over `k` and
`φ(x, y) = 0` for an irreducible `φ ∈ k[X₀, X₁]`, then `x` has degree `deg_{X₀} φ` over `k(y)`. -/
theorem _root_.Irreducible.natDegree_minpoly_adjoin_eq_degreeOf_zero (hφ : Irreducible φ)
    (hy : Transcendental k y) (h : aeval ![x, y] φ = 0) :
    (minpoly k⟮y⟯ x).natDegree = φ.degreeOf 0 :=
  ((irreducible_rename_swap hφ).natDegree_minpoly_adjoin_eq_degreeOf_one hy
    ((aeval_rename_swap φ x y).trans h)).trans
      (degreeOf_rename_of_injective (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 0)

/-- **An algebraic dependence is given by an irreducible polynomial.** If `y` is algebraic over
`k(x)`, then `φ(x, y) = 0` for some irreducible `φ ∈ k[X₀, X₁]`. -/
theorem _root_.IsAlgebraic.exists_irreducible_aeval_eq_zero (hy : IsAlgebraic k⟮x⟯ y) :
    ∃ φ : MvPolynomial (Fin 2) k, Irreducible φ ∧ aeval ![x, y] φ = 0 := by
  obtain ⟨p, hp, h⟩ := hy.exists_isPrimitive_aevalAeval_eq_zero
  -- the relations of `(x, y)` form a nonzero prime ideal, which contains a prime element
  let ev : MvPolynomial (Fin 2) k →+* F := aeval (R := k) ![x, y]
  have hker : RingHom.ker ev ≠ ⊥ := fun hbot ↦ hp.ne_zero <| by
    have hmem : equivMvPolynomial k p ∈ RingHom.ker ev :=
      RingHom.mem_ker.2 ((aeval_equivMvPolynomial_eq_aevalAeval p x y).trans h)
    rwa [hbot, Ideal.mem_bot, map_eq_zero_iff _ (AlgEquiv.injective _)] at hmem
  obtain ⟨φ, hφ, hprime⟩ := (RingHom.ker_isPrime ev).exists_mem_prime_of_ne_bot hker
  exact ⟨φ, hprime.irreducible, hφ⟩

/-- **The irreducible relation between two functions, with its bidegree.** Two elements `x` and `y`
of an algebraic function field `F / k` of one variable, one of them transcendental over `k`, satisfy
`φ(x, y) = 0` for an irreducible `φ ∈ k[X₀, X₁]` of degree at most `[F : k(x)]` in `X₁` and at most
`[F : k(y)]` in `X₀`. The degree of an infinite extension counts as `0`. -/
theorem IsFunctionField.exists_irreducible_aeval_eq_zero_degreeOf_le (hF : IsFunctionField k F)
    (hxy : Transcendental k x ∨ Transcendental k y) :
    ∃ φ : MvPolynomial (Fin 2) k, Irreducible φ ∧ aeval ![x, y] φ = 0 ∧
      φ.degreeOf 1 ≤ Module.finrank k⟮x⟯ F ∧ φ.degreeOf 0 ≤ Module.finrank k⟮y⟯ F := by
  -- the case where the second function is transcendental
  have key {u v : F} (hv : Transcendental k v) :
      ∃ φ : MvPolynomial (Fin 2) k, Irreducible φ ∧ aeval ![u, v] φ = 0 ∧
        φ.degreeOf 1 ≤ Module.finrank k⟮u⟯ F ∧ φ.degreeOf 0 ≤ Module.finrank k⟮v⟯ F := by
    have := hF.finiteDimensional_adjoin hv
    suffices H : ∃ φ : MvPolynomial (Fin 2) k, Irreducible φ ∧ aeval ![u, v] φ = 0 ∧
        φ.degreeOf 1 ≤ Module.finrank k⟮u⟯ F by
      obtain ⟨φ, hφ, h, h1⟩ := H
      exact ⟨φ, hφ, h, h1, (hφ.natDegree_minpoly_adjoin_eq_degreeOf_zero hv h).ge.trans
        (minpoly.natDegree_le u)⟩
    by_cases hu : IsAlgebraic k u
    · -- the relation is the minimal polynomial of `u`, a polynomial in `X₀`
      have hp := Polynomial.prime_C_iff.mpr (minpoly.irreducible hu.isIntegral).prime
      refine ⟨equivMvPolynomial k (Polynomial.C (minpoly k u)),
        (MulEquiv.irreducible_iff (equivMvPolynomial k)).mpr hp.irreducible, ?_, ?_⟩
      · rw [aeval_equivMvPolynomial_eq_aevalAeval, Polynomial.aevalAeval_C, minpoly.aeval]
      · rw [degreeOf_one_equivMvPolynomial, Polynomial.natDegree_C]
        exact Nat.zero_le _
    · have hu' : Transcendental k u := not_isAlgebraic_iff.mp hu
      have := hF.finiteDimensional_adjoin hu'
      obtain ⟨φ, hφ, h⟩ :=
        (Algebra.IsAlgebraic.isAlgebraic (R := k⟮u⟯) v).exists_irreducible_aeval_eq_zero
      exact ⟨φ, hφ, h, (hφ.natDegree_minpoly_adjoin_eq_degreeOf_one hu' h).ge.trans
        (minpoly.natDegree_le v)⟩
  rcases hxy with hx | hy
  · -- otherwise exchange the two functions and the two variables
    obtain ⟨φ, hφ, h, h1, h0⟩ := key (u := y) hx
    have hdeg (i : Fin 2) :
        (rename (Equiv.swap 0 1) φ).degreeOf (Equiv.swap 0 1 i) = φ.degreeOf i :=
      degreeOf_rename_of_injective (Equiv.injective _) i
    exact ⟨rename (Equiv.swap 0 1) φ, irreducible_rename_swap hφ,
      (aeval_rename_swap φ y x).trans h, (hdeg 0).le.trans h0, (hdeg 1).le.trans h1⟩
  · exact key hy

end TauCeti
