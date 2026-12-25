/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.FieldTheory.FunctionField.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
import TauCeti.Algebra.Polynomial.Bivariate.DegreeOf
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# The bidegree of the relation between two functions

Let `x` and `y` be elements of a field `F` over `k`, with `x` transcendental and `y` algebraic over
`k(x)`. Then `x` and `y` satisfy an irreducible polynomial relation `φ(x, y) = 0`, with
`φ ∈ k[X₀, X₁]`. By Gauss's lemma `φ(x, X₁)` stays irreducible over `k(x)`, so up to a unit it is
the minimal polynomial of `y`, and the degree of `φ` in `X₁` is the degree of `y` over `k(x)`.
Exchanging the variables, the degree of `φ` in `X₀` is the degree of `x` over `k(y)` when `y` is
transcendental too.

In an algebraic function field `F / k` of one variable both degrees are bounded by field degrees:
two transcendental functions `x` and `y` satisfy an irreducible relation whose degree in `X₁` is at
most `[F : k(x)]` and whose degree in `X₀` is at most `[F : k(y)]`.

## Main results

* `TauCeti.irreducible_map_algebraMap_of_aeval_eq_zero`: an irreducible relation `φ(x, y) = 0`
  stays irreducible as a polynomial in `X₁` over the field `k(x)`.
* `TauCeti.natDegree_minpoly_adjoin_eq_degreeOf_one`,
  `TauCeti.natDegree_minpoly_adjoin_eq_degreeOf_zero`: the degrees of an irreducible relation in
  its two variables are the degrees of `y` over `k(x)` and of `x` over `k(y)`.
* `TauCeti.exists_irreducible_aeval_eq_zero`: if `y` is algebraic over `k(x)`, then `x` and `y`
  satisfy an irreducible relation.
* `TauCeti.IsFunctionField.exists_irreducible_aeval_eq_zero_degreeOf_le`: the relation between two
  transcendental functions of a function field, with both degrees bounded.

## References

* S. Lang, *Algebra*, 3rd ed., GTM 211, Springer, 2002, Chapter IV, §2 (Gauss's lemma).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009, §1.1.
-/

public section

open MvPolynomial
open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {φ : MvPolynomial (Fin 2) k} {x y : F}

/-- **Gauss's lemma for a plane curve.** Let `K ⊆ F` be a fraction field of `k[X]`, and let `x ∈ F`
be the image of `X`. If `φ(x, y) = 0` for an irreducible `φ ∈ k[X₀, X₁]`, then `φ`, read as a
polynomial in `X₁` over `k[X₀]`, stays irreducible over `K`. The equation rules out the irreducible
`φ ∈ k[X₀]`, which become units over `K`. -/
theorem irreducible_map_algebraMap_of_aeval_eq_zero {K : Type*} [Field K] [Algebra k K]
    [Algebra (Polynomial k) K] [IsScalarTower k (Polynomial k) K] [IsFractionRing (Polynomial k) K]
    [Algebra K F] [IsScalarTower k K F] (hφ : Irreducible φ)
    (h : aeval ![algebraMap K F (algebraMap (Polynomial k) K Polynomial.X), y] φ = 0) :
    Irreducible (((Polynomial.Bivariate.equivMvPolynomial k).symm φ).map
      (algebraMap (Polynomial k) K)) := by
  set e := Polynomial.Bivariate.equivMvPolynomial k
  have hφ' : Irreducible (e.symm φ) := (MulEquiv.irreducible_iff e).mp (by simpa using hφ)
  -- `φ` has positive degree in `X₁`: a nonzero `φ ∈ k[X₀]` cannot vanish at `x`
  have hdeg : (e.symm φ).natDegree ≠ 0 := fun h0 ↦ by
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp h0
    rw [← e.apply_symm_apply φ, ← Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial, ← ha,
      Polynomial.map_C, Polynomial.aeval_C, map_eq_zero_iff _ (algebraMap K F).injective,
      map_eq_zero_iff _ (IsFractionRing.injective (Polynomial k) K)] at h
    exact hφ'.ne_zero (by rw [← ha, h, map_zero])
  exact (hφ'.isPrimitive hdeg).irreducible_iff_irreducible_map_fraction_map.mp hφ'

/-- **The degree in `X₁` of an irreducible relation.** If `x` is transcendental over `k` and
`φ(x, y) = 0` for an irreducible `φ ∈ k[X₀, X₁]`, then `y` has degree `deg_{X₁} φ` over `k(x)`. -/
theorem natDegree_minpoly_adjoin_eq_degreeOf_one (hφ : Irreducible φ) (hx : Transcendental k x)
    (h : aeval ![x, y] φ = 0) : (minpoly k⟮x⟯ y).natDegree = φ.degreeOf 1 := by
  -- `k(x)` is a fraction field of `k[X]`, with `X ↦ x`
  let _ : Algebra (Polynomial k) k⟮x⟯ :=
    (Polynomial.aeval (IntermediateField.AdjoinSimple.gen k x)).toAlgebra
  have : IsFractionRing (Polynomial k) k⟮x⟯ := hx.isFractionRing_adjoin_simple
  have : IsScalarTower k (Polynomial k) k⟮x⟯ := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have hX : algebraMap k⟮x⟯ F (algebraMap (Polynomial k) k⟮x⟯ Polynomial.X) = x := by
    simp [RingHom.algebraMap_toAlgebra]
  rw [← hX] at h
  -- `φ(x, X₁)` is irreducible over `k(x)` with root `y`, so it is associated to the minimal
  -- polynomial of `y`
  have hirr := irreducible_map_algebraMap_of_aeval_eq_zero hφ h
  rw [← (Polynomial.Bivariate.equivMvPolynomial k).apply_symm_apply φ,
    ← Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial] at h
  have hy : IsIntegral k⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, hirr.ne_zero, h⟩
  rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated
      ((minpoly.irreducible hy).associated_of_dvd hirr (minpoly.dvd _ _ h))),
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial k) k⟮x⟯),
    Polynomial.Bivariate.natDegree_equivMvPolynomial_symm_eq_degreeOf]

/-- **The degree in `X₀` of an irreducible relation.** If `y` is transcendental over `k` and
`φ(x, y) = 0` for an irreducible `φ ∈ k[X₀, X₁]`, then `x` has degree `deg_{X₀} φ` over `k(y)`. -/
theorem natDegree_minpoly_adjoin_eq_degreeOf_zero (hφ : Irreducible φ) (hy : Transcendental k y)
    (h : aeval ![x, y] φ = 0) : (minpoly k⟮y⟯ x).natDegree = φ.degreeOf 0 := by
  -- exchange the two variables
  let σ := Equiv.swap (0 : Fin 2) 1
  have hσ : Irreducible (rename σ φ) := (MulEquiv.irreducible_iff (renameEquiv k σ)).mpr hφ
  have h' : aeval ![y, x] (rename σ φ) = 0 := by
    rw [aeval_rename, ← h]
    congr 2
    ext i
    fin_cases i <;> simp [σ]
  rw [natDegree_minpoly_adjoin_eq_degreeOf_one hσ hy h',
    ← degreeOf_rename_of_injective σ.injective 0, Equiv.swap_apply_left]

/-- **An algebraic dependence is given by an irreducible polynomial.** If `x` is transcendental
over `k` and `y` is algebraic over `k(x)`, then `φ(x, y) = 0` for some irreducible
`φ ∈ k[X₀, X₁]`. -/
theorem exists_irreducible_aeval_eq_zero (hx : Transcendental k x) (hy : IsAlgebraic k⟮x⟯ y) :
    ∃ φ : MvPolynomial (Fin 2) k, Irreducible φ ∧ aeval ![x, y] φ = 0 := by
  -- `k(x)` is a fraction field of `k[X]`, with `X ↦ x`
  let _ : Algebra (Polynomial k) k⟮x⟯ :=
    (Polynomial.aeval (IntermediateField.AdjoinSimple.gen k x)).toAlgebra
  have : IsFractionRing (Polynomial k) k⟮x⟯ := hx.isFractionRing_adjoin_simple
  let _ : Algebra (Polynomial k) F := (Polynomial.aeval x).toAlgebra
  have : IsScalarTower (Polynomial k) k⟮x⟯ F := .of_algebraMap_eq fun p ↦ by
    simp [RingHom.algebraMap_toAlgebra, ← Polynomial.aeval_algebraMap_apply]
  have : IsScalarTower k (Polynomial k) F := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  -- clear denominators in an equation of `y` over `k(x)`
  obtain ⟨p, hp0, hp⟩ := (IsFractionRing.isAlgebraic_iff (Polynomial k) k⟮x⟯ F).mpr hy
  -- so the relations of `(x, y)` form a nonzero prime ideal, which contains a prime element
  let ev : MvPolynomial (Fin 2) k →+* F := aeval (R := k) ![x, y]
  have hker : RingHom.ker ev ≠ ⊥ := fun hbot ↦ hp0 <| by
    have hmem : Polynomial.Bivariate.equivMvPolynomial k p ∈ RingHom.ker ev := by
      rw [RingHom.mem_ker, ← hp, ← Polynomial.Bivariate.aeval_equivMvPolynomial]
      simp [ev, RingHom.algebraMap_toAlgebra]
    rwa [hbot, Ideal.mem_bot, map_eq_zero_iff _ (AlgEquiv.injective _)] at hmem
  obtain ⟨φ, hφ, hprime⟩ := (RingHom.ker_isPrime ev).exists_mem_prime_of_ne_bot hker
  exact ⟨φ, hprime.irreducible, hφ⟩

/-- **The relation between two functions, with its bidegree.** Two transcendental elements `x` and
`y` of an algebraic function field `F / k` of one variable satisfy `φ(x, y) = 0` for an irreducible
`φ ∈ k[X₀, X₁]` of degree at most `[F : k(x)]` in `X₁` and at most `[F : k(y)]` in `X₀`. -/
theorem IsFunctionField.exists_irreducible_aeval_eq_zero_degreeOf_le (hF : IsFunctionField k F)
    (hx : Transcendental k x) (hy : Transcendental k y) :
    ∃ φ : MvPolynomial (Fin 2) k, Irreducible φ ∧ aeval ![x, y] φ = 0 ∧
      φ.degreeOf 1 ≤ Module.finrank k⟮x⟯ F ∧ φ.degreeOf 0 ≤ Module.finrank k⟮y⟯ F := by
  have := hF.finiteDimensional_adjoin hx
  have := hF.finiteDimensional_adjoin hy
  obtain ⟨φ, hφ, h⟩ := exists_irreducible_aeval_eq_zero hx (Algebra.IsAlgebraic.isAlgebraic y)
  exact ⟨φ, hφ, h, natDegree_minpoly_adjoin_eq_degreeOf_one hφ hx h ▸ minpoly.natDegree_le y,
    natDegree_minpoly_adjoin_eq_degreeOf_zero hφ hy h ▸ minpoly.natDegree_le x⟩

end TauCeti
