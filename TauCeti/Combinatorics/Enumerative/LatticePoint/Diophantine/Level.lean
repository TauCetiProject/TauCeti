/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.LatticePoint.Diophantine.Denominator
public import TauCeti.Combinatorics.Enumerative.LatticePoint.Level
import TauCeti.Algebra.Group.Submonoid.PositiveDegree
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.RingTheory.MvPowerSeries.Basic

/-!
# Counting the solutions of a linear homogeneous Diophantine system by level

Let `E_Φ` be the monoid of the vectors `α : ι → ℕ` with `Φ α = 0`, and let `Ē_Φ` be the set of
those with all coordinates positive. An integer vector `a : ι → ℤ` grades them by the level
`L(α) = ∑ᵢ aᵢ αᵢ`. The level series of `E_Φ` and of `Ē_Φ` count their elements by level. Their
products with `∏ (1 - λ^(L(β)))`, over the finitely many completely fundamental solutions `β`, are
polynomials, where a factor with `L(β) ≤ 0` is understood to be `0`. If the grading is positive,
that is, if every nonzero solution has positive level, then the product `∏ (1 - λ^(L(β)))` has
constant coefficient `1`, so it is a denominator of both level series. Both level series are
rational for every grading, where levels with infinitely many elements count as `0`.

For a positive grading this is the specialization `xᵢ ↦ λ^(aᵢ)` of Stanley's denominator theorem.
Unlike `∏ (1 - x^β)` in several variables, the product `∏ (1 - λ^(L(β)))` need not be the least
denominator. For the equation `α₁ + α₂ = 2 α₃` the completely fundamental solutions are `(2, 0, 1)`
and `(0, 2, 1)`. Graded by `α₁ + 2 α₂` they have levels `2` and `4`, and
the level series of `E_Φ` is `(1 + λ³) / ((1 - λ²)(1 - λ⁴))`, where the factor `1 + λ` cancels.

## Main definitions

* `Matrix.levelDenominator Φ a R`: the polynomial `∏ (1 - λ^(L(β)))` over `R`.

## Main results

* `Matrix.finite_level_iff`: the grading is positive, and there is a nonzero solution, exactly when
  the level sets are finite and some level `r > 0` occurs.
* `Matrix.exists_levelSeries_solutionMonoid_mul_levelDenominator_eq_coe`,
  `Matrix.exists_levelSeries_positiveSolutions_mul_levelDenominator_eq_coe`: the products of the
  level series of `E_Φ` and of `Ē_Φ` with `∏ (1 - λ^(L(β)))` are polynomials, for every grading.
* `Matrix.coeff_zero_levelDenominator`: for a positive grading, `∏ (1 - λ^(L(β)))` has constant
  coefficient `1`.
* `Matrix.isRational_levelSeries`: the level series of a set that is stable under addition of
  solutions is rational if its product with `∏ (1 - λ^(L(β)))` is a polynomial.
* `Matrix.isRational_levelSeries_solutionMonoid`, `Matrix.isRational_levelSeries_positiveSolutions`:
  both level series are rational.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5, Theorem 4.5.11 and Lemma 4.5.17.
* C. Defant, the repository `AxiomMath/EnumerativeCombinatorics`
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. Its file
  `EnumerativeCombinatorics/Polyhedral/SolutionReciprocity.lean` has the corresponding results
  `levelGF_eq_specRat` and `posSolSet_levelSeries_eq_specRat` over `ℤ`, for the two sets of
  solutions.
-/

public section

open Finset Polynomial TauCeti

namespace Matrix

variable {κ ι : Type*} [Fintype ι] (Φ : Matrix κ ι ℤ) (a : ι → ℤ)

/-! ### Finite level sets -/

/-- There are finitely many solutions of each level `r ≥ 0`, and one of positive level, if and only
if there is a nonzero solution and every nonzero solution has positive level. -/
theorem finite_level_iff :
    ((∀ r : ℕ, {α | α ∈ Φ.solutionMonoid ∧ level a α = r}.Finite) ∧
        ∃ r : ℕ, 0 < r ∧ {α | α ∈ Φ.solutionMonoid ∧ level a α = r}.Nonempty) ↔
      (∀ α ∈ Φ.solutionMonoid, α ≠ 0 → 0 < level a α) ∧ Φ.solutionMonoid ≠ ⊥ :=
  (fg_solutionMonoid Φ).finite_degree_eq_iff (level a)

variable (R : Type*) [CommRing R]

/-! ### The denominator -/

/-- The product `∏ (1 - λ^(L(β)))` over the completely fundamental solutions `β` of `Φ α = 0`, where
`L` is the level for the grading `a`. A factor with `L(β) ≤ 0` is `0`. If the grading is positive at
the nonzero solutions, then the product has constant coefficient `1`
(`Matrix.coeff_zero_levelDenominator`), and it is a denominator of the level series of the solution
monoid (`Matrix.exists_levelSeries_solutionMonoid_mul_levelDenominator_eq_coe`). -/
noncomputable def levelDenominator : R[X] :=
  ∏ β ∈ (finite_setOf_isCompletelyFundamental_solutionMonoid Φ).toFinset,
    (1 - X ^ (level a β).toNat)

variable {Φ} in
/-- The denominator is the product of the factors `1 - λ^(L(β))` over any finite set `s` consisting
of the completely fundamental solutions `β`. -/
theorem levelDenominator_eq_prod {s : Finset (ι → ℕ)}
    (hs : ∀ β, β ∈ s ↔ IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β) :
    Φ.levelDenominator a R = ∏ β ∈ s, (1 - X ^ (level a β).toNat) :=
  prod_congr (Finset.ext fun β => by simp [hs]) fun _ _ => rfl

/-- The denominator is defined over `ℤ`, and so is compatible with change of coefficients. -/
@[simp]
theorem map_levelDenominator {S : Type*} [CommRing S] (f : R →+* S) :
    (Φ.levelDenominator a R).map f = Φ.levelDenominator a S := by
  simp [levelDenominator, Polynomial.map_prod]

/-! ### The level series -/

variable {Φ R} in
/-- Let `G` be a set of vectors whose generating function multiplied by `∏ (1 - x^β)` is a
polynomial, for the product over the completely fundamental solutions `β` of `Φ α = 0`. Then its
level series multiplied by `∏ (1 - λ^(L(β)))` is a polynomial. By
`Matrix.exists_genFun_mul_solutionDenominator_eq_coe` this applies to the solutions `α ≥ w`, for
every vector `w` of lower bounds. -/
theorem exists_levelSeries_mul_levelDenominator_eq_coe {G : Set (ι → ℕ)} {P : MvPolynomial ι R}
    (h : MvPowerSeries.genFun R G * (Φ.solutionDenominator R : MvPowerSeries ι R) = P) :
    ∃ Q : R[X], levelSeries R a G * (Φ.levelDenominator a R : PowerSeries R) = Q := by
  refine exists_levelSeries_mul_prod_eq_coe a (P := P) ?_
  rw [← h, solutionDenominator_eq_prod R
    (s := (finite_setOf_isCompletelyFundamental_solutionMonoid Φ).toFinset) (by simp),
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
  simp [MvPolynomial.coe_sub]

/-- **Stanley's denominator theorem along a grading**, for the solutions of `Φ α = 0` in natural
numbers: their level series multiplied by `∏ (1 - λ^(L(β)))` is a polynomial, for the product over
the completely fundamental solutions `β`. If the grading is positive, then the product has
constant coefficient `1` (`Matrix.coeff_zero_levelDenominator`), so it is a denominator. -/
theorem exists_levelSeries_solutionMonoid_mul_levelDenominator_eq_coe :
    ∃ P : R[X],
      levelSeries R a (Φ.solutionMonoid : Set (ι → ℕ)) * (Φ.levelDenominator a R : PowerSeries R) =
        P :=
  (Φ.exists_genFun_solutionMonoid_mul_solutionDenominator_eq_coe R).elim fun _ =>
    exists_levelSeries_mul_levelDenominator_eq_coe a

/-- **Stanley's denominator theorem along a grading**, for the solutions of `Φ α = 0` in positive
integers: their level series multiplied by `∏ (1 - λ^(L(β)))` is a polynomial, for the product over
the completely fundamental solutions `β`. If the grading is positive, then the product has
constant coefficient `1` (`Matrix.coeff_zero_levelDenominator`), so it is a denominator. -/
theorem exists_levelSeries_positiveSolutions_mul_levelDenominator_eq_coe :
    ∃ P : R[X],
      levelSeries R a Φ.positiveSolutions * (Φ.levelDenominator a R : PowerSeries R) = P :=
  (Φ.exists_genFun_positiveSolutions_mul_solutionDenominator_eq_coe R).elim fun _ =>
    exists_levelSeries_mul_levelDenominator_eq_coe a

/-! ### Positive gradings and rationality -/

section Positive

variable {Φ a} (ha : ∀ α ∈ Φ.solutionMonoid, α ≠ 0 → 0 < level a α)
include ha

/-- For a positive grading the denominator has constant coefficient `1`; in particular it is
invertible as a power series. -/
theorem coeff_zero_levelDenominator : (Φ.levelDenominator a R).coeff 0 = 1 := by
  rw [levelDenominator, coeff_zero_prod]
  refine prod_eq_one fun β hβ => ?_
  have hβ := (Set.Finite.mem_toFinset _).1 hβ
  have hL : 0 ≠ (level a β).toNat := by lia [ha β hβ.mem hβ.ne_zero]
  simp [coeff_X_pow, hL]

/-- For a positive grading the denominator is nonzero over every nontrivial ring. -/
theorem levelDenominator_ne_zero [Nontrivial R] : Φ.levelDenominator a R ≠ 0 := fun h => by
  simpa [h] using coeff_zero_levelDenominator R ha

end Positive

variable {Φ a} in
/-- **Rationality of level series**: let `G` be a set of vectors that is stable under addition of
solutions of `Φ α = 0`, and suppose that its level series multiplied by `∏ (1 - λ^(L(β)))` is a
polynomial. Then the level series of `G` is rational, where levels with infinitely many elements
count as `0`. No positivity of the grading is needed: if it is not positive, then the polynomial
identity carries no information, and the series is rational by
`TauCeti.isRational_levelSeries_of_add_mem`.

For every vector `w` of lower bounds this applies to the set of the solutions `α ≥ w`, by
`Matrix.exists_genFun_mul_solutionDenominator_eq_coe` and
`Matrix.exists_levelSeries_mul_levelDenominator_eq_coe`. -/
theorem isRational_levelSeries {G : Set (ι → ℕ)}
    (hadd : ∀ α ∈ Φ.solutionMonoid, ∀ γ ∈ G, α + γ ∈ G)
    (h : ∃ P : R[X], levelSeries R a G * (Φ.levelDenominator a R : PowerSeries R) = P) :
    (levelSeries R a G).IsRational := by
  by_cases! ha : ∀ α ∈ Φ.solutionMonoid, α ≠ 0 → 0 < level a α
  · obtain ⟨P, hP⟩ := h
    exact PowerSeries.isRational_def.2 ⟨P, _, by simp [coeff_zero_levelDenominator R ha], hP⟩
  · obtain ⟨α, hα, hα0, hαL⟩ := ha
    exact isRational_levelSeries_of_add_mem R hα0 hαL (hadd α hα)

/-- The level series of the solutions of `Φ α = 0` in natural numbers is rational, where
levels with infinitely many solutions count as `0`. -/
theorem isRational_levelSeries_solutionMonoid :
    (levelSeries R a (Φ.solutionMonoid : Set (ι → ℕ))).IsRational :=
  isRational_levelSeries R (fun _ hα _ hγ => add_mem hα hγ)
    (Φ.exists_levelSeries_solutionMonoid_mul_levelDenominator_eq_coe a R)

/-- The level series of the solutions of `Φ α = 0` in positive integers is rational, where
levels with infinitely many solutions count as `0`. -/
theorem isRational_levelSeries_positiveSolutions :
    (levelSeries R a Φ.positiveSolutions).IsRational :=
  isRational_levelSeries R (fun _ hα _ hγ => add_mem_positiveSolutions hα hγ)
    (Φ.exists_levelSeries_positiveSolutions_mul_levelDenominator_eq_coe a R)

end Matrix
