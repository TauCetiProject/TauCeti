/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.LatticePoint.Diophantine.Denominator
public import TauCeti.Combinatorics.Enumerative.LatticePoint.Level
public import TauCeti.RingTheory.PowerSeries.Rational
import TauCeti.Algebra.Group.Submonoid.PositiveDegree
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Counting the solutions of a linear homogeneous Diophantine system by level

Let `E_Φ` be the monoid of the vectors `α : ι → ℕ` with `Φ α = 0`, and let `Ē_Φ` be the set of
those with all coordinates positive. An integer vector `a : ι → ℤ` grades them by the level
`L(α) = ∑ᵢ aᵢ αᵢ`. The level series of `E_Φ` and of `Ē_Φ` count their elements by level. Their
products with `∏ (1 - λ^(L(β)))`, over the finitely many completely fundamental solutions `β`, are
polynomials. If the grading is positive, that is, if every nonzero
solution has positive level, then this denominator has constant coefficient `1`. Both level series
are rational for every grading: if it is not positive, then every level `r > 0` is empty or
infinite, and infinite levels count as `0`.

This is the specialization `xᵢ ↦ λ^(aᵢ)` of Stanley's denominator theorem. Unlike
`∏ (1 - x^β)` in several variables, the product `∏ (1 - λ^(L(β)))` need not be the least
denominator. For the equation `α₁ + α₂ = 2 α₃` the completely fundamental solutions are `(2, 0, 1)`
and `(0, 2, 1)`. Graded by `α₁ + 2 α₂` they have levels `2` and `4`, and
the level series of `E_Φ` is `(1 + λ³) / ((1 - λ²)(1 - λ⁴))`, where the factor `1 + λ` cancels.

## Main definitions

* `Matrix.levelDenominator Φ a R`: the polynomial `∏ (1 - λ^(L(β)))` over `R`.

## Main results

* `Matrix.finite_level_iff`: the grading is positive, and there is a nonzero solution, exactly when
  the level sets are finite and some level `r > 0` occurs.
* `Matrix.exists_levelSeries_solutionMonoid_mul_levelDenominator_eq_coe`,
  `Matrix.exists_levelSeries_positiveSolutions_mul_levelDenominator_eq_coe`: it is a denominator of
  the level series of `E_Φ` and of `Ē_Φ`.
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
`L` is the level for the grading `a`. It is a denominator of the level series of the solution monoid
(`Matrix.exists_levelSeries_solutionMonoid_mul_levelDenominator_eq_coe`). A factor with `L(β) ≤ 0`
is `0`, so the product is of interest only if the grading is positive at the nonzero solutions. -/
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
the completely fundamental solutions `β`. The product is nonzero if the grading is positive
(`Matrix.levelDenominator_ne_zero`). -/
theorem exists_levelSeries_solutionMonoid_mul_levelDenominator_eq_coe :
    ∃ P : R[X],
      levelSeries R a (Φ.solutionMonoid : Set (ι → ℕ)) * (Φ.levelDenominator a R : PowerSeries R) =
        P :=
  (Φ.exists_genFun_solutionMonoid_mul_solutionDenominator_eq_coe R).elim fun _ =>
    exists_levelSeries_mul_levelDenominator_eq_coe a

/-- **Stanley's denominator theorem along a grading**, for the solutions of `Φ α = 0` in positive
integers: their level series multiplied by `∏ (1 - λ^(L(β)))` is a polynomial, for the product over
the completely fundamental solutions `β`. The product is nonzero if the grading is positive
(`Matrix.levelDenominator_ne_zero`). -/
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

theorem levelDenominator_ne_zero [Nontrivial R] : Φ.levelDenominator a R ≠ 0 := fun h => by
  simpa [h] using coeff_zero_levelDenominator R ha

end Positive

variable {Φ a} in
/-- Let `G` be a set of solutions that is stable under addition of solutions. If the grading is not
positive, then every level set of `G` for a level `r > 0` is empty or infinite, so the level series
is constant, as infinite levels count as `0`. -/
private theorem isRational_levelSeries {G : Set (ι → ℕ)} (hG : G ⊆ Φ.solutionMonoid)
    (hadd : ∀ α ∈ Φ.solutionMonoid, ∀ γ ∈ G, α + γ ∈ G)
    (h : ∃ P : R[X], levelSeries R a G * (Φ.levelDenominator a R : PowerSeries R) = P) :
    (levelSeries R a G).IsRational := by
  by_cases ha : ∀ α ∈ Φ.solutionMonoid, α ≠ 0 → 0 < level a α
  · obtain ⟨P, hP⟩ := h
    exact PowerSeries.isRational_def.2 ⟨P, _, by simp [coeff_zero_levelDenominator R ha], hP⟩
  · have hzero (r : ℕ) (hr : r ≠ 0) : levelCount a G r = 0 := by
      rw [levelCount_def, Nat.card_eq_zero, ← not_nonempty_iff, ← not_finite_iff_infinite,
        ← not_and_or]
      rintro ⟨⟨γ, hγ, hγr⟩, hfin⟩
      -- Translation by `γ` embeds the solutions of level `0` into the elements of `G` of level `r`.
      have h0 : {α | α ∈ Φ.solutionMonoid ∧ level a α = 0}.Finite :=
        (Set.Finite.preimage (add_left_injective γ).injOn (Set.toFinite {α | α ∈ G ∧
          level a α = r})).subset fun α hα => ⟨hadd α hα.1 γ hγ, by simp [hα.2, hγr]⟩
      exact ha fun α hα hα0 => AddSubmonoid.pos_of_finite_degree_eq_zero (level a) h0
        ⟨γ, hG hγ, by lia⟩ hα hα0
    obtain ⟨Q, -, hQ⟩ := PowerSeries.exists_degree_lt_coe_eq (levelSeries R a G) (d₀ := 1)
      fun r hr => by rw [coeff_levelSeries, hzero r (by lia), Nat.cast_zero]
    exact hQ ▸ PowerSeries.isRational_coe Q

/-- The level series of the solutions of `Φ α = 0` in natural numbers is rational, where
levels with infinitely many solutions count as `0`. -/
theorem isRational_levelSeries_solutionMonoid :
    (levelSeries R a (Φ.solutionMonoid : Set (ι → ℕ))).IsRational :=
  isRational_levelSeries R subset_rfl (fun _ hα _ hγ => add_mem hα hγ)
    (Φ.exists_levelSeries_solutionMonoid_mul_levelDenominator_eq_coe a R)

/-- The level series of the solutions of `Φ α = 0` in positive integers is rational, where
levels with infinitely many solutions count as `0`. -/
theorem isRational_levelSeries_positiveSolutions :
    (levelSeries R a Φ.positiveSolutions).IsRational :=
  isRational_levelSeries R Φ.positiveSolutions_subset_solutionMonoid
    (fun _ hα _ hγ => add_mem_positiveSolutions hα hγ)
    (Φ.exists_levelSeries_positiveSolutions_mul_levelDenominator_eq_coe a R)

end Matrix
