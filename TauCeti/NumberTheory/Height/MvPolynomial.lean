/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Polynomial.Basic
public import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
public import TauCeti.Algebra.MvPolynomial.Rename
public import TauCeti.Algebra.MvPolynomial.Variables
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.House
public import TauCeti.RingTheory.MvPolynomial.Abv.Coeff
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
public import TauCeti.RingTheory.MvPolynomial.Box
public import TauCeti.NumberTheory.Height.Arakelov.Basic
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.Arakelov.Comparison
import TauCeti.NumberTheory.Height.NumberField

/-!
# Projective coefficient heights of multivariate polynomials

The height of a multivariate polynomial is the native projective height of its finitely
supported coefficient vector. The variables may form an infinite type: only the finitely
many nonzero coefficients contribute. Nonzero scalar multiplication, injective variable
renaming, and placement of a univariate polynomial in one coordinate preserve the height.
These comparisons allow auxiliary polynomials to be handled in their natural variable types.

The normalization is relative to the admissible family of absolute values of the field.
In particular, constant polynomials, the zero polynomial, and all polynomials in an empty variable
type have multiplicative height one (`mulHeight_eq_one_of_isEmpty`, `logHeight_eq_zero_of_isEmpty`).
For polynomials over number fields, `logHeight_eq_of_numberField` expresses the height
as a sum of local logarithmic sup norms, with complex-place multiplicity two, and
`mulHeight_le_pow_finrank_of_house_le` / `logHeight_le_finrank_mul_log_of_house_le` bound the
height of a polynomial whose nonzero coefficients are algebraic integers of bounded house.

There is no bound for the height of a sum of polynomials in terms of the heights of its terms,
so the height of a determinant of a matrix of polynomials is bounded place by place.
`Matrix.mulHeight_det_le` and `Matrix.logHeight_det_le` do this for an `n × n` matrix whose
entries have partial degrees at most `d j` and coefficients dominated by those of one polynomial
`P`, up to a factor `C` at the archimedean absolute values:
`h(det A) ≤ n h(P) + totalWeight K * (log n! + n (∑ j, d j * log 2 + log C))`.
This applies to the generalized Wronskians of Hasse derivatives of `P` in Roth's lemma:
`MvPolynomial.logHeight_det_hasseDeriv_le` bounds the height of any `n × n` determinant of Hasse
derivatives of `P` by `n h(P) + totalWeight K * (log n! + 2 n ∑ j, d j * log 2)`, while for a
single derivative `MvPolynomial.mulHeight_hasseDeriv_le` and `MvPolynomial.logHeight_hasseDeriv_le`
bound `H(∂^I P)` by `(2 ^ P.totalDegree) ^ totalWeight K * H(P)` without assuming `σ` is finite.
More generally, `MvPolynomial.mulHeight_le_of_abv_coeff_le` and
`MvPolynomial.logHeight_le_of_mulHeight_le` compare
the height of `Q` with those of a finite tuple `x` and polynomial `P` from place-by-place
coefficient estimates.

Although the height of a product is not the product of the heights in general, it is when the
two factors involve disjoint sets of variables: then the coefficients of the product are exactly
the products of the coefficients of the factors. `mulHeight_mul_of_disjoint_vars` and
`logHeight_mul_of_disjoint_vars` state `H(P Q) = H(P) H(Q)` and `h(P Q) = h(P) + h(Q)` for nonzero
`P` and `Q`, and `mulHeight_mul_toMvPolynomial` specializes them to a product of a polynomial not
involving `Xᵢ` with a one-variable polynomial placed in `Xᵢ`. In the inductive step of Roth's
lemma, this is the shape of the product of a generalized Wronskian and a one-variable Wronskian.

For a polynomial whose partial degrees are bounded by `d`, the height is the height of its
coefficient vector on the box `∀ j, Fin (d j + 1)` (`MvPolynomial.mulHeight_ofBox`). The vanishing
of a Hasse derivative at a point `α` is a linear condition on that vector with row
`MvPolynomial.hasseDerivRow d α μ`, and `MvPolynomial.mulHeight_hasseDerivRow_le` bounds the height
of the row by `(2 ^ ∑ j, d j) ^ totalWeight K * ∏ j, mulHeight₁ (α j) ^ d j`. Over a number field,
`MvPolynomial.arakelovLogHeight_hasseDerivRow_le` bounds the Arakelov height of the row, which is
the height that Siegel's lemma charges when it produces a polynomial of prescribed index at given
points.
Conversely, any operation that only selects a subfamily of nonzero coefficients — such as
`divMonomial` or `modMonomial` — cannot increase `mulHeight` or `logHeight`
(`MvPolynomial.mulHeight_le_of_forall_exists_coeff_eq`, `MvPolynomial.mulHeight_divMonomial_le`,
`MvPolynomial.mulHeight_modMonomial_le`).

## References

* Lukas Pottmeyer, *Diophantine Approximation*, §3.2, Definition 3.2.1 and Lemma 3.2.2
  (17 January 2022). The absolute heights in those notes correspond to degree-root
  normalizations of the relative heights defined here. The determinant bound is the
  estimate of §3.4.6. The height of a product in disjoint variables is Exercise 3.3.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press
  (2006), Proposition 1.6.2.
* The determinant bound follows `DiophantineApproximation/PolynomialDeterminantHeight.lean` in
  Ralf Stephan's `rwst/Subspace-Theorems`, snapshot `c26d909dc48cf7fe` (Apache 2.0). The height
  of a product in disjoint variables adapts `DiophantineApproximation/DisjointVariables.lean` of
  the same snapshot. The heights of coefficient vectors on the box, of the rows of the vanishing
  conditions, and under coefficient selection follow `DiophantineApproximation/BoxMonomial.lean`,
  `DiophantineApproximation/MonomialHeight.lean`, and
  `DiophantineApproximation/GeneralizedRothLemma.lean` of the same repository, commit
  `09835cb23557ae5ae0cf55a9c4ab9055f5d60338` (Apache 2.0); the row bound there assumes the order
  lies in the box, which is not needed here. See also Bombieri–Gubler, Lemma 6.3.4.
-/

public section

namespace MvPolynomial

variable {K σ τ : Type*} [Field K] [Height.AdmissibleAbsValues K]

/-- The relative projective multiplicative height of a multivariate coefficient vector. -/
noncomputable def mulHeight (p : MvPolynomial σ K) : ℝ :=
  (AddMonoidAlgebra.coeff p).mulHeight

/-- The relative projective logarithmic height of a multivariate coefficient vector. -/
noncomputable def logHeight (p : MvPolynomial σ K) : ℝ := Real.log p.mulHeight

theorem mulHeight_eq_finsupp (p : MvPolynomial σ K) :
    p.mulHeight = (AddMonoidAlgebra.coeff p).mulHeight := (rfl)

theorem logHeight_eq_log_mulHeight (p : MvPolynomial σ K) :
    p.logHeight = Real.log p.mulHeight := (rfl)

/-- Multivariate logarithmic height agrees with the native finitely supported height. -/
theorem logHeight_eq_finsupp (p : MvPolynomial σ K) :
    p.logHeight = (AddMonoidAlgebra.coeff p).logHeight := by
  rw [logHeight_eq_log_mulHeight, mulHeight_eq_finsupp,
    Finsupp.logHeight_eq_log_mulHeight_support]

/-- Multivariate height is the height of the tuple indexed by its nonzero coefficients. -/
theorem mulHeight_eq_support (p : MvPolynomial σ K) :
    p.mulHeight = Height.mulHeight (fun i : p.support ↦ p.coeff i) := by
  -- The native coefficient vector has definitionally the same support and evaluations.
  rfl

/-- Padding a finite coefficient tuple with zeroes does not change multivariate height. -/
theorem mulHeight_eq_coeff (p : MvPolynomial σ K) (s : Finset (σ →₀ ℕ))
    (hs : p.support ⊆ s) :
    p.mulHeight = Height.mulHeight (fun i : s ↦ p.coeff i) :=
  Finsupp.mulHeight_eq_of_support_subset _ s hs

/-- The logarithmic height of any finite coefficient tuple containing the support. -/
theorem logHeight_eq_coeff (p : MvPolynomial σ K) (s : Finset (σ →₀ ℕ))
    (hs : p.support ⊆ s) :
    p.logHeight = Height.logHeight (fun i : s ↦ p.coeff i) := by
  rw [logHeight_eq_log_mulHeight, mulHeight_eq_coeff p s hs,
    Height.logHeight_eq_log_mulHeight]

theorem one_le_mulHeight (p : MvPolynomial σ K) : 1 ≤ p.mulHeight :=
  Finsupp.one_le_mulHeight _

theorem mulHeight_pos (p : MvPolynomial σ K) : 0 < p.mulHeight :=
  Finsupp.mulHeight_pos _

theorem logHeight_nonneg (p : MvPolynomial σ K) : 0 ≤ p.logHeight := by
  rw [logHeight_eq_log_mulHeight]
  exact Real.log_nonneg (one_le_mulHeight p)

@[simp]
theorem mulHeight_zero : (0 : MvPolynomial σ K).mulHeight = 1 := by
  simp [mulHeight_eq_finsupp]

@[simp]
theorem logHeight_zero : (0 : MvPolynomial σ K).logHeight = 0 := by
  simp [logHeight_eq_log_mulHeight]

@[simp]
theorem mulHeight_monomial (n : σ →₀ ℕ) (c : K) : (monomial n c).mulHeight = 1 := by
  rw [mulHeight_eq_finsupp, ← single_eq_monomial, AddMonoidAlgebra.coeff_single]
  exact Finsupp.mulHeight_single n c

@[simp]
theorem logHeight_monomial (n : σ →₀ ℕ) (c : K) : (monomial n c).logHeight = 0 := by
  simp [logHeight_eq_log_mulHeight]

@[simp]
theorem mulHeight_C (c : K) : (C c : MvPolynomial σ K).mulHeight = 1 := by
  rw [C_apply, mulHeight_monomial]

@[simp]
theorem logHeight_C (c : K) : (C c : MvPolynomial σ K).logHeight = 0 := by
  simp [logHeight_eq_log_mulHeight]

/-- With no variables, every polynomial is constant, so its multiplicative height is one. -/
@[simp]
theorem mulHeight_eq_one_of_isEmpty [IsEmpty σ] (p : MvPolynomial σ K) : p.mulHeight = 1 := by
  rw [eq_C_of_isEmpty p, mulHeight_C]

/-- With no variables, every polynomial is constant, so its logarithmic height is zero. -/
@[simp]
theorem logHeight_eq_zero_of_isEmpty [IsEmpty σ] (p : MvPolynomial σ K) : p.logHeight = 0 := by
  simp [logHeight_eq_log_mulHeight]

@[simp]
theorem mulHeight_one : (1 : MvPolynomial σ K).mulHeight = 1 := by
  rw [← C_1, mulHeight_C]

@[simp]
theorem logHeight_one : (1 : MvPolynomial σ K).logHeight = 0 := by
  simp [logHeight_eq_log_mulHeight]

@[simp]
theorem mulHeight_X_pow (i : σ) (n : ℕ) : (X i ^ n : MvPolynomial σ K).mulHeight = 1 := by
  rw [X_pow_eq_monomial, mulHeight_monomial]

@[simp]
theorem logHeight_X_pow (i : σ) (n : ℕ) : (X i ^ n : MvPolynomial σ K).logHeight = 0 := by
  simp [logHeight_eq_log_mulHeight]

@[simp]
theorem mulHeight_X (i : σ) : (X i : MvPolynomial σ K).mulHeight = 1 := by
  simpa only [pow_one] using mulHeight_X_pow (K := K) i 1

@[simp]
theorem logHeight_X (i : σ) : (X i : MvPolynomial σ K).logHeight = 0 := by
  simp [logHeight_eq_log_mulHeight]

/-- Nonzero scalar multiplication does not change multivariate coefficient height. -/
@[simp]
theorem mulHeight_smul (p : MvPolynomial σ K) {c : K} (hc : c ≠ 0) :
    (c • p).mulHeight = p.mulHeight := by
  simpa only [mulHeight_eq_finsupp, AddMonoidAlgebra.coeff_smul] using
    Finsupp.mulHeight_smul (AddMonoidAlgebra.coeff p) hc

@[simp]
theorem mulHeight_C_mul (p : MvPolynomial σ K) {c : K} (hc : c ≠ 0) :
    (C c * p).mulHeight = p.mulHeight := by
  rw [← smul_eq_C_mul, mulHeight_smul p hc]

@[simp]
theorem logHeight_smul (p : MvPolynomial σ K) {c : K} (hc : c ≠ 0) :
    (c • p).logHeight = p.logHeight := by
  simpa only [logHeight_eq_finsupp, AddMonoidAlgebra.coeff_smul] using
    Finsupp.logHeight_smul (AddMonoidAlgebra.coeff p) hc

@[simp]
theorem mulHeight_neg (p : MvPolynomial σ K) : (-p).mulHeight = p.mulHeight := by
  simpa only [neg_one_smul] using mulHeight_smul p (neg_ne_zero.mpr one_ne_zero)

@[simp]
theorem logHeight_neg (p : MvPolynomial σ K) : (-p).logHeight = p.logHeight := by
  simpa only [neg_one_smul] using logHeight_smul p (neg_ne_zero.mpr one_ne_zero)

@[simp]
theorem logHeight_C_mul (p : MvPolynomial σ K) {c : K} (hc : c ≠ 0) :
    (C c * p).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, mulHeight_C_mul p hc, logHeight_eq_log_mulHeight]

/-- Injective renaming of variables preserves projective coefficient height. -/
@[simp]
theorem mulHeight_rename (p : MvPolynomial σ K) {f : σ → τ} (hf : Function.Injective f) :
    (rename f p).mulHeight = p.mulHeight := by
  rw [mulHeight_eq_finsupp, coeff_rename_eq_embDomain p hf, Finsupp.mulHeight_embDomain,
    mulHeight_eq_finsupp]

@[simp]
theorem logHeight_rename (p : MvPolynomial σ K) {f : σ → τ} (hf : Function.Injective f) :
    (rename f p).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, mulHeight_rename p hf, logHeight_eq_log_mulHeight]

end MvPolynomial

namespace Polynomial

variable {K σ : Type*} [Field K] [Height.AdmissibleAbsValues K]

/-- Placement in a multivariate coordinate preserves projective coefficient height. -/
@[simp]
theorem mulHeight_toMvPolynomial (p : K[X]) (i : σ) :
    (p.toMvPolynomial i).mulHeight = p.mulHeight := by
  rw [MvPolynomial.mulHeight_eq_finsupp, coeff_toMvPolynomial_eq_embDomain,
    Finsupp.mulHeight_embDomain, mulHeight_eq_finsupp]

@[simp]
theorem logHeight_toMvPolynomial (p : K[X]) (i : σ) :
    (p.toMvPolynomial i).logHeight = p.logHeight := by
  rw [MvPolynomial.logHeight_eq_log_mulHeight, mulHeight_toMvPolynomial,
    logHeight_eq_log_mulHeight]

end Polynomial

namespace MvPolynomial

variable {K σ : Type*} [Field K] [Height.AdmissibleAbsValues K]

/-- The coefficient height of `X i - C a` is the scalar multiplicative height of `a`. -/
@[simp↓]
theorem mulHeight_X_sub_C (i : σ) (a : K) :
    (X i - C a).mulHeight = Height.mulHeight₁ a := by
  rw [← Polynomial.toMvPolynomial_X i, ← Polynomial.toMvPolynomial_C i,
    ← map_sub, Polynomial.mulHeight_toMvPolynomial, Polynomial.mulHeight_X_sub_C]

/-- The coefficient height of `X i - C a` is the scalar logarithmic height of `a`. -/
@[simp↓]
theorem logHeight_X_sub_C (i : σ) (a : K) :
    (X i - C a).logHeight = Height.logHeight₁ a := by
  rw [logHeight_eq_log_mulHeight, mulHeight_X_sub_C, Height.logHeight₁_eq_log_mulHeight₁]

end MvPolynomial

namespace MvPolynomial

variable {K σ : Type*} [Field K] [Height.AdmissibleAbsValues K]

/-- **The height of a product in disjoint variables.** If the nonzero polynomials `P` and `Q`
involve disjoint sets of variables, then `H(P * Q) = H(P) H(Q)`. In general the height of a
product is only bounded by the product of the heights up to a factor depending on the degrees. -/
theorem mulHeight_mul_of_disjoint_vars {P Q : MvPolynomial σ K} (h : Disjoint P.vars Q.vars)
    (hP : P ≠ 0) (hQ : Q ≠ 0) : (P * Q).mulHeight = P.mulHeight * Q.mulHeight := by
  classical
  rw [mulHeight_eq_finsupp, mulHeight_eq_finsupp, mulHeight_eq_finsupp]
  refine Finsupp.mulHeight_eq_mul_of_injOn (e := fun p ↦ p.1 + p.2)
    ((Finsupp.injOn_add_of_disjoint (Finset.disjoint_coe.2 h)).mono fun p hp ↦ ?_)
    (fun a ha b hb ↦ coeff_add_mul_of_disjoint_vars h
      (support_subset_vars_of_mem_support ha) (support_subset_vars_of_mem_support hb))
    (fun c hc ↦ Finset.mem_add.1 (support_mul P Q hc))
    (AddMonoidAlgebra.coeff_eq_zero.not.2 hP) (AddMonoidAlgebra.coeff_eq_zero.not.2 hQ)
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hp
  exact ⟨Finset.coe_subset.2 (support_subset_vars_of_mem_support ha),
    Finset.coe_subset.2 (support_subset_vars_of_mem_support hb)⟩

/-- **The logarithmic height of a product in disjoint variables.** If the nonzero polynomials
`P` and `Q` involve disjoint sets of variables, then `h(P * Q) = h(P) + h(Q)`. -/
theorem logHeight_mul_of_disjoint_vars {P Q : MvPolynomial σ K} (h : Disjoint P.vars Q.vars)
    (hP : P ≠ 0) (hQ : Q ≠ 0) : (P * Q).logHeight = P.logHeight + Q.logHeight := by
  rw [logHeight_eq_log_mulHeight, mulHeight_mul_of_disjoint_vars h hP hQ,
    Real.log_mul (mulHeight_pos P).ne' (mulHeight_pos Q).ne', logHeight_eq_log_mulHeight,
    logHeight_eq_log_mulHeight]

/-- If the nonzero polynomial `F` does not involve the variable `Xᵢ`, then multiplying it by a
nonzero one-variable polynomial `p` placed in `Xᵢ` multiplies its height by the height of `p`. -/
theorem mulHeight_mul_toMvPolynomial {F : MvPolynomial σ K} {i : σ} (hi : i ∉ F.vars)
    (hF : F ≠ 0) {p : Polynomial K} (hp : p ≠ 0) :
    (F * p.toMvPolynomial i).mulHeight = F.mulHeight * p.mulHeight := by
  rw [mulHeight_mul_of_disjoint_vars
      (Finset.disjoint_of_subset_right (p.vars_toMvPolynomial_subset i)
        (Finset.disjoint_singleton_right.2 hi))
      hF ((map_ne_zero_iff _ (Polynomial.toMvPolynomial_injective i)).2 hp),
    Polynomial.mulHeight_toMvPolynomial]

/-- If the nonzero polynomial `F` does not involve the variable `Xᵢ`, then multiplying it by a
nonzero one-variable polynomial `p` placed in `Xᵢ` adds the logarithmic height of `p`. -/
theorem logHeight_mul_toMvPolynomial {F : MvPolynomial σ K} {i : σ} (hi : i ∉ F.vars)
    (hF : F ≠ 0) {p : Polynomial K} (hp : p ≠ 0) :
    (F * p.toMvPolynomial i).logHeight = F.logHeight + p.logHeight := by
  rw [logHeight_eq_log_mulHeight, mulHeight_mul_toMvPolynomial hi hF hp,
    Real.log_mul (mulHeight_pos F).ne' (Polynomial.mulHeight_pos p).ne',
    logHeight_eq_log_mulHeight, Polynomial.logHeight_eq_log_mulHeight]

/-- Over `ℚ`, `(X₀ - 2) (X₁ - 3)` has height `6 = 2 * 3`. -/
example : ((X 0 - C 2) * (X 1 - C 3) : MvPolynomial (Fin 2) ℚ).mulHeight = 6 := by
  classical
  have hne (i : Fin 2) (a : ℚ) : (X i - C a : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
    fun h ↦ by
      simpa [coeff_X, coeff_C, eq_comm (a := (0 : Fin 2 →₀ ℕ)), Finsupp.single_eq_zero] using
        congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single i 1)) h
  rw [mulHeight_mul_of_disjoint_vars (by rw [vars_sub_of_disjoint, vars_sub_of_disjoint] <;> simp)
    (hne 0 2) (hne 1 3), mulHeight_X_sub_C, mulHeight_X_sub_C]
  simp [Rat.mulHeight₁_eq_max]
  norm_num

end MvPolynomial

namespace MvPolynomial

variable {K σ : Type*} [Field K] [NumberField K]

/-- Over a number field, the relative logarithmic coefficient height is the sum of local
logarithmic sup norms. Infinite places occur with their real or complex multiplicity; divide
by `[K : ℚ]` for the absolute normalization. The variables may form an infinite type. -/
theorem logHeight_eq_of_numberField (p : MvPolynomial σ K) :
    p.logHeight =
      (∑ v : NumberField.InfinitePlace K,
        v.mult * Real.log (⨆ d, v (p.coeff d))) +
      ∑ᶠ v : NumberField.FinitePlace K, Real.log (⨆ d, v (p.coeff d)) := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hx : (fun d ↦ p.coeff d) ≠ 0 := by
    intro h
    apply hp
    ext d
    simpa using congrFun h d
  obtain ⟨d, hd⟩ := Function.ne_iff.mp hx
  have hv (v : AbsoluteValue K ℝ) : 0 < ⨆ d, v (p.coeff d) := by
    have hb : BddAbove (Set.range (fun d ↦ v (p.coeff d))) := by
      simpa only [Set.range_comp'] using
        ((AddMonoidAlgebra.coeff p).finite_range.image v).bddAbove
    exact (v.pos hd).trans_le (le_ciSup hb d)
  have hi (v : NumberField.InfinitePlace K) : 0 < ⨆ d, v (p.coeff d) := by
    simpa only [NumberField.InfinitePlace.coe_apply] using hv v.val
  have hf (v : NumberField.FinitePlace K) : 0 < ⨆ d, v (p.coeff d) := by
    simpa only [NumberField.FinitePlace.coe_apply] using hv v.val
  rw [logHeight_eq_log_mulHeight, mulHeight_eq_finsupp,
    Finsupp.mulHeight_eq_mulHeight_coe, NumberField.mulHeight_eq hx,
    Real.log_mul (Finset.prod_pos (fun v _ ↦ pow_pos (hi v) v.mult)).ne'
      (finprod_ne_zero (fun v ↦ (hf v).ne')),
    Real.log_prod (fun v _ ↦ (pow_pos (hi v) v.mult).ne'),
    Real.log_finprod hf]
  simp only [Real.log_pow]

/-- A polynomial over a number field `K` whose nonzero coefficients are algebraic integers with
house at most `B` (`1 ≤ B`) has multiplicative height at most `B ^ [K : ℚ]`. -/
theorem mulHeight_le_pow_finrank_of_house_le {P : MvPolynomial σ K} {B : ℝ} (hB : 1 ≤ B)
    (hint : ∀ m ∈ P.support, IsIntegral ℤ (P.coeff m))
    (hhouse : ∀ m ∈ P.support, NumberField.house (P.coeff m) ≤ B) :
    P.mulHeight ≤ B ^ Module.finrank ℚ K := by
  classical
  rcases eq_or_ne P 0 with rfl | hP0
  · simpa using one_le_pow₀ hB
  let y : P.support → NumberField.RingOfIntegers K := fun m ↦ ⟨P.coeff m, hint m m.property⟩
  obtain ⟨m₀, hm₀⟩ := support_nonempty.mpr hP0
  have hy0 : y ≠ 0 := Function.ne_iff.mpr
    ⟨⟨m₀, hm₀⟩, mt (congrArg (algebraMap (NumberField.RingOfIntegers K) K))
      (mem_support_iff.mp hm₀)⟩
  rw [mulHeight_eq_support]
  refine NumberField.mulHeight_le_pow_finrank_of_forall_le hy0 fun m w ↦ ?_
  rw [← NumberField.InfinitePlace.norm_embedding_eq]
  exact (NumberField.norm_embedding_le_house _ _).trans (hhouse m m.property)

/-- Logarithmic form of `mulHeight_le_pow_finrank_of_house_le`: if the nonzero coefficients of `P`
are algebraic integers with house at most `B` (`1 ≤ B`), then `h(P) ≤ [K : ℚ] * log B`. -/
theorem logHeight_le_finrank_mul_log_of_house_le {P : MvPolynomial σ K} {B : ℝ} (hB : 1 ≤ B)
    (hint : ∀ m ∈ P.support, IsIntegral ℤ (P.coeff m))
    (hhouse : ∀ m ∈ P.support, NumberField.house (P.coeff m) ≤ B) :
    P.logHeight ≤ Module.finrank ℚ K * Real.log B := by
  rw [logHeight_eq_log_mulHeight]
  exact (Real.log_le_log (mulHeight_pos P)
    (mulHeight_le_pow_finrank_of_house_le hB hint hhouse)).trans_eq (Real.log_pow _ _)

end MvPolynomial

namespace Matrix

open Finset Height AdmissibleAbsValues MvPolynomial
open scoped Nat

variable {K σ : Type*} [Field K] [AdmissibleAbsValues K] [Fintype σ]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **The height of a determinant of polynomials.** Let `A` be an `n × n` matrix of polynomials
whose entries have partial degrees at most `d j`, and let `P` be a polynomial. Suppose that,
at every archimedean absolute value `v`, each coefficient of each entry is bounded by `C` times
`v` of some coefficient of `P`, and at every nonarchimedean `v` by `v` of some coefficient of `P`.
Then
`H(det A) ≤ (n! (2 ^ (∑ j, d j) * C) ^ n) ^ totalWeight K * H(P) ^ n`. -/
theorem mulHeight_det_le (A : Matrix n n (MvPolynomial σ K)) {P : MvPolynomial σ K}
    {d : σ → ℕ} (hd : ∀ i j k, (A i j).degreeOf k ≤ d k) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), ∀ i j a, ∃ b, v ((A i j).coeff a) ≤ C * v (P.coeff b))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ i j a, ∃ b, v ((A i j).coeff a) ≤ v (P.coeff b)) :
    A.det.mulHeight ≤ ((Fintype.card n)! * (2 ^ (∑ k, d k) * C) ^ Fintype.card n) ^ totalWeight K *
      P.mulHeight ^ Fintype.card n := by
  classical
  have hB (i j : n) : #(A i j).support ≤ 2 ^ ∑ k, d k :=
    (card_support_le_two_pow _).trans
      (Nat.pow_le_pow_right two_pos (Finset.sum_le_sum fun k _ ↦ hd i j k))
  have hK : (1 : ℝ) ≤ (Fintype.card n)! * (2 ^ (∑ k, d k) * C) ^ Fintype.card n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (Fintype.card n).factorial_pos)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hC))
  have hM0 (v : AbsoluteValue K ℝ) : 0 ≤ (⨆ c : P.support, v (P.coeff c)) ^ Fintype.card n :=
    pow_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) _
  rw [mulHeight_eq_support, mulHeight_eq_support]
  refine mulHeight_le_of_forall_iSup_le _ _ hK
    (fun v hv ↦ Real.iSup_le (fun t ↦ ?_) (mul_nonneg (zero_le_one.trans hK) (hM0 v)))
    fun v hv ↦ Real.iSup_le (fun t ↦ ?_) (hM0 v)
  · refine (abv_coeff_det_le A (C := C * ⨆ c : P.support, v (P.coeff c)) hB
      (fun i j a ↦ ?_) t).trans_eq ?_
    · obtain ⟨b, hb⟩ := harch v hv i j a
      exact hb.trans (mul_le_mul_of_nonneg_left (abv_coeff_le_iSup_support v P b)
        (zero_le_one.trans hC))
    · rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, mul_pow, mul_assoc]
  · refine abv_coeff_det_le_of_isNonarchimedean A (isNonarchimedean v hv) (fun i j a ↦ ?_) t
    obtain ⟨b, hb⟩ := hnon v hv i j a
    exact hb.trans (abv_coeff_le_iSup_support v P b)

/-- **The logarithmic height of a determinant of polynomials.** Under the hypotheses of
`Matrix.mulHeight_det_le`,
`h(det A) ≤ n h(P) + totalWeight K * (log n! + n (∑ j, d j * log 2 + log C))`. -/
theorem logHeight_det_le (A : Matrix n n (MvPolynomial σ K)) {P : MvPolynomial σ K}
    {d : σ → ℕ} (hd : ∀ i j k, (A i j).degreeOf k ≤ d k) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), ∀ i j a, ∃ b, v ((A i j).coeff a) ≤ C * v (P.coeff b))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ i j a, ∃ b, v ((A i j).coeff a) ≤ v (P.coeff b)) :
    A.det.logHeight ≤ Fintype.card n * P.logHeight + totalWeight K *
      (Real.log (Fintype.card n)! + Fintype.card n * (∑ k, d k * Real.log 2 + Real.log C)) := by
  have hfact : (0 : ℝ) < (Fintype.card n)! := by exact_mod_cast (Fintype.card n).factorial_pos
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have h := Real.log_le_log (MvPolynomial.mulHeight_pos _) (mulHeight_det_le A hd hC harch hnon)
  -- Expand the logarithm of the bound of `Matrix.mulHeight_det_le` into its terms.
  rw [Real.log_mul (by positivity) (pow_pos (MvPolynomial.mulHeight_pos P) _).ne', Real.log_pow,
    Real.log_pow, Real.log_mul hfact.ne' (by positivity), Real.log_pow,
    Real.log_mul (by positivity) hC0.ne', Real.log_pow, Nat.cast_sum, Finset.sum_mul] at h
  rw [MvPolynomial.logHeight_eq_log_mulHeight, MvPolynomial.logHeight_eq_log_mulHeight]
  linarith

end Matrix

namespace MvPolynomial

open Finset Height AdmissibleAbsValues
open scoped Nat

section HasseDeriv

variable {K σ : Type*} [Field K] [AdmissibleAbsValues K]

/-- **The multiplicative height of a Hasse derivative.** Each binomial factor in `∂^I P` is bounded
by `2 ^ P.totalDegree` at archimedean absolute values and by `1` at nonarchimedean ones, so
`H(∂^I P) ≤ (2 ^ P.totalDegree) ^ totalWeight K * H(P)` over any variable type `σ`. -/
theorem mulHeight_hasseDeriv_le (I : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (hasseDeriv I P).mulHeight ≤ ((2 : ℝ) ^ P.totalDegree) ^ totalWeight K * P.mulHeight := by
  have hC : (1 : ℝ) ≤ (2 : ℝ) ^ P.totalDegree := one_le_pow₀ one_le_two
  have hM0 (v : AbsoluteValue K ℝ) : 0 ≤ ⨆ c : P.support, v (P.coeff c) :=
    Real.iSup_nonneg fun _ ↦ v.nonneg _
  rw [mulHeight_eq_support, mulHeight_eq_support]
  refine (mulHeight_le_of_forall_iSup_le _ _ hC (p := 1)
    (fun v _ ↦ Real.iSup_le (fun m ↦ ?_) (mul_nonneg (zero_le_one.trans hC) (by simpa using hM0 v)))
    fun v hv ↦ Real.iSup_le (fun m ↦ ?_) (by simpa using hM0 v)).trans_eq (by rw [pow_one])
  · rw [pow_one]
    by_cases hm : P.coeff (m.val + I) = 0
    · rw [hasseDeriv_coeff, hm, mul_zero, map_zero]
      exact mul_nonneg (zero_le_one.trans hC) (hM0 v)
    · have hdeg : (m.val + I).degree ≤ P.totalDegree := by
        simpa only [Finsupp.degree_apply, Finsupp.sum] using le_totalDegree (mem_support_iff.mpr hm)
      exact (abv_coeff_hasseDeriv_le v I m.val P).trans
        (mul_le_mul (pow_le_pow_right₀ one_le_two hdeg)
          (abv_coeff_le_iSup_support v P (m.val + I)) (v.nonneg _) (zero_le_one.trans hC))
  · rw [pow_one]
    exact (abv_coeff_hasseDeriv_le_of_isNonarchimedean (isNonarchimedean v hv) I m.val P).trans
      (abv_coeff_le_iSup_support v P (m.val + I))

/-- **The logarithmic height of a Hasse derivative:**
`h(∂^I P) ≤ h(P) + totalWeight K * (P.totalDegree * log 2)`. -/
theorem logHeight_hasseDeriv_le (I : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (hasseDeriv I P).logHeight ≤
      P.logHeight + totalWeight K * (P.totalDegree * Real.log 2) := by
  have h := Real.log_le_log (mulHeight_pos _) (mulHeight_hasseDeriv_le I P)
  rw [Real.log_mul (by positivity) (mulHeight_pos P).ne', Real.log_pow, Real.log_pow] at h
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  linarith

end HasseDeriv

section Comparison

variable {K σ τ α : Type*} [Field K] [AdmissibleAbsValues K]

/-- **Local-to-global polynomial height comparison.** Let `x : α → K` be a finite nonempty tuple
and `P`, `Q` multivariate polynomials over `K`. Suppose `P = 0 → Q = 0`, `x = 0 → D ≠ 0 → Q = 0`,
and at every archimedean (resp. nonarchimedean) absolute value `v`, uniform bounds `v (x i) ≤ B`
and `v (P.coeff a) ≤ C` imply `v (Q.coeff t) ≤ (c * B) ^ D * C` (resp. `B ^ D * C`, for `0 ≤ B`),
with `1 ≤ c`. Then
`Q.mulHeight ≤ (c ^ D) ^ totalWeight K * Height.mulHeight x ^ D * P.mulHeight`. -/
theorem mulHeight_le_of_abv_coeff_le [Finite α] [Nonempty α] {x : α → K}
    {P : MvPolynomial σ K} {Q : MvPolynomial τ K} {D : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (h0P : P = 0 → Q = 0) (h0x : x = 0 → D ≠ 0 → Q = 0)
    (harch : ∀ v ∈ archAbsVal (K := K), ∀ {B C : ℝ}, (∀ i, v (x i) ≤ B) →
      (∀ a, v (P.coeff a) ≤ C) → ∀ t, v (Q.coeff t) ≤ (c * B) ^ D * C)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ {B C : ℝ}, 0 ≤ B →
      (∀ i, v (x i) ≤ B) → (∀ a, v (P.coeff a) ≤ C) → ∀ t, v (Q.coeff t) ≤ B ^ D * C) :
    Q.mulHeight ≤ (c ^ D) ^ totalWeight K * Height.mulHeight x ^ D * P.mulHeight := by
  classical
  cases nonempty_fintype α
  have hC : (1 : ℝ) ≤ c ^ D := one_le_pow₀ hc
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [h0P rfl, mulHeight_zero, mulHeight_zero, mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ (Height.one_le_mulHeight x))
  by_cases hxD : x = 0 ∧ D ≠ 0
  · rw [h0x hxD.1 hxD.2, mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ (Height.one_le_mulHeight x)))
      P.one_le_mulHeight
  let z : P.support → K := fun c ↦ P.coeff c
  obtain ⟨c₁, hc₁⟩ := support_nonempty.mpr hP0
  have hz : z ≠ 0 := Function.ne_iff.mpr ⟨⟨c₁, hc₁⟩, mem_support_iff.mp hc₁⟩
  have hxpow : x ^ D ≠ 0 := by
    rcases eq_or_ne D 0 with rfl | hD
    · exact Function.ne_iff.mpr ⟨Classical.arbitrary α, by simp⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp fun h ↦ hxD ⟨h, hD⟩
      exact Function.ne_iff.mpr ⟨i, pow_ne_zero D hi⟩
  let w : α × P.support → K := fun a ↦ (x ^ D) a.1 * z a.2
  have hwH : Height.mulHeight w = Height.mulHeight x ^ D * P.mulHeight := by
    rw [Height.mulHeight_fun_mul_eq hxpow hz, Height.mulHeight_pow, ← mulHeight_eq_support]
  have hlocal (v : AbsoluteValue K ℝ) : ∃ B C, 0 ≤ B ∧ (∀ i, v (x i) ≤ B) ∧
      (∀ a, v (P.coeff a) ≤ C) ∧ B ^ D * C ≤ ⨆ a, v (w a) := by
    obtain ⟨i₀, -, himax⟩ := exists_max_image univ (fun i : α ↦ v (x i)) univ_nonempty
    obtain ⟨c₀, hc₀, hcmax⟩ := exists_max_image P.support (v ∘ P.coeff) (support_nonempty.mpr hP0)
    refine ⟨v (x i₀), v (P.coeff c₀), v.nonneg _, fun i ↦ himax i (mem_univ _),
      fun a ↦ by
        by_cases ha : a ∈ P.support
        · exact hcmax a ha
        · rw [notMem_support_iff.mp ha, map_zero]; exact v.nonneg _,
      (by simp [w, z, Pi.pow_apply] : v (x i₀) ^ D * v (P.coeff c₀) = v (w (i₀, ⟨c₀, hc₀⟩))) ▸
        Finite.le_ciSup_of_le (i₀, ⟨c₀, hc₀⟩) le_rfl⟩
  have hw0 (v : AbsoluteValue K ℝ) : 0 ≤ ⨆ a, v (w a) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  rw [mul_assoc, ← hwH, mulHeight_eq_support]
  refine (Height.mulHeight_le_of_forall_iSup_le w _ hC (p := 1)
    (fun v _ ↦ Real.iSup_le (fun t ↦ ?_) (mul_nonneg (zero_le_one.trans hC) (by simpa using hw0 v)))
    fun v hv ↦ Real.iSup_le (fun t ↦ ?_) (by simpa using hw0 v)).trans_eq (by rw [pow_one])
  · obtain ⟨B, C, -, hxB, hPC, hBC⟩ := hlocal v
    rw [pow_one]
    exact (harch v ‹_› hxB hPC t.val).trans
      ((by rw [mul_pow, mul_assoc] : (c * B) ^ D * C = c ^ D * (B ^ D * C)).trans_le
        (mul_le_mul_of_nonneg_left hBC (zero_le_one.trans hC)))
  · obtain ⟨B, C, hB0, hxB, hPC, hBC⟩ := hlocal v
    simpa only [pow_one] using (hnon v ‹_› hB0 hxB hPC t.val).trans hBC

/-- Logarithmic form of a multiplicative height bound of the shape
`Q.mulHeight ≤ (c ^ D) ^ totalWeight K * Height.mulHeight x ^ D * P.mulHeight`, handling the
empty-index case (`0 ≤ Real.log c`, `IsEmpty τ`) unconditionally. -/
theorem logHeight_le_of_mulHeight_le [Finite α] {x : α → K}
    {P : MvPolynomial σ K} {Q : MvPolynomial τ K} {D : ℕ} {c : ℝ}
    (hEmpty : IsEmpty α → IsEmpty τ) (hc_pos : Nonempty α → 0 < c)
    (hc_log : IsEmpty α → 0 ≤ Real.log c)
    (hmul : Nonempty α →
      Q.mulHeight ≤ (c ^ D) ^ totalWeight K * Height.mulHeight x ^ D * P.mulHeight) :
    Q.logHeight ≤ P.logHeight + D * Height.logHeight x + totalWeight K * D * Real.log c := by
  by_cases hα : Nonempty α
  · have hc : 0 < c := hc_pos hα
    have hxpos : 0 < Height.mulHeight x ^ D := pow_pos (Height.mulHeight_pos x) D
    have h := Real.log_le_log (mulHeight_pos Q) (hmul hα)
    rw [Real.log_mul (mul_pos (by positivity) hxpos).ne' (mulHeight_pos P).ne',
      Real.log_mul (by positivity) hxpos.ne', Real.log_pow, Real.log_pow,
      Real.log_pow (Height.mulHeight x)] at h
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight]
    linarith
  · have : IsEmpty α := not_nonempty_iff.mp hα
    have : IsEmpty τ := hEmpty ‹_›
    have hlogc : 0 ≤ Real.log c := hc_log ‹_›
    have hP : 0 ≤ P.logHeight := P.logHeight_nonneg
    simp only [logHeight_eq_zero_of_isEmpty, Height.logHeight_eq_zero_of_subsingleton, mul_zero,
      add_zero]
    positivity

end Comparison

variable {K σ : Type*} [Field K] [AdmissibleAbsValues K] [Fintype σ]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **The height of a determinant of Hasse derivatives** (Pottmeyer, §3.4.6). If `P` has
partial degrees at most `d j`, then any `n × n` determinant of Hasse derivatives `∂^(E k l) P`
has height `h(det) ≤ n h(P) + totalWeight K * (log n! + 2 n ∑ j, d j * log 2)`. -/
theorem logHeight_det_hasseDeriv_le {P : MvPolynomial σ K} {d : σ → ℕ}
    (hd : ∀ j, P.degreeOf j ≤ d j) (E : n → n → σ →₀ ℕ) :
    (Matrix.of fun k l ↦ hasseDeriv (E k l) P).det.logHeight ≤
      Fintype.card n * P.logHeight + totalWeight K *
        (Real.log (Fintype.card n)! + 2 * Fintype.card n * ∑ j, d j * Real.log 2) := by
  have h := Matrix.logHeight_det_le (Matrix.of fun k l ↦ hasseDeriv (E k l) P) (d := d)
    (fun k l ↦ degreeOf_hasseDeriv_le_of_le hd (E k l))
    (C := 2 ^ (∑ j, d j)) (one_le_pow₀ one_le_two)
    (fun v _ k l a ↦ ⟨a + E k l, abv_coeff_hasseDeriv_le_of_degreeOf_le v hd _ _⟩)
    (fun v hv k l a ↦ ⟨a + E k l,
      abv_coeff_hasseDeriv_le_of_isNonarchimedean (isNonarchimedean v hv) (E k l) a P⟩)
  rw [Real.log_pow, Nat.cast_sum, sum_mul] at h
  linarith

end MvPolynomial

/-! ### Polynomials of bounded partial degrees and the rows of their vanishing conditions -/

namespace MvPolynomial

open Finset Height AdmissibleAbsValues

variable {K σ : Type*} [Field K] [AdmissibleAbsValues K] [Fintype σ] {d : σ → ℕ}

/-- The height of the polynomial with coefficient vector `x` on the box `∀ j, Fin (d j + 1)` is
the height of `x`. -/
@[simp]
theorem mulHeight_ofBox [DecidableEq σ] (x : (∀ j, Fin (d j + 1)) → K) :
    (ofBox d x).mulHeight = Height.mulHeight x := by
  let s : Finset (σ →₀ ℕ) := univ.image (boxMonomial d)
  have hs : (ofBox d x).support ⊆ s := fun ν hν ↦ by
    obtain ⟨I, rfl⟩ := exists_boxMonomial_eq_of_mem_support (degreeOf_ofBox_le x) hν
    exact mem_image_of_mem _ (mem_univ I)
  -- The box is in bijection with the finite set of exponents it names.
  let e : (∀ j, Fin (d j + 1)) ≃ s :=
    Equiv.ofBijective (fun I ↦ ⟨boxMonomial d I, mem_image_of_mem _ (mem_univ I)⟩)
      ⟨fun I J h ↦ boxMonomial_injective (congrArg Subtype.val h), fun ⟨ν, hν⟩ ↦ by
        obtain ⟨I, -, rfl⟩ := mem_image.1 hν
        exact ⟨I, rfl⟩⟩
  rw [mulHeight_eq_coeff _ s hs, ← mulHeight_comp_equiv e]
  exact congrArg Height.mulHeight (funext fun I ↦ coeff_ofBox x I)

/-- The logarithmic height of the polynomial with coefficient vector `x` on the box is the
logarithmic height of `x`. -/
@[simp]
theorem logHeight_ofBox [DecidableEq σ] (x : (∀ j, Fin (d j + 1)) → K) :
    (ofBox d x).logHeight = Height.logHeight x := by
  rw [logHeight_eq_log_mulHeight, mulHeight_ofBox, Height.logHeight_eq_log_mulHeight]

/-- The height of a row of the vanishing conditions on the box `∀ j, Fin (d j + 1)` at the point
`α` is at most `(2 ^ ∑ j, d j) ^ totalWeight K * ∏ j, mulHeight₁ (α j) ^ d j`. The order `μ`
need not lie in the box: outside it the row is zero. -/
theorem mulHeight_hasseDerivRow_le (d : σ → ℕ) (α : σ → K) (μ : σ →₀ ℕ) :
    Height.mulHeight (hasseDerivRow d α μ) ≤
      ((2 : ℝ) ^ ∑ j, d j) ^ totalWeight K * ∏ j, mulHeight₁ (α j) ^ d j := by
  -- The row is a product over the variables of rows in one variable. When no factor vanishes
  -- identically, its height is the product of their heights; in the variable `j` the binomial
  -- coefficients are at most `2 ^ d j`, and the powers `α j ^ k`, `k ≤ d j`, have height
  -- `mulHeight₁ (α j) ^ d j`.
  let f (j : σ) (k : Fin (d j + 1)) : K := ((k : ℕ).choose (μ j) : K) * α j ^ ((k : ℕ) - μ j)
  have hrow : hasseDerivRow d α μ = fun I ↦ ∏ j, f j (I j) :=
    funext fun I ↦ hasseDerivRow_def d α μ I
  have hRHS : ((2 : ℝ) ^ ∑ j, d j) ^ totalWeight K * ∏ j, mulHeight₁ (α j) ^ d j =
      ∏ j, ((2 : ℝ) ^ d j) ^ totalWeight K * mulHeight₁ (α j) ^ d j := by
    rw [prod_mul_distrib, prod_pow, prod_pow_eq_pow_sum]
  by_cases hf : ∀ j, f j ≠ 0
  · rw [hrow, mulHeight_fun_prod_eq hf, hRHS]
    refine prod_le_prod₀ (fun j _ ↦ (Height.mulHeight_pos _).le) fun j _ ↦ ?_
    have hc : Height.mulHeight (fun k : Fin (d j + 1) ↦ ((k : ℕ).choose (μ j) : K)) ≤
        ((2 : ℝ) ^ d j) ^ totalWeight K := by
      exact_mod_cast mulHeight_natCast_le (K := K) (Nat.one_le_two_pow (n := d j))
        fun k : Fin (d j + 1) ↦ (Nat.choose_le_two_pow _ _).trans
          (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.mp k.isLt))
    have hp : Height.mulHeight (fun k : Fin (d j + 1) ↦ α j ^ ((k : ℕ) - μ j)) ≤
        mulHeight₁ (α j) ^ d j := by
      rw [← mulHeight_pow_range (α j) (d j)]
      exact mulHeight_comp_le (fun k : Fin (d j + 1) ↦
        (⟨(k : ℕ) - μ j, (Nat.sub_le _ _).trans_lt k.isLt⟩ : Fin (d j + 1)))
        (fun k : Fin (d j + 1) ↦ α j ^ (k : ℕ))
    exact (mulHeight_mul_le _ _).trans
      (mul_le_mul hc hp (Height.mulHeight_pos _).le (by positivity))
  · -- Some factor vanishes identically, so the row is zero and has height `1`.
    obtain ⟨j, hj⟩ := not_forall_not.mp hf
    have h0 : hasseDerivRow d α μ = 0 := by
      rw [hrow]
      exact funext fun I ↦ prod_eq_zero (mem_univ j) (congrFun hj (I j))
    rw [h0, Height.mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ one_le_two))
      (one_le_prod₀ fun j _ ↦ one_le_pow₀ (one_le_mulHeight₁ _))

/-- The logarithmic height of a row of the vanishing conditions on the box at the point `α` is
at most `totalWeight K * (∑ j, d j) * log 2 + ∑ j, d j * logHeight₁ (α j)`. -/
theorem logHeight_hasseDerivRow_le (d : σ → ℕ) (α : σ → K) (μ : σ →₀ ℕ) :
    Height.logHeight (hasseDerivRow d α μ) ≤
      totalWeight K * (∑ j, d j) * Real.log 2 + ∑ j, d j * logHeight₁ (α j) := by
  rw [Height.logHeight_eq_log_mulHeight]
  refine (Real.log_le_log (Height.mulHeight_pos _) (mulHeight_hasseDerivRow_le d α μ)).trans_eq ?_
  rw [Real.log_mul (by positivity) (prod_ne_zero_iff.2 fun j _ ↦ by positivity),
    Real.log_prod fun j _ ↦ by positivity]
  simp only [Real.log_pow, Nat.cast_sum, logHeight₁_eq_log_mulHeight₁]
  ring

end MvPolynomial

namespace MvPolynomial

open Finset Height Module NumberField

variable {K σ : Type*} [Field K] [NumberField K] [Fintype σ]

/-- The relative logarithmic Arakelov height of a row of the vanishing conditions on the box of
`M = ∏ j, (d j + 1)` points at the point `α` is at most
`[K : ℚ] (log M / 2 + (∑ j, d j) log 2) + ∑ j, d j * logHeight₁ (α j)`. This is the Arakelov
companion of `logHeight_hasseDerivRow_le`, the factor `√M ^ [K : ℚ]` coming from
`TauCeti.arakelovLogHeight_le_mul_log_natCard_add_logHeight`. -/
theorem arakelovLogHeight_hasseDerivRow_le (d : σ → ℕ) (α : σ → K) (μ : σ →₀ ℕ) :
    TauCeti.arakelovLogHeight (hasseDerivRow d α μ) ≤
      finrank ℚ K * (Real.log (∏ j, (d j + 1) : ℕ) / 2 + (∑ j, d j) * Real.log 2) +
        ∑ j, d j * logHeight₁ (α j) := by
  classical
  have h := TauCeti.arakelovLogHeight_le_mul_log_natCard_add_logHeight (hasseDerivRow d α μ)
  rw [Nat.card_eq_fintype_card, Fintype.card_pi] at h
  simp only [Fintype.card_fin] at h
  have hrow := logHeight_hasseDerivRow_le d α μ
  rw [totalWeight_eq_finrank] at hrow
  linarith

end MvPolynomial

namespace MvPolynomial

variable {K σ τ : Type*} [Field K] [Height.AdmissibleAbsValues K]

/-- If every nonzero coefficient of `q` occurs among the coefficients of `p`, then
`q.mulHeight ≤ p.mulHeight`. -/
theorem mulHeight_le_of_forall_exists_coeff_eq {p : MvPolynomial σ K} {q : MvPolynomial τ K}
    (h : ∀ m ∈ q.support, ∃ n, q.coeff m = p.coeff n) :
    q.mulHeight ≤ p.mulHeight := by
  rw [mulHeight_eq_finsupp, mulHeight_eq_finsupp]
  exact Finsupp.mulHeight_le_of_forall_exists_eq
    (by simpa only [finsupp_support_eq_support] using h)

/-- If every nonzero coefficient of `q` occurs among the coefficients of `p`, then
`q.logHeight ≤ p.logHeight`. -/
theorem logHeight_le_of_forall_exists_coeff_eq {p : MvPolynomial σ K} {q : MvPolynomial τ K}
    (h : ∀ m ∈ q.support, ∃ n, q.coeff m = p.coeff n) :
    q.logHeight ≤ p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  exact Real.log_le_log (mulHeight_pos q) (mulHeight_le_of_forall_exists_coeff_eq h)

/-- Dividing by a monomial selects a subset of coefficients, so it cannot increase the
multiplicative height. -/
theorem mulHeight_divMonomial_le (p : MvPolynomial σ K) (s : σ →₀ ℕ) :
    (p.divMonomial s).mulHeight ≤ p.mulHeight :=
  mulHeight_le_of_forall_exists_coeff_eq fun m _ ↦ ⟨s + m, coeff_divMonomial s p m⟩

/-- Dividing by a monomial cannot increase the logarithmic height. -/
theorem logHeight_divMonomial_le (p : MvPolynomial σ K) (s : σ →₀ ℕ) :
    (p.divMonomial s).logHeight ≤ p.logHeight :=
  logHeight_le_of_forall_exists_coeff_eq fun m _ ↦ ⟨s + m, coeff_divMonomial s p m⟩

/-- Taking the remainder modulo a monomial selects a subset of coefficients, so it cannot increase
the multiplicative height. -/
theorem mulHeight_modMonomial_le (p : MvPolynomial σ K) (s : σ →₀ ℕ) :
    (p.modMonomial s).mulHeight ≤ p.mulHeight :=
  mulHeight_le_of_forall_exists_coeff_eq fun m hm ↦ ⟨m, coeff_modMonomial_of_mem_support hm⟩

/-- Taking the remainder modulo a monomial cannot increase the logarithmic height. -/
theorem logHeight_modMonomial_le (p : MvPolynomial σ K) (s : σ →₀ ℕ) :
    (p.modMonomial s).logHeight ≤ p.logHeight :=
  logHeight_le_of_forall_exists_coeff_eq fun m hm ↦ ⟨m, coeff_modMonomial_of_mem_support hm⟩

end MvPolynomial
