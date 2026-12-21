/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EllipticBoundary.ProperEllipticity
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Douglis–Nirenberg principal symbols

Freeze the coefficients at a point and write each differential operator as a polynomial in
`D = -i∂`. In a system `L` the order bound for entry `(i, j)` is the sum of an equation weight
`s i` and an unknown weight `t j`. The same convention applies to a rectangular matrix of
boundary operators, with the boundary weights in place of `s`.

`Matrix.douglisNirenbergSymbol` extracts the part of precisely the prescribed order, using
integer degrees so that negative orders give zero, not the constant term. Shifting the row and
column weights by opposite constants preserves both the order bounds and the principal symbol.
In particular one can subtract the largest equation weight from all row weights.

For a square system the principal determinant is homogeneous of degree `(∑ i, s i) + ∑ j, t j`.
This reduces proper ellipticity to the scalar polynomial case: on every line determined by two
independent real vectors, the determinant of an elliptic principal symbol has the prescribed
degree and no real roots. The half-plane root counts are locally constant in the pair of
vectors. In dimension at least three, exactly half the roots lie in the upper half-plane,
counted with multiplicity.

## References

* S. Agmon, A. Douglis, L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions II*, Comm. Pure Appl.
  Math. 17 (1964), Section 1.
-/

public section

namespace Matrix

open MvPolynomial hiding C X

variable {m n σ R : Type*}

private theorem weight_one_int (d : σ →₀ ℕ) : Finsupp.weight (1 : σ → ℤ) d = (d.degree : ℤ) := by
  simpa [Function.comp_def, Pi.one_def, Finsupp.degree_eq_weight_one] using
    Finsupp.weight_comp (Nat.castAddMonoidHom ℤ) (fun _ ↦ 1) d

section Orders

variable [CommSemiring R] (L : Matrix m n (MvPolynomial σ R)) (s : m → ℤ) (t : n → ℤ)

/-- The order bounds of a frozen Douglis–Nirenberg system or boundary operator. Every monomial
in entry `(i, j)` must have degree at most `s i + t j`. -/
def HasDouglisNirenbergOrder : Prop :=
  ∀ i j, ∀ d ∈ (L i j).support, (d.degree : ℤ) ≤ s i + t j

/-- The entrywise monomial criterion for the Douglis–Nirenberg order bounds. -/
theorem hasDouglisNirenbergOrder_def : L.HasDouglisNirenbergOrder s t ↔
    ∀ i j, ∀ d ∈ (L i j).support, (d.degree : ℤ) ≤ s i + t j :=
  (Iff.rfl)

/-- An admissible system has zero entries wherever the order bound is negative. -/
theorem HasDouglisNirenbergOrder.apply_eq_zero {L : Matrix m n (MvPolynomial σ R)}
    {s : m → ℤ} {t : n → ℤ} (hL : L.HasDouglisNirenbergOrder s t) {i : m} {j : n}
    (h : s i + t j < 0) : L i j = 0 := by
  by_contra hne
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hne
  exact h.not_ge ((Int.natCast_nonneg _).trans (hL i j d (mem_support_iff.mpr hd)))

/-- The principal symbol with row weights `s` and column weights `t`. This projection is
defined on all matrices, independently of whether the order bounds hold. -/
noncomputable def douglisNirenbergSymbol : Matrix m n (MvPolynomial σ R) :=
  of fun i j ↦ weightedHomogeneousComponent 1 (s i + t j) (L i j)

/-- Entry `(i, j)` is the homogeneous component of integer degree `s i + t j`. -/
theorem douglisNirenbergSymbol_apply (i : m) (j : n) :
    L.douglisNirenbergSymbol s t i j = weightedHomogeneousComponent 1 (s i + t j) (L i j) :=
  (rfl)

/-- A coefficient survives the principal projection precisely at the prescribed degree. -/
@[simp]
theorem coeff_douglisNirenbergSymbol (i : m) (j : n) (d : σ →₀ ℕ) :
    (L.douglisNirenbergSymbol s t i j).coeff d =
      if (d.degree : ℤ) = s i + t j then (L i j).coeff d else 0 := by
  rw [douglisNirenbergSymbol_apply, coeff_weightedHomogeneousComponent, weight_one_int]

/-- The principal symbol itself satisfies the order bounds, even for an arbitrary input. -/
@[simp]
theorem hasDouglisNirenbergOrder_douglisNirenbergSymbol :
    (L.douglisNirenbergSymbol s t).HasDouglisNirenbergOrder s t := by
  intro i j d hd
  rw [mem_support_iff, coeff_douglisNirenbergSymbol] at hd
  split at hd <;> simp_all

/-- Projecting to the principal symbol twice has the same effect as projecting once. -/
@[simp]
theorem douglisNirenbergSymbol_douglisNirenbergSymbol :
    (L.douglisNirenbergSymbol s t).douglisNirenbergSymbol s t = L.douglisNirenbergSymbol s t := by
  ext i j : 1
  simp only [douglisNirenbergSymbol_apply]
  apply weightedHomogeneousComponent_eq_self
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- Opposite shifts of the row and column weights preserve admissibility. -/
@[simp]
theorem hasDouglisNirenbergOrder_add_sub_iff (c : ℤ) :
    L.HasDouglisNirenbergOrder (fun i ↦ s i + c) (fun j ↦ t j - c) ↔
      L.HasDouglisNirenbergOrder s t := by
  simp only [hasDouglisNirenbergOrder_def, add_add_sub_cancel]

/-- Opposite shifts of the row and column weights leave the principal symbol unchanged. -/
@[simp]
theorem douglisNirenbergSymbol_add_sub (c : ℤ) :
    L.douglisNirenbergSymbol (fun i ↦ s i + c) (fun j ↦ t j - c) =
      L.douglisNirenbergSymbol s t := by
  ext i j : 1
  simp only [douglisNirenbergSymbol_apply, add_add_sub_cancel]

end Orders

section Determinant

variable [CommRing R] [Fintype n] [DecidableEq n]
    (L : Matrix n n (MvPolynomial σ R)) (s t : n → ℤ)

/-- Every monomial in the principal determinant has degree the sum of the weights, including
when some individual entries have negative order bounds. -/
theorem degree_eq_of_coeff_det_douglisNirenbergSymbol_ne_zero {d : σ →₀ ℕ}
    (hd : (L.douglisNirenbergSymbol s t).det.coeff d ≠ 0) :
    (d.degree : ℤ) = (∑ i, s i) + ∑ j, t j := by
  have h := (L.douglisNirenbergSymbol s t).isWeightedHomogeneous_det (w := 1) s t fun i j ↦ by
    rw [douglisNirenbergSymbol_apply]
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  simpa only [weight_one_int] using h hd

/-- The principal determinant is homogeneous of the prescribed degree. A negative weight sum
truncates to degree `0`; in that case `degree_eq_of_coeff_det_douglisNirenbergSymbol_ne_zero`
rules out every nonzero coefficient. -/
theorem isHomogeneous_det_douglisNirenbergSymbol :
    (L.douglisNirenbergSymbol s t).det.IsHomogeneous ((∑ i, s i) + ∑ j, t j).toNat := by
  intro d hd
  rw [← L.degree_eq_of_coeff_det_douglisNirenbergSymbol_ne_zero s t hd, Int.toNat_natCast]
  rw [Finsupp.degree_eq_weight_one, Pi.one_def]

/-- A nonzero principal determinant has total degree exactly the signed weight sum. In
particular, that sum is nonnegative without imposing any sign conditions on the weights. -/
theorem totalDegree_det_douglisNirenbergSymbol (h : (L.douglisNirenbergSymbol s t).det ≠ 0) :
    ((L.douglisNirenbergSymbol s t).det.totalDegree : ℤ) = (∑ i, s i) + ∑ j, t j := by
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero h
  rw [(L.isHomogeneous_det_douglisNirenbergSymbol s t).totalDegree h,
    ← L.degree_eq_of_coeff_det_douglisNirenbergSymbol_ne_zero s t hd, Int.toNat_natCast]

end Determinant

section Ellipticity

variable [Fintype n] [DecidableEq n]

/-- Ellipticity of a frozen principal symbol: the symbol matrix is nonsingular at every
nonzero real frequency. For a full system `L`, apply this to `L.douglisNirenbergSymbol s t`. -/
def IsEllipticSymbol (A : Matrix n n (MvPolynomial σ ℂ)) : Prop :=
  ∀ ξ : σ → ℝ, ξ ≠ 0 → ((eval (fun i ↦ (ξ i : ℂ))).mapMatrix A).det ≠ 0

/-- The ellipticity test on the matrix of evaluated entries. -/
theorem isEllipticSymbol_def (A : Matrix n n (MvPolynomial σ ℂ)) :
    A.IsEllipticSymbol ↔
      ∀ ξ : σ → ℝ, ξ ≠ 0 → ((eval (fun i ↦ (ξ i : ℂ))).mapMatrix A).det ≠ 0 :=
  (Iff.rfl)

/-- Ellipticity is the scalar nonvanishing condition on the polynomial determinant. -/
theorem isEllipticSymbol_iff (A : Matrix n n (MvPolynomial σ ℂ)) :
    A.IsEllipticSymbol ↔ ∀ ξ : σ → ℝ, ξ ≠ 0 → eval (fun i ↦ (ξ i : ℂ)) A.det ≠ 0 := by
  simp only [isEllipticSymbol_def, RingHom.map_det]

open Polynomial

variable {A L : Matrix n n (MvPolynomial σ ℂ)} {s t : n → ℤ} {ξ ζ : σ → ℝ}

/-- The determinant of the symbol restricted to a line through independent real vectors
has no real root. -/
theorem IsEllipticSymbol.eval_det_mapMatrix_ne_zero (h : A.IsEllipticSymbol)
    (hξζ : LinearIndependent ℝ ![ξ, ζ]) (τ : ℝ) :
    ((MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X)).mapMatrix A).det.eval
      (τ : ℂ) ≠ 0 := by
  rw [← AlgHom.map_det]
  exact TauCeti.eval_aeval_C_add_C_mul_X_ne_zero ((isEllipticSymbol_iff A).mp h) hξζ τ

/-- In a nonzero real direction the degree of the normal polynomial of an elliptic system is
exactly the sum of its equation and unknown weights. -/
theorem IsEllipticSymbol.natDegree_det_mapMatrix
    (h : (L.douglisNirenbergSymbol s t).IsEllipticSymbol) (ξ : σ → ℝ) (hζ : ζ ≠ 0) :
    (((MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X)).mapMatrix
      (L.douglisNirenbergSymbol s t)).det.natDegree : ℤ) = (∑ i, s i) + ∑ j, t j := by
  have hne := (isEllipticSymbol_iff _).mp h ζ hζ
  have hdet : (L.douglisNirenbergSymbol s t).det ≠ 0 := fun heq ↦ hne (by rw [heq, map_zero])
  have hhom := L.isHomogeneous_det_douglisNirenbergSymbol s t
  rw [← AlgHom.map_det, natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hhom _ hne,
    ← hhom.totalDegree hdet, L.totalDegree_det_douglisNirenbergSymbol s t hdet]

/-- The leading coefficient of the normal determinant is the principal determinant evaluated
at the direction vector, independently of the starting point. -/
theorem IsEllipticSymbol.leadingCoeff_det_mapMatrix
    (h : (L.douglisNirenbergSymbol s t).IsEllipticSymbol) (ξ : σ → ℝ) (hζ : ζ ≠ 0) :
    ((MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X)).mapMatrix
      (L.douglisNirenbergSymbol s t)).det.leadingCoeff =
      ((MvPolynomial.eval (fun i ↦ (ζ i : ℂ))).mapMatrix (L.douglisNirenbergSymbol s t)).det := by
  rw [← AlgHom.map_det, ← RingHom.map_det]
  exact leadingCoeff_aeval_C_add_C_mul_X_of_isHomogeneous
    (L.isHomogeneous_det_douglisNirenbergSymbol s t) _ ((isEllipticSymbol_iff _).mp h ζ hζ)

open Filter Topology in
/-- The upper and lower half-plane root counts of an elliptic system are locally constant
at every linearly independent pair of real vectors, including in dimension two. -/
theorem IsEllipticSymbol.eventually_upperRootCount_eq_and_lowerRootCount_eq_det [Finite σ]
    (h : (L.douglisNirenbergSymbol s t).IsEllipticSymbol) (hξζ : LinearIndependent ℝ ![ξ, ζ]) :
    ∀ᶠ p in 𝓝 (ξ, ζ),
      ((MvPolynomial.aeval (fun i ↦ C (p.1 i : ℂ) + C (p.2 i : ℂ) * X)).mapMatrix
        (L.douglisNirenbergSymbol s t)).det.upperRootCount =
      ((MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X)).mapMatrix
        (L.douglisNirenbergSymbol s t)).det.upperRootCount ∧
      ((MvPolynomial.aeval (fun i ↦ C (p.1 i : ℂ) + C (p.2 i : ℂ) * X)).mapMatrix
        (L.douglisNirenbergSymbol s t)).det.lowerRootCount =
      ((MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X)).mapMatrix
        (L.douglisNirenbergSymbol s t)).det.lowerRootCount := by
  simpa only [← AlgHom.map_det] using
    TauCeti.eventually_upperRootCount_eq_and_lowerRootCount_eq_aeval_C_add_C_mul_X
      (L.isHomogeneous_det_douglisNirenbergSymbol s t) ((isEllipticSymbol_iff _).mp h) hξζ

/-- In dimension at least three every elliptic Douglis–Nirenberg system is properly elliptic:
its weight sum is twice the upper half-plane root count of every normal polynomial. -/
theorem IsEllipticSymbol.two_mul_upperRootCount_det_of_three_le [Fintype σ]
    (h : (L.douglisNirenbergSymbol s t).IsEllipticSymbol) (hd : 3 ≤ Fintype.card σ)
    (hξζ : LinearIndependent ℝ ![ξ, ζ]) :
    2 * (((MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X)).mapMatrix
      (L.douglisNirenbergSymbol s t)).det.upperRootCount : ℤ) = (∑ i, s i) + ∑ j, t j := by
  have hell := (isEllipticSymbol_iff _).mp h
  have hne := TauCeti.eval_ne_zero_of_linearIndependent hell hξζ
  have hhom := L.isHomogeneous_det_douglisNirenbergSymbol s t
  rw [← h.natDegree_det_mapMatrix ξ (ζ := ζ) (by simpa using hξζ.ne_zero 1), ← AlgHom.map_det,
    natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hhom _ hne]
  exact_mod_cast TauCeti.two_mul_upperRootCount_of_three_le hd hhom hell hξζ

end Ellipticity

end Matrix
