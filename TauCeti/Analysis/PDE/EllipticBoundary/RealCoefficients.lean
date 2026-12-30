/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EllipticBoundary.DouglisNirenberg
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.MvPolynomial.Line.Restriction

/-!
# Proper ellipticity of real systems

For a frozen real differential system written in ordinary derivatives, substitution of
`∂ = iD` introduces different powers of `i` in different entries. Nevertheless, in the
Douglis–Nirenberg principal determinant the phase is constant, even for mixed orders.
This is the real-coefficient case of the root condition in Agmon, Douglis and Nirenberg,
*Estimates near the boundary for solutions of elliptic partial differential equations
satisfying general boundary conditions II* (1964), Section 1.

* `Matrix.det_douglisNirenbergSymbol_symbolOfRealDerivatives` identifies the phase.
* `Matrix.roots_det_mapMatrix_symbolOfRealDerivatives` identifies the normal roots with
  the complex roots of a real polynomial, so conjugation preserves multiplicities
  by `Polynomial.map_conj_aroots`.
* `Matrix.IsEllipticSymbol.two_mul_upperRootCount_det_of_real` gives proper ellipticity
  in every dimension, including the plane, without assuming even total order.
-/

public section

namespace Matrix

open Complex
open MvPolynomial hiding C X

variable {m n σ : Type*}

/-- The polynomial matrix in `D = -i∂` of a real system or boundary operator written in `∂`.
This converts all orders, before taking any principal part. -/
noncomputable def symbolOfRealDerivatives (L : Matrix m n (MvPolynomial σ ℝ)) :
    Matrix m n (MvPolynomial σ ℂ) :=
  L.map fun p ↦ rescale (fun _ ↦ I) (MvPolynomial.map (algebraMap ℝ ℂ) p)

/-- Each variable representing a partial derivative is replaced by `i` times that variable. -/
theorem symbolOfRealDerivatives_apply (L : Matrix m n (MvPolynomial σ ℝ)) (i : m) (j : n) :
    L.symbolOfRealDerivatives i j =
      rescale (fun _ ↦ I) (MvPolynomial.map (algebraMap ℝ ℂ) (L i j)) :=
  (rfl)

/-- A term of order `k` acquires the factor `i^k`. -/
@[simp]
theorem coeff_symbolOfRealDerivatives (L : Matrix m n (MvPolynomial σ ℝ))
    (i : m) (j : n) (d : σ →₀ ℕ) :
    (L.symbolOfRealDerivatives i j).coeff d = I ^ d.degree * ((L i j).coeff d : ℂ) := by
  rw [symbolOfRealDerivatives_apply, coeff_rescale, Finsupp.prod_pow_eq_pow_degree,
    coeff_map, Complex.coe_algebraMap]

/-- Changing derivative convention preserves the entrywise order bounds. -/
@[simp]
theorem hasDouglisNirenbergOrder_symbolOfRealDerivatives_iff
    (L : Matrix m n (MvPolynomial σ ℝ)) (s : m → ℤ) (t : n → ℤ) :
    L.symbolOfRealDerivatives.HasDouglisNirenbergOrder s t ↔ L.HasDouglisNirenbergOrder s t := by
  simp [hasDouglisNirenbergOrder_def, mem_support_iff, I_ne_zero]

/-- Principal projection commutes with the conversion from ordinary derivatives. -/
theorem douglisNirenbergSymbol_symbolOfRealDerivatives
    (L : Matrix m n (MvPolynomial σ ℝ)) (s : m → ℤ) (t : n → ℤ) :
    L.symbolOfRealDerivatives.douglisNirenbergSymbol s t =
      (L.douglisNirenbergSymbol s t).symbolOfRealDerivatives := by
  ext i j d
  by_cases h : (d.degree : ℤ) = s i + t j <;> simp [h]

variable [Fintype n] [DecidableEq n] (L : Matrix n n (MvPolynomial σ ℝ)) (s t : n → ℤ)

/-- The principal determinant picks up a single power of `i` given by the weight sum.
For weight sum `2m` this is `(-1)^m`. A negative weight sum forces both determinants to vanish. -/
theorem det_douglisNirenbergSymbol_symbolOfRealDerivatives :
    (L.symbolOfRealDerivatives.douglisNirenbergSymbol s t).det =
      MvPolynomial.C (I ^ ((∑ i, s i) + ∑ j, t j).toNat) *
        MvPolynomial.map (algebraMap ℝ ℂ) (L.douglisNirenbergSymbol s t).det := by
  rw [douglisNirenbergSymbol_symbolOfRealDerivatives, ← MvPolynomial.smul_eq_C_mul,
    ← ((L.isHomogeneous_det_douglisNirenbergSymbol s t).map (algebraMap ℝ ℂ)).rescale_const,
    RingHom.map_det, AlgHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp only [symbolOfRealDerivatives_apply, AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply]

/-- Ellipticity can be checked directly on the real principal determinant. -/
theorem isEllipticSymbol_douglisNirenbergSymbol_symbolOfRealDerivatives_iff :
    (L.symbolOfRealDerivatives.douglisNirenbergSymbol s t).IsEllipticSymbol ↔
      ∀ ξ : σ → ℝ, ξ ≠ 0 → eval ξ (L.douglisNirenbergSymbol s t).det ≠ 0 := by
  rw [isEllipticSymbol_iff]
  simp [-MvPolynomial.eval_map, det_douglisNirenbergSymbol_symbolOfRealDerivatives, I_ne_zero,
    ← Complex.coe_algebraMap, ← Function.comp_def, ← MvPolynomial.map_eval]

open Polynomial

/-- On any real line the normal roots, with multiplicity, are the complex roots of the
ordinary-derivative principal determinant restricted to that line. No ellipticity is required. -/
theorem roots_det_mapMatrix_symbolOfRealDerivatives (ξ ζ : σ → ℝ) :
    ((MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X)).mapMatrix
      (L.symbolOfRealDerivatives.douglisNirenbergSymbol s t)).det.roots =
      (MvPolynomial.aeval (fun i ↦ C (ξ i) + C (ζ i) * X)
        (L.douglisNirenbergSymbol s t).det).aroots ℂ := by
  rw [← AlgHom.map_det, det_douglisNirenbergSymbol_symbolOfRealDerivatives,
    map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  rw [roots_C_mul _ (pow_ne_zero _ I_ne_zero)]
  rw [aroots_def, MvPolynomial.map_aeval_C_add_C_mul_X]
  simp

/-- For an elliptic real system the sum of the weights is twice the number of upper
half-plane roots on each line through independent real vectors. -/
theorem IsEllipticSymbol.two_mul_upperRootCount_det_of_real
    {L : Matrix n n (MvPolynomial σ ℝ)} {s t : n → ℤ} {ξ ζ : σ → ℝ}
    (h : (L.symbolOfRealDerivatives.douglisNirenbergSymbol s t).IsEllipticSymbol)
    (hξζ : LinearIndependent ℝ ![ξ, ζ]) :
    2 * (((MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X)).mapMatrix
      (L.symbolOfRealDerivatives.douglisNirenbergSymbol s t)).det.upperRootCount : ℤ) =
      (∑ i, s i) + ∑ j, t j := by
  have hn := TauCeti.eval_ne_zero_of_linearIndependent ((isEllipticSymbol_iff _).mp h) hξζ
  have hr := h.eval_det_mapMatrix_ne_zero hξζ
  rw [← L.symbolOfRealDerivatives.natDegree_det_mapMatrix_douglisNirenbergSymbol
    (fun i ↦ (ξ i : ℂ)) hn, ← upperRootCount_add_lowerRootCount hr]
  simp only [upperRootCount_def, lowerRootCount_def, roots_det_mapMatrix_symbolOfRealDerivatives,
    Multiset.countP_eq_card_filter, filter_im_neg_aroots, Multiset.card_map, Nat.cast_add, two_mul]

end Matrix
