/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Scalar.Basic
public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.RingTheory.LaurentSeries.PolynomialPart

/-!
# Principal parts realized with a regular scalar multiplier

Multiplying polynomials in `j` by a nonzero regular Laurent series realizes every inclusive
principal part. Formal division supplies the series to be matched; no zero-free hypothesis on
the corresponding upper-half-plane function is needed for this algebraic construction.
This is the scalar version of the invertible leading-series argument in Gannon,
arXiv:1310.4458v1, §3.2, sketch of proof of Theorem 3.2.
-/

noncomputable section
public section

open Function Polynomial UpperHalfPlane
open TauCeti.PrincipalPartsOfVectorValuedModularForms

namespace TauCeti.ModularForm.VectorValued

/-- A nonzero regular Laurent multiplier times a polynomial in `j` matches any principal part. -/
theorem exists_polynomial_j_mul_coeff_eq (g F : LaurentSeries ℂ) (hg : g ≠ 0)
    (hregular : 0 ≤ g.orderTop) :
    ∃ P : ℂ[X], ∀ n ≤ (0 : ℤ),
      (g * aeval (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j) P).coeff n =
        F.coeff n := by
  let H := F / g
  let N := (-H.order).toNat
  have hN (n : ℤ) (hn : n < -(N : ℤ)) : H.coeff n = 0 := by
    apply HahnSeries.coeff_eq_zero_of_lt_order
    dsimp [N] at hn
    omega
  have hy : UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ∈
      TauCeti.LaurentSeries.coeffSubring (algebraMap ℂ ℂ).range := by
    apply TauCeti.LaurentSeries.mem_coeffSubring.mpr
    intro n
    exact ⟨(UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j).coeff n, by simp⟩
  have hy0 : ∀ n < (-1 : ℤ),
      (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j).coeff n = 0 := by
    intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [TauCeti.ModularForm.order_laurentQExpansion_j]
    exact hn
  obtain ⟨P, _, hP⟩ := TauCeti.LaurentSeries.exists_natDegree_le_and_coeff_aeval_eq
    hy hy0 TauCeti.ModularForm.laurentQExpansion_j_coeff_neg_one hN
    (fun n _ ↦ ⟨H.coeff n, by simp⟩)
  let E := aeval (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j) P - H
  have hE : (1 : WithTop ℤ) ≤ E.orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro n hn
    have hn0 : n ≤ 0 := by have := WithTop.coe_lt_coe.mp hn; omega
    dsimp [E]
    rw [hP n hn0, sub_self]
  have hprod : (1 : WithTop ℤ) ≤ (g * E).orderTop := by
    exact (zero_add (1 : WithTop ℤ)).symm.le.trans
      ((add_le_add hregular hE).trans HahnSeries.orderTop_add_le_mul)
  have hgH : g * H = F := by dsimp [H]; field_simp
  refine ⟨P, fun n hn ↦ ?_⟩
  have hz : (g * E).coeff n = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (show n < 1 by omega)).trans_le hprod)
  dsimp [E] at hz
  rw [mul_sub, hgH, HahnSeries.coeff_sub] at hz
  exact sub_eq_zero.mp hz

end TauCeti.ModularForm.VectorValued
