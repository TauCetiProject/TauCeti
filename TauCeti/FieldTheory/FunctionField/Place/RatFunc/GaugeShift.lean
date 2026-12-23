/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.LinearFactor.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Cartan.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.LinearAlgebra.Matrix.Polynomial.GaugeShift.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Local Smith types of the right-factor gauge

The rational matrix `I - X⁻¹ B` evaluates to the identity at infinity. Its local
Cartan/Smith exponents are `(-1, …, -1)` at `0` when `B` is invertible, `(0, …, 0, 1)`
at each simple nonzero characteristic root of `B`, and `(0, …, 0)` at infinity and at
finite places away from zero that do not divide the characteristic polynomial.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*,
  Ann. of Math. **160** (2004), Introduction (3q)–(7q) and Remark 4.14.
-/

public noncomputable section

open Polynomial TauCeti

namespace Matrix

section DegreeAndEndpoints

variable {K n : Type*} [Field K] [DecidableEq n]

private theorem one_apply_mem_integers (P : Place K (RatFunc K)) (i j : n) :
    (1 : Matrix n n (RatFunc K)) i j ∈ P.integers := by
  simp [Matrix.one_apply, apply_ite]

private theorem rightFactorGaugeRatFunc_mem_integers_of_inv_X_mem (P : Place K (RatFunc K))
    (hinv : (RatFunc.X : RatFunc K)⁻¹ ∈ P.integers) (B : Matrix n n K) (i j : n) :
    rightFactorGaugeRatFunc B i j ∈ P.integers := by
  rw [rightFactorGaugeRatFunc_apply]
  exact sub_mem (one_apply_mem_integers P i j) (mul_mem hinv (P.algebraMap_mem_integers _))

/-- Every entry of `rightFactorGaugeRatFunc B` is regular at `∞`. -/
theorem rightFactorGaugeRatFunc_mem_integers_infty (B : Matrix n n K) (i j : n) :
    rightFactorGaugeRatFunc B i j ∈ (Place.infty K).integers :=
  rightFactorGaugeRatFunc_mem_integers_of_inv_X_mem (Place.infty K)
    Place.inv_X_mem_integers_infty B i j

/-- At infinity the gauge evaluates entrywise to the identity matrix in the residue field. -/
theorem eval_infty_rightFactorGaugeRatFunc (B : Matrix n n K) (i j : n) :
    (Place.infty K).eval ⟨rightFactorGaugeRatFunc B i j,
      rightFactorGaugeRatFunc_mem_integers_infty B i j⟩ =
      (1 : Matrix n n (Place.infty K).ResidueField) i j := by
  have hinv_eval : (Place.infty K).eval
      ⟨(RatFunc.X : RatFunc K)⁻¹, Place.inv_X_mem_integers_infty⟩ = 0 := by
    rw [Place.eval_apply,
      (Place.infty K).residue_eq_zero_iff_ord_pos (inv_ne_zero RatFunc.X_ne_zero),
      Place.ord_infty_inv_X]
    exact one_pos
  have hsub : (⟨rightFactorGaugeRatFunc B i j, rightFactorGaugeRatFunc_mem_integers_infty B i j⟩ :
      (Place.infty K).integers) =
      ⟨(1 : Matrix n n (RatFunc K)) i j, one_apply_mem_integers _ i j⟩ -
        ⟨(RatFunc.X : RatFunc K)⁻¹, Place.inv_X_mem_integers_infty⟩ *
          ⟨RatFunc.C (B i j), (Place.infty K).algebraMap_mem_integers _⟩ :=
    Subtype.ext (by simp)
  rw [hsub, map_sub, map_mul, hinv_eval, zero_mul, sub_zero]
  have hone : (⟨(1 : Matrix n n (RatFunc K)) i j, one_apply_mem_integers _ i j⟩ :
      (Place.infty K).integers) = (1 : Matrix n n (Place.infty K).integers) i j :=
    Subtype.ext (by simp [Matrix.one_apply, apply_ite])
  rw [hone]
  simp [Matrix.one_apply, apply_ite]

/-- Under the canonical identification of the residue field at `∞` with `K`,
`rightFactorGaugeRatFunc B`
evaluates to the identity matrix. -/
theorem inftyResidueFieldEquiv_symm_eval_rightFactorGaugeRatFunc (B : Matrix n n K) (i j : n) :
    (Place.inftyResidueFieldEquiv K).symm
      ((Place.infty K).eval
        ⟨rightFactorGaugeRatFunc B i j, rightFactorGaugeRatFunc_mem_integers_infty B i j⟩) =
      (1 : Matrix n n K) i j := by
  rw [eval_infty_rightFactorGaugeRatFunc]
  simp [Matrix.one_apply, apply_ite]

/-- The right-factor gauge is integral at finite places away from zero. -/
theorem rightFactorGaugeRatFunc_mem_integers_adicOfIrreducible (B : Matrix n n K)
    {p : K[X]} (hp : Irreducible p) (hX : ¬ Associated p X) (i j : n) :
    rightFactorGaugeRatFunc B i j ∈ (Place.adicOfIrreducible hp).integers :=
  rightFactorGaugeRatFunc_mem_integers_of_inv_X_mem (Place.adicOfIrreducible hp)
    (Place.inv_X_mem_integers_adicOfIrreducible_of_not_associated hp hX) B i j

/-- At a nonzero finite point the rational gauge reduces to the pointwise gauge in the residue
field. -/
theorem eval_adicOfIrreducible_X_sub_C_rightFactorGaugeRatFunc (B : Matrix n n K)
    {a : K} (ha : a ≠ 0) (i j : n) :
    (Place.adicOfIrreducible (irreducible_X_sub_C a)).eval ⟨rightFactorGaugeRatFunc B i j,
      rightFactorGaugeRatFunc_mem_integers_adicOfIrreducible B (irreducible_X_sub_C a)
        (not_associated_X_sub_C_X ha) i j⟩ =
      algebraMap K (Place.adicOfIrreducible (irreducible_X_sub_C a)).ResidueField
        (rightFactorGauge a B i j) := by
  let P := Place.adicOfIrreducible (irreducible_X_sub_C a)
  let x : P.integers := ⟨RatFunc.X, Place.X_mem_integers_adicOfIrreducible _⟩
  let y : P.integers := ⟨(RatFunc.X : RatFunc K)⁻¹,
    Place.inv_X_mem_integers_adicOfIrreducible_of_not_associated (irreducible_X_sub_C a)
      (not_associated_X_sub_C_X ha)⟩
  have hx : P.eval x = algebraMap K P.ResidueField a := by
    rw [Place.eval_apply]
    exact Place.residue_X_adicOfIrreducible_X_sub_C a
  have hxy : x * y = 1 := Subtype.ext (mul_inv_cancel₀ RatFunc.X_ne_zero)
  have hy : P.eval y = algebraMap K P.ResidueField a⁻¹ := by
    rw [map_inv₀, ← hx]
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, hxy, map_one]
  have hsub : (⟨rightFactorGaugeRatFunc B i j,
      rightFactorGaugeRatFunc_mem_integers_adicOfIrreducible B (irreducible_X_sub_C a)
        (not_associated_X_sub_C_X ha) i j⟩ : P.integers) =
      (1 : Matrix n n P.integers) i j - y * algebraMap K P.integers (B i j) := by
    apply Subtype.ext
    simp [rightFactorGaugeRatFunc_apply, y, Matrix.one_apply, apply_ite]
  rw [hsub, map_sub, map_mul, hy, P.eval.commutes, rightFactorGauge_apply, map_sub, map_mul]
  simp [P, Matrix.one_apply, apply_ite]

end DegreeAndEndpoints

section Orders

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The determinant order is the characteristic polynomial order minus the pole contribution. -/
theorem _root_.TauCeti.Place.ord_det_rightFactorGaugeRatFunc
    (P : Place K (RatFunc K)) (B : Matrix n n K) :
    P.ord (rightFactorGaugeRatFunc B).det = -(Fintype.card n : ℤ) * P.ord RatFunc.X +
      P.ord (algebraMap K[X] (RatFunc K) B.charpoly) := by
  rw [det_rightFactorGaugeRatFunc, P.ord_mul (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))
      (RatFunc.algebraMap_ne_zero B.charpoly_monic.ne_zero),
    P.ord_pow, P.ord_inv, mul_neg, neg_mul]

/-- The determinant of `I - X⁻¹ B` has order `0` at `∞`. -/
theorem ord_infty_det_rightFactorGaugeRatFunc (B : Matrix n n K) :
    (Place.infty K).ord (rightFactorGaugeRatFunc B).det = 0 := by
  have hX : (Place.infty K).ord (RatFunc.X : RatFunc K) = -1 := by
    simpa only [Place.ord_inv, neg_eq_iff_eq_neg] using (Place.ord_infty_inv_X (k := K))
  rw [(Place.infty K).ord_det_rightFactorGaugeRatFunc, hX]
  simp [Place.ord_infty, RatFunc.intDegree_polynomial, B.charpoly_natDegree_eq_dim]

/-- When `B` is invertible, `det (I - X⁻¹ B)` has order `-n` at `0`. -/
theorem ord_adicOfIrreducible_X_det_rightFactorGaugeRatFunc {B : Matrix n n K} (hB : IsUnit B) :
    (Place.adicOfIrreducible (irreducible_X (R := K))).ord (rightFactorGaugeRatFunc B).det =
      -(Fintype.card n : ℤ) := by
  rw [Place.ord_det_rightFactorGaugeRatFunc, Place.ord_adicOfIrreducible_X_self,
    Place.ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd _ (not_X_dvd_charpoly_of_isUnit hB)]
  simp

/-- At a finite place other than `0`, the order of `det (I - X⁻¹ B)` is the multiplicity of its
irreducible polynomial in `B.charpoly`. -/
theorem ord_adicOfIrreducible_det_rightFactorGaugeRatFunc (B : Matrix n n K) {p : K[X]}
    (hp : Irreducible p) (hX : ¬ Associated p X) :
    (Place.adicOfIrreducible hp).ord (rightFactorGaugeRatFunc B).det =
      multiplicity p B.charpoly := by
  rw [Place.ord_det_rightFactorGaugeRatFunc, Place.ord_adicOfIrreducible_X_of_not_associated hp hX,
    Place.ord_adicOfIrreducible_algebraMap hp]; simp

/-- At a nonzero rational point `c`, the order of `det (I - X⁻¹ B)` is
`B.charpoly.rootMultiplicity c`. -/
theorem ord_adicOfIrreducible_X_sub_C_det_rightFactorGaugeRatFunc (B : Matrix n n K) {c : K}
    (hc : c ≠ 0) :
    (Place.adicOfIrreducible (irreducible_X_sub_C c)).ord (rightFactorGaugeRatFunc B).det =
      (B.charpoly.rootMultiplicity c : ℤ) := by
  classical
  rw [ord_adicOfIrreducible_det_rightFactorGaugeRatFunc B (irreducible_X_sub_C c)
      (not_associated_X_sub_C_X hc),
    Polynomial.rootMultiplicity_eq_multiplicity, ite_eq_right B.charpoly_monic.ne_zero]

end Orders

section SmithTypes

open Matrix.GeneralLinearGroup

variable {K : Type*} [Field K] {n : ℕ}

/-- At `z = ∞`, the Smith exponents of `rightFactorGaugeGL B` are all `0`. -/
@[simp] theorem cartanExponents_infty_rightFactorGaugeGL (B : Matrix (Fin n) (Fin n) K) :
    (rightFactorGaugeGL B).cartanExponents (Place.infty K).integers = 0 :=
  (Place.infty K).cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero
    (rightFactorGaugeGL B) (by
      rw [coe_rightFactorGaugeGL]
      exact rightFactorGaugeRatFunc_mem_integers_infty B)
    (by rw [coe_rightFactorGaugeGL, ord_infty_det_rightFactorGaugeRatFunc])

/-- At `z = 0`, when `B` is invertible, the Smith exponents of `rightFactorGaugeGL B` are all
`-1`. -/
theorem cartanExponents_adicOfIrreducible_X_rightFactorGaugeGL {B : Matrix (Fin n) (Fin n) K}
    (hB : IsUnit B) :
    (rightFactorGaugeGL B).cartanExponents
        (Place.adicOfIrreducible (irreducible_X (R := K))).integers = fun _ ↦ -1 := by
  let P₀ : Place K (RatFunc K) := Place.adicOfIrreducible (irreducible_X (R := K))
  have hX_unif : P₀.valuation.IsUniformizer (RatFunc.X : RatFunc K) :=
    P₀.isUniformizer_iff_ord_eq_one.mpr Place.ord_adicOfIrreducible_X_self
  obtain ⟨ϖ, hϖ, hπ⟩ := P₀.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer hX_unif
  let π := Units.mk0 _ hX_unif.ne_zero
  let C : GL (Fin n) (RatFunc K) := (isUnit_map_charmatrix_ratFunc B).unit
  have hC_zero : C.cartanExponents P₀.integers = 0 := by
    refine P₀.cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero C (fun i j ↦ ?_) ?_
    · rw [IsUnit.unit_spec, Matrix.map_apply]
      exact Place.algebraMap_mem_integers_adicOfIrreducible irreducible_X _
    · rw [IsUnit.unit_spec, det_map_charmatrix_ratFunc]
      exact Place.ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd _
        (not_X_dvd_charpoly_of_isUnit hB)
  have hfac : rightFactorGaugeGL B =
      Matrix.GeneralLinearGroup.scalar (Fin n) (π ^ (-1 : ℤ)) * C := by
    apply Units.ext
    rw [coe_rightFactorGaugeGL, rightFactorGaugeRatFunc_eq_inv_X_smul_charmatrix,
      Matrix.GeneralLinearGroup.coe_scalar_mul]
    simp [π, C]
  funext i
  rw [hfac, Matrix.GeneralLinearGroup.cartanExponents_scalar_zpow_mul (R := P₀.integers)
    (π := π) hϖ hπ (-1) C i, hC_zero]
  simp

/-- At a simple irreducible factor away from zero the last Smith exponent is one. -/
theorem cartanExponents_adicOfIrreducible_rightFactorGaugeGL_of_multiplicity_eq_one
    (B : Matrix (Fin n) (Fin n) K) {p : K[X]} (hp : Irreducible p)
    (hX : ¬ Associated p X) (hmult : multiplicity p B.charpoly = 1) :
    (rightFactorGaugeGL B).cartanExponents (Place.adicOfIrreducible hp).integers =
      fun i ↦ if i.val + 1 = n then 1 else 0 := by
  let P := Place.adicOfIrreducible hp
  have hnn : ∀ i, 0 ≤ (rightFactorGaugeGL B).cartanExponents P.integers i :=
    (Matrix.GeneralLinearGroup.cartanExponents_nonneg_iff (R := P.integers) _).mpr
      fun i j ↦ ⟨⟨rightFactorGaugeRatFunc B i j,
        rightFactorGaugeRatFunc_mem_integers_adicOfIrreducible B hp hX i j⟩, by
          rw [coe_rightFactorGaugeGL, ValuationSubring.algebraMap_apply]⟩
  have hsum : ∑ i, (rightFactorGaugeGL B).cartanExponents P.integers i = 1 := by
    rw [P.sum_cartanExponents_eq_ord_det, coe_rightFactorGaugeGL,
      ord_adicOfIrreducible_det_rightFactorGaugeRatFunc B hp hX, hmult]
    simp
  exact Matrix.GeneralLinearGroup.cartanExponents_eq_ite_of_nonneg_of_sum_eq_one hnn hsum

/-- At any finite place other than `0` whose irreducible polynomial does not divide `B.charpoly`,
the Smith exponents of `rightFactorGaugeGL B` are all `0`. -/
theorem cartanExponents_adicOfIrreducible_rightFactorGaugeGL_of_not_dvd
    (B : Matrix (Fin n) (Fin n) K) {p : K[X]} (hp : Irreducible p) (hX : ¬ Associated p X)
    (hdvd : ¬ p ∣ B.charpoly) :
    (rightFactorGaugeGL B).cartanExponents (Place.adicOfIrreducible hp).integers = 0 :=
  (Place.adicOfIrreducible hp).cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero
    (rightFactorGaugeGL B) (by
      rw [coe_rightFactorGaugeGL]
      exact rightFactorGaugeRatFunc_mem_integers_adicOfIrreducible B hp hX) (by
      rw [coe_rightFactorGaugeGL, ord_adicOfIrreducible_det_rightFactorGaugeRatFunc B hp hX,
        multiplicity_eq_zero_of_not_dvd hdvd, Nat.cast_zero])

open scoped Classical in
/-- Complete classification of the local Smith exponents of `rightFactorGaugeGL B` across all
places of `K(X)` when `B` has distinct nonzero eigenvalues `a : Fin n → K`. -/
theorem cartanExponents_rightFactorGaugeGL_of_charpoly_eq_prod {B : Matrix (Fin n) (Fin n) K}
    {a : Fin n → K} (hB : B.charpoly = ∏ j, (X - C (a j)))
    (hinj : Function.Injective a) (ha : ∀ j, a j ≠ 0) (P : Place K (RatFunc K)) :
    (rightFactorGaugeGL B).cartanExponents P.integers =
      if P = Place.adicOfIrreducible (irreducible_X (R := K)) then fun _ ↦ -1
      else if ∃ j, P = Place.adicOfIrreducible (irreducible_X_sub_C (a j)) then
        fun i : Fin n ↦ if i.val + 1 = n then 1 else 0
      else 0 := by
  have hBunit : IsUnit B := by
    rw [isUnit_iff_not_X_dvd_charpoly, hB, X_dvd_iff, coeff_zero_eq_eval_zero, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by simpa using ha j
  by_cases hP0 : P = Place.adicOfIrreducible (irreducible_X (R := K))
  · subst hP0; simpa using cartanExponents_adicOfIrreducible_X_rightFactorGaugeGL hBunit
  · rw [ite_eq_right hP0]
    by_cases hPa : ∃ j, P = Place.adicOfIrreducible (irreducible_X_sub_C (a j))
    · obtain ⟨j, rfl⟩ := hPa
      rw [ite_eq_left ⟨j, rfl⟩]
      have hfilt : ({i ∈ Finset.univ | a i = a j} : Finset (Fin n)) = {j} := by
        ext k; simp [hinj.eq_iff]
      have hmult : B.charpoly.rootMultiplicity (a j) = 1 := by
        rw [hB, Polynomial.rootMultiplicity_prod_X_sub_C_map, hfilt, Finset.card_singleton]
      rw [Polynomial.rootMultiplicity_eq_multiplicity, ite_eq_right B.charpoly_monic.ne_zero]
        at hmult
      exact cartanExponents_adicOfIrreducible_rightFactorGaugeGL_of_multiplicity_eq_one B
        (irreducible_X_sub_C (a j)) (not_associated_X_sub_C_X (ha j)) hmult
    · rw [ite_eq_right hPa]
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨p, hp, rfl⟩
      · exact cartanExponents_infty_rightFactorGaugeGL B
      · have hX : ¬ Associated p X := fun h ↦
          hP0 ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hp irreducible_X).mpr h)
        have hndvd : ¬ p ∣ B.charpoly := fun hdvd ↦ by
          obtain ⟨j, -, hj⟩ := (irreducible_iff_prime.mp hp).exists_mem_finset_dvd (hB ▸ hdvd)
          exact hPa ⟨j, (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hp
            (irreducible_X_sub_C (a j))).mpr (hp.associated_of_dvd (irreducible_X_sub_C _) hj)⟩
        exact cartanExponents_adicOfIrreducible_rightFactorGaugeGL_of_not_dvd B hp hX hndvd

end SmithTypes

end Matrix
