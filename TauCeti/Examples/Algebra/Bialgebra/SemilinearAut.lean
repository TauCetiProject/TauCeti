/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
public import TauCeti.Algebra.Bialgebra.SemilinearAut
import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# Two semilinear automorphisms of the complex multiplicative group

Complex conjugation has two different semilinear lifts to the coordinate ring `ℂ[T;T⁻¹]` of the
multiplicative group over `ℂ`:

* `split` conjugates the coefficients and fixes `T`. The base-change equivalence
  `ℂ ⊗[ℝ] ℝ[T;T⁻¹] ≃ ℂ[T;T⁻¹]` carries the standard automorphism for the real form `ℝ[T;T⁻¹]` to
  `split`, and the complex points that `split` fixes are the nonzero real numbers.
* `circle` conjugates the coefficients and sends `T` to `T⁻¹`. The complex points it fixes are the
  numbers of absolute value `1`.

These are the semilinear automorphisms of the two real forms of the multiplicative group, the split
one-dimensional torus and the circle.
-/

public section

open LaurentPolynomial WithConv
open scoped ComplexConjugate TensorProduct

namespace TauCeti.Examples.ComplexMultiplicativeGroup

-- A semilinear equivalence over a scalar automorphism needs its inverse pair. Mathlib does not
-- register this pair globally.
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private theorem mapRingEquiv_C_mul_T (a : ℂ) (n : ℤ) :
    AddMonoidAlgebra.mapRingEquiv ℤ Complex.conjAe.toRingEquiv (C a * T n) = C (conj a) * T n := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapRingEquiv_single, single_eq_C_mul_T,
    AlgEquiv.coe_toRingEquiv, Complex.conjAe_coe]

private noncomputable def conjLinearEquiv :
    ℂ[T;T⁻¹] ≃ₛₗ[(Complex.conjAe.toRingEquiv : ℂ →+* ℂ)] ℂ[T;T⁻¹] :=
  { AddMonoidAlgebra.mapRingEquiv ℤ Complex.conjAe.toRingEquiv with
    map_smul' := fun c p ↦ by ext n; simp }

private theorem conjLinearEquiv_C_mul_T (a : ℂ) (n : ℤ) :
    conjLinearEquiv (C a * T n) = C (conj a) * T n :=
  mapRingEquiv_C_mul_T a n

private theorem conjLinearEquiv_T (n : ℤ) : conjLinearEquiv (T n) = T n := by
  simpa using conjLinearEquiv_C_mul_T 1 n

private theorem counit_conjLinearEquiv (p : ℂ[T;T⁻¹]) :
    Coalgebra.counit (R := ℂ) (conjLinearEquiv p) =
      Complex.conjAe.toRingEquiv (Coalgebra.counit p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    rw [conjLinearEquiv_C_mul_T, counit_C_mul_T, counit_C_mul_T, CommSemiring.counit_apply,
      CommSemiring.counit_apply, AlgEquiv.coe_toRingEquiv, Complex.conjAe_coe]

private theorem comul_conjLinearEquiv (p : ℂ[T;T⁻¹]) :
    Coalgebra.comul (R := ℂ) (conjLinearEquiv p) =
      TensorProduct.map conjLinearEquiv.toLinearMap conjLinearEquiv.toLinearMap
        (Coalgebra.comul p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    rw [conjLinearEquiv_C_mul_T, comul_C_mul_T_self, comul_C_mul_T_self,
      TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, conjLinearEquiv_T,
      conjLinearEquiv_C_mul_T]

/-- Conjugation of the coefficients of Laurent polynomials. -/
noncomputable def split : SemilinearAut ℂ[T;T⁻¹] Complex.conjAe.toRingEquiv where
  toLinearEquiv := conjLinearEquiv
  map_mul' := map_mul (AddMonoidAlgebra.mapRingEquiv ℤ Complex.conjAe.toRingEquiv)
  counit_apply' := counit_conjLinearEquiv
  comul_apply' := comul_conjLinearEquiv

/-- `split` conjugates the coefficients. -/
theorem split_apply (p : ℂ[T;T⁻¹]) :
    split p = AddMonoidAlgebra.mapRingEquiv ℤ Complex.conjAe.toRingEquiv p :=
  (rfl)

@[simp]
theorem split_C_mul_T (a : ℂ) (n : ℤ) : split (C a * T n) = C (conj a) * T n :=
  conjLinearEquiv_C_mul_T a n

@[simp]
theorem split_T (n : ℤ) : split (T n) = T n :=
  conjLinearEquiv_T n

/-- The base-change equivalence `ℂ ⊗[ℝ] ℝ[T;T⁻¹] ≃ ℂ[T;T⁻¹]` carries the standard semilinear
automorphism over complex conjugation to `split`. -/
theorem scalarTensorBialgEquiv_standard (x : ℂ ⊗[ℝ] ℝ[T;T⁻¹]) :
    AddMonoidAlgebra.scalarTensorBialgEquiv ℝ ℂ (G := ℤ)
        (SemilinearAut.standard ℝ[T;T⁻¹] Complex.conjAe x) =
      split (AddMonoidAlgebra.scalarTensorBialgEquiv ℝ ℂ (G := ℤ) x) := by
  have h := AddMonoidAlgebra.scalarTensorBialgEquiv_smul_symm Complex.conjAe
    (AddMonoidAlgebra.scalarTensorBialgEquiv ℝ ℂ (G := ℤ) x)
  rw [BialgEquiv.symm_apply_apply] at h
  rw [SemilinearAut.standard_apply, h, split_apply]

/-- The inversion `T ↦ T⁻¹`, as a bialgebra automorphism of `ℂ[T;T⁻¹]`. -/
noncomputable def inversion : ℂ[T;T⁻¹] ≃ₐc[ℂ] ℂ[T;T⁻¹] :=
  AddMonoidAlgebra.domCongrBialgEquiv ℂ ℂ (AddEquiv.neg ℤ)

@[simp]
theorem inversion_C_mul_T (a : ℂ) (n : ℤ) : inversion (C a * T n) = C a * T (-n) := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, inversion,
    AddMonoidAlgebra.domCongrBialgEquiv_single, AddEquiv.neg_apply]

/-- Conjugation of the coefficients of Laurent polynomials, composed with `T ↦ T⁻¹`. -/
noncomputable def circle : SemilinearAut ℂ[T;T⁻¹] Complex.conjAe.toRingEquiv :=
  ((SemilinearAut.equivBialgEquiv.symm inversion).comp split).cast (one_mul _)

@[simp]
theorem circle_C_mul_T (a : ℂ) (n : ℤ) : circle (C a * T n) = C (conj a) * T (-n) := by
  simp [circle, -single_eq_C_mul_T]

@[simp]
theorem circle_T (n : ℤ) : circle (T n) = T (-n) := by
  simpa using circle_C_mul_T 1 n

/-- The two semilinear automorphisms over complex conjugation are different. -/
theorem split_ne_circle : split ≠ circle := fun h ↦ by
  have hT : (T 1 : ℂ[T;T⁻¹]) = T (-1) := by rw [← split_T, h, circle_T]
  have hc := congrArg (fun p : ℂ[T;T⁻¹] ↦ p.coeff 1) hT
  simp only [T_apply] at hc
  norm_num at hc

private theorem point_T_neg_one_mul (x : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ) : x (T (-1)) * x (T 1) = 1 := by
  rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]

/-- A complex point of the multiplicative group is fixed by `split` exactly when its coordinate is
a nonzero real number. -/
theorem split_toPointsAut_eq_self_iff (x : WithConv (ℂ[T;T⁻¹] →ₐ[ℂ] ℂ)) :
    split.toPointsAut x = x ↔ ∃ r : ℝˣ, x.ofConv (T 1) = ((r : ℝ) : ℂ) := by
  have hx : (split.toPointsAut x).ofConv (T 1) = conj (x.ofConv (T 1)) := by
    simpa using split.toPointsAut_apply_apply x (T 1)
  have h0 : x.ofConv (T 1) ≠ 0 := right_ne_zero_of_mul_eq_one (point_T_neg_one_mul x.ofConv)
  constructor
  · intro h
    rw [h] at hx
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 hx.symm
    exact ⟨Units.mk0 r fun hr0 ↦ h0 (by rw [hr, hr0, Complex.ofReal_zero]), hr⟩
  · rintro ⟨r, hr⟩
    exact WithConv.ext (LaurentPolynomial.algHom_ext (hx.trans (by rw [hr, Complex.conj_ofReal])))

/-- A complex point of the multiplicative group is fixed by `circle` exactly when its coordinate
has absolute value `1`. -/
theorem circle_toPointsAut_eq_self_iff (x : WithConv (ℂ[T;T⁻¹] →ₐ[ℂ] ℂ)) :
    circle.toPointsAut x = x ↔ ‖x.ofConv (T 1)‖ = 1 := by
  have hx : (circle.toPointsAut x).ofConv (T 1) = (conj (x.ofConv (T 1)))⁻¹ := by
    rw [← map_inv₀, ← eq_inv_of_mul_eq_one_left (point_T_neg_one_mul x.ofConv)]
    simpa using circle.toPointsAut_apply_apply x (T (-1))
  have h0 : x.ofConv (T 1) ≠ 0 := right_ne_zero_of_mul_eq_one (point_T_neg_one_mul x.ofConv)
  constructor
  · intro h
    rw [h] at hx
    have hn : ‖x.ofConv (T 1)‖ * ‖x.ofConv (T 1)‖ = 1 := by
      nth_rw 1 [hx]
      rw [norm_inv, RCLike.norm_conj, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [sq, hn])
  · intro h
    exact WithConv.ext (LaurentPolynomial.algHom_ext
      (hx.trans (by rw [← Complex.inv_eq_conj h, inv_inv])))

end TauCeti.Examples.ComplexMultiplicativeGroup
