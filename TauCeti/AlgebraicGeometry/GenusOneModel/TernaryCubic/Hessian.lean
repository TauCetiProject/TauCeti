/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GenusOneModel.TernaryCubic.Invariants
public import TauCeti.RingTheory.LocalRing.Hessian
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The Hessian of a ternary cubic and the Hesse pencil

The Hessian of a ternary cubic `U` is again a ternary cubic, `H(U) = -½ det(∂²U)`, with Fisher's
normalisation. The determinant of the matrix of second partial derivatives is divisible by `2` as
an integral polynomial, so `H(U)` is defined over every commutative ring. It is a covariant of
weight two: `H(g • U) = (det g)² g • H(U)` for `g ∈ 𝒢₃`.

The invariants `c₄` and `c₆` of `U` describe the Hessian on the Hesse pencil spanned by `U` and
`H(U)`: for all scalars `r` and `s`,

`H(rU + sH) = 3(c₄r²s + 2c₆rs² + c₄²s³) U + (r³ - 3c₄rs² - 2c₆s³) H`, where `H = H(U)`.

This is the identity by which Fisher normalises `c₄` and `c₆`, so it identifies the invariants
defined through the `a`-invariants with his.

## Main definitions

* `TauCeti.GenusOneModel.TernaryCubic.hessian`: the Hessian of a ternary cubic.

## Main results

* `TauCeti.GenusOneModel.TernaryCubic.two_mul_hessian`: `2 H(U) = -det(∂²U)`.
* `TauCeti.GenusOneModel.TernaryCubic.hessian_linearSubstRep`,
  `TauCeti.GenusOneModel.TernaryCubic.hessian_rep`: covariance, of weight two.
* `TauCeti.GenusOneModel.TernaryCubic.hessian_smul_add_smul_hessian`: the Hesse pencil identity.
* `TauCeti.GenusOneModel.TernaryCubic.hessian_hessian`: `H(H(U)) = 3c₄² U - 2c₆ H(U)`.

## Implementation notes

By covariance, an identity between covariants over an infinite domain holds as soon as it holds for
the coefficient of `x³` of every cubic: a substitution moves any point with nonzero first
coordinate to `(1 : 0 : 0)`. The Hesse pencil identity is checked on that one coefficient.

## References

* T. Fisher, *The invariants of a genus one curve*, Proc. Lond. Math. Soc. (3) 97 (2008),
  753–782, §7.2.
-/

public section

open MvPolynomial Matrix MulOpposite

namespace TauCeti.GenusOneModel.TernaryCubic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The coefficients of the Hessian of the ternary cubic with coefficients `v`. -/
private def hessianCoeff (v : Fin 10 → R) : Fin 10 → R :=
  let a := v 0
  let b := v 1
  let c := v 2
  let a₂ := v 3
  let a₃ := v 4
  let b₁ := v 5
  let b₃ := v 6
  let c₁ := v 7
  let c₂ := v 8
  let m := v 9
  ![4 * a₂ ^ 2 * c₁ + 4 * a₃ ^ 2 * b₁ + 3 * a * m ^ 2 - 12 * a * b₁ * c₁ - 4 * a₂ * a₃ * m,
     4 * a₂ * b₃ ^ 2 + 4 * b₁ ^ 2 * c₂ + 3 * b * m ^ 2 - 12 * a₂ * b * c₂ - 4 * b₁ * b₃ * m,
     4 * a₃ * c₂ ^ 2 + 4 * b₃ * c₁ ^ 2 + 3 * c * m ^ 2 - 12 * a₃ * b₃ * c - 4 * c₁ * c₂ * m,
     12 * a * b₃ * m + 12 * a₃ ^ 2 * b + 4 * a₂ * b₁ * c₁ + 4 * a₂ ^ 2 * c₂ - 36 * a * b * c₁ -
       12 * a * b₁ * c₂ - 8 * a₂ * a₃ * b₃ - a₂ * m ^ 2,
     12 * a * c₂ * m + 12 * a₂ ^ 2 * c + 4 * a₃ * b₁ * c₁ + 4 * a₃ ^ 2 * b₃ - 36 * a * b₁ * c -
       12 * a * b₃ * c₁ - 8 * a₂ * a₃ * c₂ - a₃ * m ^ 2,
     12 * a * b₃ ^ 2 + 12 * a₃ * b * m + 4 * a₂ * b₁ * c₂ + 4 * b₁ ^ 2 * c₁ - 36 * a * b * c₂ -
       12 * a₂ * b * c₁ - 8 * a₃ * b₁ * b₃ - b₁ * m ^ 2,
     12 * b * c₁ * m + 12 * b₁ ^ 2 * c + 4 * a₂ * b₃ * c₂ + 4 * a₃ * b₃ ^ 2 - 36 * a₂ * b * c -
       12 * a₃ * b * c₂ - 8 * b₁ * b₃ * c₁ - b₃ * m ^ 2,
     12 * a * c₂ ^ 2 + 12 * a₂ * c * m + 4 * a₃ * b₃ * c₁ + 4 * b₁ * c₁ ^ 2 - 36 * a * b₃ * c -
       12 * a₃ * b₁ * c - 8 * a₂ * c₁ * c₂ - c₁ * m ^ 2,
     12 * b * c₁ ^ 2 + 12 * b₁ * c * m + 4 * a₂ * c₂ ^ 2 + 4 * a₃ * b₃ * c₂ - 36 * a₃ * b * c -
       12 * a₂ * b₃ * c - 8 * b₁ * c₁ * c₂ - c₂ * m ^ 2,
     12 * a * b₃ * c₂ + 12 * a₂ * b₁ * c + 12 * a₃ * b * c₁ + 4 * a₂ * c₂ * m +
       4 * a₃ * b₃ * m + 4 * b₁ * c₁ * m - 108 * a * b * c - 12 * a₂ * b₃ * c₁ -
       12 * a₃ * b₁ * c₂ - m ^ 3]

/-- The **Hessian** `H(U) = -½ det(∂²U)` of a ternary cubic (`TernaryCubic.two_mul_hessian`), a
ternary cubic whose coefficients are integral polynomials of degree three in those of `U`
(`TernaryCubic.coeffEquiv_hessian`). -/
noncomputable def hessian (U : homogeneousSubmodule (Fin 3) R 3) :
    homogeneousSubmodule (Fin 3) R 3 :=
  (coeffEquiv R).symm (hessianCoeff (coeffEquiv R U))

private theorem coeffEquiv_hessian_eq (U : homogeneousSubmodule (Fin 3) R 3) :
    coeffEquiv R (hessian U) = hessianCoeff (coeffEquiv R U) := by
  simp [hessian]

/-- The ten coefficients of the Hessian of a ternary cubic. -/
theorem coeffEquiv_hessian (U : homogeneousSubmodule (Fin 3) R 3) :
    coeffEquiv R (hessian U) =
      let a := coeffEquiv R U 0
      let b := coeffEquiv R U 1
      let c := coeffEquiv R U 2
      let a₂ := coeffEquiv R U 3
      let a₃ := coeffEquiv R U 4
      let b₁ := coeffEquiv R U 5
      let b₃ := coeffEquiv R U 6
      let c₁ := coeffEquiv R U 7
      let c₂ := coeffEquiv R U 8
      let m := coeffEquiv R U 9
      ![4 * a₂ ^ 2 * c₁ + 4 * a₃ ^ 2 * b₁ + 3 * a * m ^ 2 - 12 * a * b₁ * c₁ - 4 * a₂ * a₃ * m,
         4 * a₂ * b₃ ^ 2 + 4 * b₁ ^ 2 * c₂ + 3 * b * m ^ 2 - 12 * a₂ * b * c₂ - 4 * b₁ * b₃ * m,
         4 * a₃ * c₂ ^ 2 + 4 * b₃ * c₁ ^ 2 + 3 * c * m ^ 2 - 12 * a₃ * b₃ * c - 4 * c₁ * c₂ * m,
         12 * a * b₃ * m + 12 * a₃ ^ 2 * b + 4 * a₂ * b₁ * c₁ + 4 * a₂ ^ 2 * c₂ - 36 * a * b * c₁ -
           12 * a * b₁ * c₂ - 8 * a₂ * a₃ * b₃ - a₂ * m ^ 2,
         12 * a * c₂ * m + 12 * a₂ ^ 2 * c + 4 * a₃ * b₁ * c₁ + 4 * a₃ ^ 2 * b₃ - 36 * a * b₁ * c -
           12 * a * b₃ * c₁ - 8 * a₂ * a₃ * c₂ - a₃ * m ^ 2,
         12 * a * b₃ ^ 2 + 12 * a₃ * b * m + 4 * a₂ * b₁ * c₂ + 4 * b₁ ^ 2 * c₁ - 36 * a * b * c₂ -
           12 * a₂ * b * c₁ - 8 * a₃ * b₁ * b₃ - b₁ * m ^ 2,
         12 * b * c₁ * m + 12 * b₁ ^ 2 * c + 4 * a₂ * b₃ * c₂ + 4 * a₃ * b₃ ^ 2 - 36 * a₂ * b * c -
           12 * a₃ * b * c₂ - 8 * b₁ * b₃ * c₁ - b₃ * m ^ 2,
         12 * a * c₂ ^ 2 + 12 * a₂ * c * m + 4 * a₃ * b₃ * c₁ + 4 * b₁ * c₁ ^ 2 - 36 * a * b₃ * c -
           12 * a₃ * b₁ * c - 8 * a₂ * c₁ * c₂ - c₁ * m ^ 2,
         12 * b * c₁ ^ 2 + 12 * b₁ * c * m + 4 * a₂ * c₂ ^ 2 + 4 * a₃ * b₃ * c₂ - 36 * a₃ * b * c -
           12 * a₂ * b₃ * c - 8 * b₁ * c₁ * c₂ - c₂ * m ^ 2,
         12 * a * b₃ * c₂ + 12 * a₂ * b₁ * c + 12 * a₃ * b * c₁ + 4 * a₂ * c₂ * m +
           4 * a₃ * b₃ * m + 4 * b₁ * c₁ * m - 108 * a * b * c - 12 * a₂ * b₃ * c₁ -
           12 * a₃ * b₁ * c₂ - m ^ 3] :=
  coeffEquiv_hessian_eq U

/-- `H(U) = -½ det(∂²U)`: twice the Hessian is minus the determinant of the matrix of second partial
derivatives, over every commutative ring. -/
theorem two_mul_hessian (U : homogeneousSubmodule (Fin 3) R 3) :
    2 * (hessian U : MvPolynomial (Fin 3) R) =
      -(TauCeti.hessian pderiv (U : MvPolynomial (Fin 3) R)).det := by
  obtain ⟨v, rfl⟩ := (coeffEquiv R).symm.surjective U
  simp only [det_fin_three, hessian_apply, hessian, LinearEquiv.apply_symm_apply,
    coe_coeffEquiv_symm, hessianCoeff, pow_succ, pow_zero, one_mul, map_add, Derivation.leibniz,
    smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply, cons_val, map_sub, map_mul, map_ofNat]
  simp
  ring

/-- The Hessian commutes with base change along a ring homomorphism. -/
@[simp]
theorem hessian_mapHomogeneousSubmodule (φ : R →+* S) (U : homogeneousSubmodule (Fin 3) R 3) :
    hessian (mapHomogeneousSubmodule φ 3 U) = mapHomogeneousSubmodule φ 3 (hessian U) := by
  apply (coeffEquiv S).injective
  rw [coeffEquiv_hessian_eq, coeffEquiv_mapHomogeneousSubmodule, coeffEquiv_mapHomogeneousSubmodule,
    coeffEquiv_hessian_eq]
  ext i
  fin_cases i <;> simp [hessianCoeff, map_ofNat]

/-- The Hessian is homogeneous of degree three in the coefficients. -/
@[simp]
theorem hessian_smul (r : R) (U : homogeneousSubmodule (Fin 3) R 3) :
    hessian (r • U) = r ^ 3 • hessian U := by
  apply (coeffEquiv R).injective
  rw [coeffEquiv_hessian_eq, map_smul, map_smul, coeffEquiv_hessian_eq]
  ext i
  fin_cases i <;> simp [hessianCoeff] <;> ring

/-- The Hessian matrix of `U(Mx)` is `Mᵀ (∂²U)(Mx) M`. -/
private theorem hessian_linearSubst (M : Matrix (Fin 3) (Fin 3) R) (p : MvPolynomial (Fin 3) R) :
    TauCeti.hessian pderiv (linearSubst M p) =
      (M.map C)ᵀ * (TauCeti.hessian pderiv p).map (linearSubst M) * M.map C := by
  ext1 i j
  simp only [hessian_apply, pderiv_linearSubst, map_sum, pderiv_C_mul, Matrix.mul_apply,
    transpose_apply, map_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private theorem hessian_linearSubstRep_of_isDomain [IsDomain R] [CharZero R]
    (M : Matrix (Fin 3) (Fin 3) R) (U : homogeneousSubmodule (Fin 3) R 3) :
    hessian (linearSubstRep (Fin 3) R 3 (op M) U) =
      M.det ^ 2 • linearSubstRep (Fin 3) R 3 (op M) (hessian U) := by
  refine Subtype.ext (mul_left_cancel₀ (two_ne_zero (α := MvPolynomial (Fin 3) R)) ?_)
  have h := congrArg (linearSubst M) (two_mul_hessian U)
  rw [map_mul, map_ofNat, map_neg, AlgHom.map_det] at h
  have hdet : (M.map C).det = (C M.det : MvPolynomial (Fin 3) R) := (C.map_det M).symm
  rw [two_mul_hessian, coe_linearSubstRep_apply, unop_op, hessian_linearSubst, det_mul, det_mul,
    det_transpose, hdet, Submodule.coe_smul, coe_linearSubstRep_apply, unop_op, smul_eq_C_mul,
    mul_left_comm, h, map_pow, AlgHom.mapMatrix_apply]
  ring

/-- The Hessian of `U(Mx)` is `(det M)² H(U)(Mx)`, for every matrix `M`. -/
@[simp]
theorem hessian_linearSubstRep (M : Matrix (Fin 3) (Fin 3) R)
    (U : homogeneousSubmodule (Fin 3) R 3) :
    hessian (linearSubstRep (Fin 3) R 3 (op M) U) =
      M.det ^ 2 • linearSubstRep (Fin 3) R 3 (op M) (hessian U) := by
  obtain ⟨A, _, _, _, φ, M₀, U₀, -, hdet, rfl, hT⟩ := exists_mapHomogeneousSubmodule_eq M U
  have h := congrArg (mapHomogeneousSubmodule φ 3) (hessian_linearSubstRep_of_isDomain M₀ U₀)
  rwa [← hessian_mapHomogeneousSubmodule, hT, map_smulₛₗ, hT, map_pow, hdet,
    ← hessian_mapHomogeneousSubmodule] at h

/-- **The Hessian is a covariant of weight two**: `H(g • U) = (det g)² g • H(U)`. -/
@[simp]
theorem hessian_rep (g : Rˣ × GL (Fin 3) R) (U : homogeneousSubmodule (Fin 3) R 3) :
    hessian (rep R g U) = (det R g : R) ^ 2 • rep R g (hessian U) := by
  rw [rep_eq_smul_linearSubstRep, hessian_smul, hessian_linearSubstRep,
    rep_eq_smul_linearSubstRep, smul_smul, smul_smul]
  congr 1
  simp
  ring

/-! ### The Hesse pencil -/

/-- The coefficient of `x³` is the value at `(1, 0, 0)`. -/
private theorem coeffEquiv_linearSubstRep_zero (M : Matrix (Fin 3) (Fin 3) R)
    (U : homogeneousSubmodule (Fin 3) R 3) :
    coeffEquiv R (linearSubstRep (Fin 3) R 3 (op M) U) 0 =
      eval (fun i ↦ M i 0) (U : MvPolynomial (Fin 3) R) := by
  have h (V : homogeneousSubmodule (Fin 3) R 3) :
      coeffEquiv R V 0 = eval ![1, 0, 0] (V : MvPolynomial (Fin 3) R) := by
    obtain ⟨v, rfl⟩ := (coeffEquiv R).symm.surjective V
    simp [coe_coeffEquiv_symm]
  rw [h, coe_linearSubstRep_apply, unop_op, eval_linearSubst]
  congr 2
  ext i
  simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- A cubic over an infinite domain vanishes if the coefficient of `x³` vanishes after every
substitution with nonzero determinant. -/
private theorem eq_zero_of_coeffEquiv_linearSubstRep_zero [IsDomain R] [Infinite R]
    {W : homogeneousSubmodule (Fin 3) R 3}
    (h : ∀ M : Matrix (Fin 3) (Fin 3) R, M.det ≠ 0 →
      coeffEquiv R (linearSubstRep (Fin 3) R 3 (op M) W) 0 = 0) : W = 0 := by
  have hW : X 0 * (W : MvPolynomial (Fin 3) R) = 0 := MvPolynomial.funext fun p ↦ by
    rw [map_mul, eval_X, map_zero]
    by_cases hp : p 0 = 0
    · rw [hp, zero_mul]
    · have := h !![p 0, 0, 0; p 1, 1, 0; p 2, 0, 1] (by simpa [det_fin_three] using hp)
      rw [coeffEquiv_linearSubstRep_zero] at this
      convert mul_zero _ using 2
      rw [← this]
      congr 2
      ext i
      fin_cases i <;> rfl
  exact Subtype.ext ((mul_eq_zero.mp hW).resolve_left (X_ne_zero 0))

/-- The coefficient of `x³` in the part of `H(rv + sw)` of degree two in `r`. -/
private def polarCoeff (v w : Fin 10 → R) : R :=
  4 * (2 * v 3 * w 3 * v 7 + v 3 ^ 2 * w 7) + 4 * (2 * v 4 * w 4 * v 5 + v 4 ^ 2 * w 5) +
    3 * (w 0 * v 9 ^ 2 + 2 * v 0 * v 9 * w 9) -
    12 * (w 0 * v 5 * v 7 + v 0 * w 5 * v 7 + v 0 * v 5 * w 7) -
    4 * (w 3 * v 4 * v 9 + v 3 * w 4 * v 9 + v 3 * v 4 * w 9)

private theorem hessianCoeff_smul_add_smul (r s : R) (v w : Fin 10 → R) :
    hessianCoeff (r • v + s • w) 0 = r ^ 3 * hessianCoeff v 0 + r ^ 2 * s * polarCoeff v w +
      r * s ^ 2 * polarCoeff w v + s ^ 3 * hessianCoeff w 0 := by
  simp only [hessianCoeff, polarCoeff, cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem polarCoeff_hessianCoeff (U : homogeneousSubmodule (Fin 3) R 3) :
    polarCoeff (coeffEquiv R U) (hessianCoeff (coeffEquiv R U)) =
      3 * c₄ U * coeffEquiv R U 0 := by
  simp only [c₄_def, aCurve_def, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    polarCoeff, hessianCoeff, cons_val]
  ring

private theorem polarCoeff_hessianCoeff_left (U : homogeneousSubmodule (Fin 3) R 3) :
    polarCoeff (hessianCoeff (coeffEquiv R U)) (coeffEquiv R U) =
      6 * c₆ U * coeffEquiv R U 0 - 3 * c₄ U * hessianCoeff (coeffEquiv R U) 0 := by
  simp only [c₄_def, c₆_def, aCurve_def, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, polarCoeff, hessianCoeff,
    cons_val]
  ring

private theorem hessianCoeff_hessianCoeff_zero (U : homogeneousSubmodule (Fin 3) R 3) :
    hessianCoeff (hessianCoeff (coeffEquiv R U)) 0 =
      3 * c₄ U ^ 2 * coeffEquiv R U 0 - 2 * c₆ U * hessianCoeff (coeffEquiv R U) 0 := by
  simp only [c₄_def, c₆_def, aCurve_def, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, hessianCoeff, cons_val]
  ring

/-- The coefficient of `x³` in the Hesse pencil identity. -/
private theorem coeffEquiv_hessian_pencil_zero (r s : R) (U : homogeneousSubmodule (Fin 3) R 3) :
    coeffEquiv R (hessian (r • U + s • hessian U)) 0 =
      3 * (c₄ U * r ^ 2 * s + 2 * c₆ U * r * s ^ 2 + c₄ U ^ 2 * s ^ 3) * coeffEquiv R U 0 +
        (r ^ 3 - 3 * c₄ U * r * s ^ 2 - 2 * c₆ U * s ^ 3) * coeffEquiv R (hessian U) 0 := by
  rw [coeffEquiv_hessian_eq, map_add, map_smul, map_smul, coeffEquiv_hessian_eq,
    hessianCoeff_smul_add_smul, polarCoeff_hessianCoeff, polarCoeff_hessianCoeff_left,
    hessianCoeff_hessianCoeff_zero]
  ring

private theorem hessian_pencil_of_isDomain [IsDomain R] [CharZero R] (r s : R)
    (U : homogeneousSubmodule (Fin 3) R 3) :
    hessian (r • U + s • hessian U) =
      (3 * (c₄ U * r ^ 2 * s + 2 * c₆ U * r * s ^ 2 + c₄ U ^ 2 * s ^ 3)) • U +
        (r ^ 3 - 3 * c₄ U * r * s ^ 2 - 2 * c₆ U * s ^ 3) • hessian U := by
  have := Infinite.of_injective ((↑) : ℕ → R) Nat.cast_injective
  rw [← sub_eq_zero]
  refine eq_zero_of_coeffEquiv_linearSubstRep_zero fun M hM ↦ ?_
  refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 8 hM)
  -- Both sides of the identity for `U(Mx)` at `((det M)² r, s)` are `(det M)⁸` times the
  -- corresponding side for `U` at `(r, s)`, composed with `M`.
  have h := coeffEquiv_hessian_pencil_zero (M.det ^ 2 * r) s (linearSubstRep (Fin 3) R 3 (op M) U)
  have hU : (M.det ^ 2 * r) • linearSubstRep (Fin 3) R 3 (op M) U +
      s • hessian (linearSubstRep (Fin 3) R 3 (op M) U) =
        M.det ^ 2 • linearSubstRep (Fin 3) R 3 (op M) (r • U + s • hessian U) := by
    simp only [hessian_linearSubstRep, map_add, map_smul, smul_add, smul_smul]
    rw [mul_comm s]
  rw [hU, hessian_smul] at h
  simp only [hessian_linearSubstRep, c₄_linearSubstRep, c₆_linearSubstRep, map_smul,
    Pi.smul_apply, smul_eq_mul] at h
  simp only [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    at h ⊢
  linear_combination h

/-- **The Hesse pencil identity**: on the pencil spanned by a ternary cubic `U` and its Hessian `H`,
`H(rU + sH) = 3(c₄r²s + 2c₆rs² + c₄²s³) U + (r³ - 3c₄rs² - 2c₆s³) H`, over every commutative
ring. -/
theorem hessian_smul_add_smul_hessian (r s : R) (U : homogeneousSubmodule (Fin 3) R 3) :
    hessian (r • U + s • hessian U) =
      (3 * (c₄ U * r ^ 2 * s + 2 * c₆ U * r * s ^ 2 + c₄ U ^ 2 * s ^ 3)) • U +
        (r ^ 3 - 3 * c₄ U * r * s ^ 2 - 2 * c₆ U * s ^ 3) • hessian U := by
  let φ : MvPolynomial (Fin 10 ⊕ Fin 2) ℤ →+* R :=
    (aeval (Sum.elim (coeffEquiv R U) ![r, s]) : _ →ₐ[ℤ] R).toRingHom
  have hφ (i : Fin 10 ⊕ Fin 2) : φ (X i) = Sum.elim (coeffEquiv R U) ![r, s] i := aeval_X _ i
  let U₀ := (coeffEquiv (MvPolynomial (Fin 10 ⊕ Fin 2) ℤ)).symm fun i ↦ X (Sum.inl i)
  have hU : mapHomogeneousSubmodule φ 3 U₀ = U := (coeffEquiv R).injective <| funext fun i ↦ by
    simp [U₀, hφ]
  have h := congrArg (mapHomogeneousSubmodule φ 3)
    (hessian_pencil_of_isDomain (X (Sum.inr 0)) (X (Sum.inr 1)) U₀)
  simpa only [← hessian_mapHomogeneousSubmodule, map_add, map_smulₛₗ, map_sub, map_mul, map_pow,
    map_ofNat, ← c₄_mapHomogeneousSubmodule, ← c₆_mapHomogeneousSubmodule, hU, hφ, Sum.elim_inr,
    cons_val_zero, cons_val_one] using h

/-- The Hessian of the Hessian: `H(H(U)) = 3c₄² U - 2c₆ H(U)`. -/
theorem hessian_hessian (U : homogeneousSubmodule (Fin 3) R 3) :
    hessian (hessian U) = (3 * c₄ U ^ 2) • U - (2 * c₆ U) • hessian U := by
  have h : hessian (hessian U) = (3 * c₄ U ^ 2) • U + -(2 * c₆ U) • hessian U := by
    simpa using hessian_smul_add_smul_hessian 0 1 U
  rw [h]
  module

end TauCeti.GenusOneModel.TernaryCubic
