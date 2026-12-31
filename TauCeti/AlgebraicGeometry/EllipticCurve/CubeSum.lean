/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic

/-!
# A short Weierstrass model for sums of two cubes

For the family in Burungale and Tian, *A rank zero p-converse to a theorem of
Gross–Zagier, Kolyvagin and Rubin*, Remark 3.6(i), the right hand side is **twice**
the parameter. We use the model of invariant zero with constant coefficient
`-27 n²`. The construction of `Int.cubeSumModel` follows the pattern of
`Int.congruentTwist` in `TauCeti.AlgebraicGeometry.EllipticCurve.CongruentNumber.Model`
(revision addc90d241877d5c6b91cbe09b4d502bc85bd91c), adapting its short-form
invariant proofs.

The two homogeneous substitutions below identify the equations even at infinity
when `18 n` is regular.
When `18 n` is a unit they induce inverse maps on projective coordinate classes,
taking the marked flex to the Weierstrass origin. The ambient quotient includes
the zero triple, which is fixed. These are coordinate identities, with no choice
of affine chart or function field.
-/

public section

open WeierstrassCurve

namespace Int

/-- The rational model `Y² = X³ - 27n²` of `x³ + y³ = 2n`, singular at zero. -/
def cubeSumModel (n : ℤ) : WeierstrassCurve ℚ :=
  shortCurve 0 (-27 * (n : ℚ) ^ 2)

variable (n : ℤ)

theorem cubeSumModel_def : n.cubeSumModel = shortCurve 0 (-27 * (n : ℚ) ^ 2) := (rfl)

/-- Extending scalars gives the short model with the parameter cast into the new ring. -/
@[simp] theorem baseChange_cubeSumModel {R : Type*} [CommRing R] [Algebra ℚ R] :
    n.cubeSumModel.baseChange R = shortCurve 0 (-27 * (n : R) ^ 2) := by
  rw [Int.cubeSumModel_def, baseChange_shortCurve]
  simp only [map_zero, map_mul, map_neg, map_ofNat, map_pow, map_intCast]

instance : n.cubeSumModel.IsShortNF := by
  rw [cubeSumModel_def]
  infer_instance

@[simp] theorem cubeSumModel_a₄ : n.cubeSumModel.a₄ = 0 := by
  simp [cubeSumModel_def]

@[simp] theorem cubeSumModel_a₆ : n.cubeSumModel.a₆ = -27 * (n : ℚ) ^ 2 := by
  simp [cubeSumModel_def]

@[simp] theorem cubeSumModel_neg : (-n).cubeSumModel = n.cubeSumModel := by
  simp [cubeSumModel_def]

/-- Discriminant of the displayed equation before minimalization. -/
@[simp↓] theorem cubeSumModel_Δ :
    n.cubeSumModel.Δ = -(2 ^ 4 * 3 ^ 9 * (n : ℚ) ^ 4) := by
  rw [Δ_of_isShortNF, cubeSumModel_a₄, cubeSumModel_a₆]
  ring

/-- The parameter zero is the only singular member. -/
@[simp] theorem isElliptic_cubeSumModel_iff : n.cubeSumModel.IsElliptic ↔ n ≠ 0 := by
  simp [isElliptic_iff, isUnit_iff_ne_zero]

instance [NeZero n] : n.cubeSumModel.IsElliptic :=
  (isElliptic_cubeSumModel_iff n).mpr (NeZero.ne n)

/-- The elliptic members all have the exceptional invariant zero. -/
@[simp] theorem cubeSumModel_j [n.cubeSumModel.IsElliptic] : n.cubeSumModel.j = 0 := by
  rw [j_eq_zero_iff, c₄_of_isShortNF, cubeSumModel_a₄, mul_zero]

/-- The conventional model with coefficient `-1728n²` scales down by a factor
of four on the abscissa and eight on the ordinate. -/
theorem smul_shortCurve_eq_cubeSumModel :
    (⟨Units.mk0 2 (by norm_num), 0, 0, 0⟩ : VariableChange ℚ) • shortCurve 0 (-1728 * (n : ℚ) ^ 2) =
      n.cubeSumModel := by
  rw [smul_shortCurve, cubeSumModel_def]
  norm_num [Units.val_inv_eq_inv_val]
  ring_nf

end Int

namespace TauCeti.CubeSum

open WeierstrassCurve.Projective

variable {R S : Type*} [CommRing R] [CommRing S] (n : R)

/-- Homogeneous substitution from the diagonal cubic to the short model. -/
def forward : (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun P := ![6 * n * P 2, 9 * n * (P 0 - P 1), P 0 + P 1]
  map_add' P Q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a P := by ext i; fin_cases i <;> simp <;> ring

/-- Reverse substitution, before division by the common projective scalar. -/
def backward : (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun P := ![9 * n * P 2 + P 1, 9 * n * P 2 - P 1, 3 * P 0]
  map_add' P Q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a P := by ext i; fin_cases i <;> simp <;> ring

variable (P : Fin 3 → R)

theorem forward_apply :
    forward n P = ![6 * n * P 2, 9 * n * (P 0 - P 1), P 0 + P 1] := (rfl)

theorem backward_apply :
    backward n P = ![9 * n * P 2 + P 1, 9 * n * P 2 - P 1, 3 * P 0] := (rfl)

@[simp] theorem comp_forward (f : R →+* S) :
    f ∘ forward n P = forward (f n) (f ∘ P) := by
  simp [forward_apply, comp_fin3, map_ofNat]

@[simp] theorem comp_backward (f : R →+* S) :
    f ∘ backward n P = backward (f n) (f ∘ P) := by
  simp [backward_apply, comp_fin3, map_ofNat]

@[simp] theorem backward_forward : backward n (forward n P) = (18 * n) • P := by
  ext i
  fin_cases i <;> simp [backward_apply, forward_apply] <;> ring

@[simp] theorem forward_backward : forward n (backward n P) = (18 * n) • P := by
  ext i
  fin_cases i <;> simp [backward_apply, forward_apply] <;> ring

/-- Pullback of the homogeneous Weierstrass equation, including its scalar factor. -/
theorem forward_cubic :
    (forward n P 1) ^ 2 * forward n P 2 - (forward n P 0) ^ 3 +
      27 * n ^ 2 * (forward n P 2) ^ 3 =
    108 * n ^ 2 * (P 0 ^ 3 + P 1 ^ 3 - 2 * n * P 2 ^ 3) := by
  simp [forward_apply]
  ring

/-- Pullback of the diagonal cubic in the reverse direction. -/
theorem backward_cubic :
    (backward n P 0) ^ 3 + (backward n P 1) ^ 3 - 2 * n * (backward n P 2) ^ 3 =
    54 * n * (P 1 ^ 2 * P 2 - P 0 ^ 3 + 27 * n ^ 2 * P 2 ^ 3) := by
  simp [backward_apply]
  ring

/-- The projective change of coordinates as an invertible linear map. Its inverse
uses the reciprocal of the common scalar in the two composites. -/
noncomputable def linearEquiv (h : IsUnit (18 * n)) : (Fin 3 → R) ≃ₗ[R] (Fin 3 → R) where
  __ := forward n
  toFun := forward n
  invFun Q := h.unit⁻¹ • backward n Q
  left_inv Q := by
    simp only [backward_forward]
    exact inv_smul_smul h.unit Q
  right_inv Q := by
    simp only [Units.smul_def, map_smul, forward_backward]
    exact inv_smul_smul h.unit Q

-- Keep both application equations out of simp so that generic inverse laws fire first.
theorem linearEquiv_apply (h : IsUnit (18 * n)) :
    linearEquiv n h P = forward n P := (rfl)

theorem linearEquiv_symm_apply (h : IsUnit (18 * n)) :
    (linearEquiv n h).symm P = h.unit⁻¹ • backward n P := (rfl)

/-- The induced permutation of ambient coordinate classes modulo unit scaling. -/
noncomputable def pointClassEquiv (h : IsUnit (18 * n)) : PointClass R ≃ PointClass R :=
  MulAction.orbitRelQuotientCongr (MulEquiv.refl Rˣ) (linearEquiv n h).toEquiv
    (by intro u Q; simp [Units.smul_def])

variable (h : IsUnit (18 * n))

-- Expanding a representative inside a composite would hide the inverse law.
theorem pointClassEquiv_mk : pointClassEquiv n h ⟦P⟧ = ⟦forward n P⟧ := by
  exact MulAction.orbitRelQuotientCongr_mk _ _ _ P

theorem pointClassEquiv_symm_mk :
    (pointClassEquiv n h).symm ⟦P⟧ = ⟦backward n P⟧ := by
  refine (MulAction.orbitRelQuotientCongr_symm_mk _ _ _ P).trans ?_
  rw [← LinearEquiv.toEquiv_symm, LinearEquiv.coe_toEquiv]
  rw [linearEquiv_symm_apply, Units.smul_def, Quotient.mk''_eq_mk, smul_eq _ h.unit⁻¹.isUnit]

/-- The marked flex maps to the origin at infinity. -/
@[simp] theorem pointClassEquiv_origin :
    pointClassEquiv n h ⟦![1, -1, 0]⟧ = ⟦![0, 1, 0]⟧ := by
  rw [pointClassEquiv_mk]
  have ho : forward n ![1, -1, 0] = (18 * n) • ![0, 1, 0] := by
    ext i
    fin_cases i <;> simp [forward_apply]
    ring
  rw [ho, smul_eq _ h]

/-- The inverse projective substitution recovers the marked flex. -/
@[simp] theorem pointClassEquiv_symm_origin :
    (pointClassEquiv n h).symm ⟦![0, 1, 0]⟧ = ⟦![1, -1, 0]⟧ :=
  (Equiv.symm_apply_eq _).2 (pointClassEquiv_origin n h).symm

private theorem equation_short_iff :
    (shortCurve 0 (-27 * n ^ 2)).toProjective.Equation P ↔
      P 1 ^ 2 * P 2 - P 0 ^ 3 + 27 * n ^ 2 * P 2 ^ 3 = 0 := by
  rw [Projective.equation_iff]
  simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
    zero_mul, add_zero]
  ring_nf

/-- The forward substitution identifies the two equations when `18 n` is regular. -/
theorem equation_forward_iff (hn : IsRegular (18 * n)) :
    (shortCurve 0 (-27 * n ^ 2)).toProjective.Equation (forward n P) ↔
      P 0 ^ 3 + P 1 ^ 3 = 2 * n * P 2 ^ 3 := by
  have e : (18 * n) ^ 2 = 108 * n ^ 2 * 3 := by ring
  have hr : IsRegular (108 * n ^ 2) := IsRegular.of_mul_left (e ▸ hn.pow 2 :
    IsRegular (108 * n ^ 2 * 3))
  rw [equation_short_iff, forward_cubic, hr.left.mul_left_eq_zero_iff, sub_eq_zero]

/-- The reverse substitution identifies the two equations when `18 n` is regular. -/
theorem equation_backward_iff (hn : IsRegular (18 * n)) :
    (backward n P 0) ^ 3 + (backward n P 1) ^ 3 = 2 * n * (backward n P 2) ^ 3 ↔
      (shortCurve 0 (-27 * n ^ 2)).toProjective.Equation P := by
  have e : (18 * n) ^ 2 = 54 * n * (6 * n) := by ring
  have hr : IsRegular (54 * n) := IsRegular.of_mul_left (e ▸ hn.pow 2 :
    IsRegular (54 * n * (6 * n)))
  rw [← sub_eq_zero, backward_cubic, equation_short_iff]
  exact hr.left.mul_left_eq_zero_iff

variable [Algebra ℚ R] (m : ℤ)

private theorem regular_scalar (hm : m ≠ 0) : IsRegular (18 * (m : R)) := by
  have hu : IsUnit (18 * (m : ℚ)) := isUnit_iff_ne_zero.mpr (by simp [hm])
  simpa only [map_mul, map_ofNat, map_intCast] using (hu.map (algebraMap ℚ R)).isRegular

/-- The forward comparison after extension of scalars from the rational model. -/
theorem equation_baseChange_forward_iff (hm : m ≠ 0) :
    (m.cubeSumModel.baseChange R).toProjective.Equation (forward (m : R) P) ↔
      P 0 ^ 3 + P 1 ^ 3 = 2 * (m : R) * P 2 ^ 3 := by
  rw [Int.baseChange_cubeSumModel, equation_forward_iff _ _ (regular_scalar m hm)]

/-- The reverse comparison after extension of scalars from the rational model. -/
theorem equation_baseChange_backward_iff (hm : m ≠ 0) :
    (backward (m : R) P 0) ^ 3 + (backward (m : R) P 1) ^ 3 =
      2 * (m : R) * (backward (m : R) P 2) ^ 3 ↔
      (m.cubeSumModel.baseChange R).toProjective.Equation P := by
  rw [Int.baseChange_cubeSumModel, equation_backward_iff _ _ (regular_scalar m hm)]

end TauCeti.CubeSum
