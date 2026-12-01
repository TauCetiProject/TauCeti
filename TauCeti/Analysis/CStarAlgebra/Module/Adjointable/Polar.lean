/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Order
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary

/-!
# Polar decomposition of bounded-below and invertible adjointable maps

Over a (possibly non-unital) C⋆-algebra `A`, any adjointable operator `T : AdjointableMap A E F`
on a complete Hilbert C⋆-module `E` that is bounded below (`∀ z, ‖z‖ ≤ C * ‖T z‖`) has a strictly
positive square `T* ∘ T` (`TauCeti.AdjointableMap.isStrictlyPositive_adjoint_comp_self_of_norm_le`)
and an invertible modulus `|T|` (`TauCeti.AdjointableMap.isUnit_abs_of_norm_le`). In particular,
this holds when `T` admits a bounded complex-linear left inverse `T_inv : F →L[ℂ] E`
(`TauCeti.AdjointableMap.isStrictlyPositive_adjoint_comp_self_of_leftInverse`,
`TauCeti.AdjointableMap.isUnit_abs_of_leftInverse`). When `T` also has a right inverse `T_inv`, it
admits a unitary polar factor `U = T ∘ |T|⁻¹ : CStarModuleUnitary A E F`
(`TauCeti.AdjointableMap.polarUnitary`) satisfying `U (|T| x) = T x`
(`TauCeti.AdjointableMap.polarUnitary_apply_abs`). This file also establishes uniqueness of the
positive self-adjoint modulus `|T|` (`TauCeti.AdjointableMap.eq_abs_of_inner_eq`).

## Main declarations

* `TauCeti.AdjointableMap.isStrictlyPositive_adjoint_comp_self_of_norm_le`,
  `TauCeti.AdjointableMap.isUnit_abs_of_norm_le`: strict positivity of `T* ∘ T` and invertibility
  of `T.abs` for bounded-below `T`.
* `TauCeti.AdjointableMap.isStrictlyPositive_adjoint_comp_self_of_leftInverse`,
  `TauCeti.AdjointableMap.isUnit_abs_of_leftInverse`: specializations when `T` has a bounded
  complex-linear left inverse.
* `TauCeti.AdjointableMap.polarUnitary`, `TauCeti.AdjointableMap.polarUnitary_apply_abs`,
  `TauCeti.AdjointableMap.polarUnitary_symm_map`, `TauCeti.AdjointableMap.polarUnitary_symm_apply`:
  unitary polar factor `U = T ∘ |T|⁻¹` and its characteristic evaluation identities.
* `TauCeti.AdjointableMap.eq_abs_of_inner_eq`: uniqueness of the positive self-adjoint modulus
  `T.abs`.

## References

* E. C. Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapters 3 and 4.
-/

public section

open CStarModule TauCeti

namespace TauCeti.AdjointableMap

section Polar

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- Over any (possibly non-unital) C⋆-algebra `A`, if `T : AdjointableMap A E F` is bounded below
(`∀ z, ‖z‖ ≤ C * ‖T z‖`), then `T* ∘ T` is strictly positive in `AdjointableMap A E E`. -/
theorem isStrictlyPositive_adjoint_comp_self_of_norm_le (T : AdjointableMap A E F) {C : ℝ}
    (hC : ∀ z : E, ‖z‖ ≤ C * ‖T z‖) :
    IsStrictlyPositive (T.adjoint.comp T) := by
  have hpos : (0 : ℝ) < 1 + C ^ 2 := by positivity
  refine (isStrictlyPositive_algebraMap (inv_pos.mpr hpos)).of_le ?_
  rw [AdjointableMap.le_iff_forall_inner_le]
  intro z
  rw [AdjointableMap.algebraMap_apply, AdjointableMap.comp_apply, T.adjoint_inner_right]
  have hpas : inner A z z ≤ C ^ 2 • inner A (T z) (T z) :=
    TauCeti.CStarModule.inner_self_le_of_norm_smul_le (T z) z fun a ↦ by
      simpa only [T.map_smul_coeff] using hC (a • z)
  rw [← Complex.coe_smul, inner_smul_right_complex, Complex.coe_smul]
  calc (1 + C ^ 2)⁻¹ • inner A z z
      ≤ (1 + C ^ 2)⁻¹ • ((1 + C ^ 2) • inner A (T z) (T z)) := by
        refine smul_le_smul_of_nonneg_left (hpas.trans ?_) (by positivity)
        exact smul_le_smul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) inner_self_nonneg
    _ = inner A (T z) (T z) := by rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- If `T : AdjointableMap A E F` is bounded below (`∀ z, ‖z‖ ≤ C * ‖T z‖`), then its modulus
`T.abs = √(T* ∘ T)` is a unit in `AdjointableMap A E E`. -/
theorem isUnit_abs_of_norm_le (T : AdjointableMap A E F) {C : ℝ}
    (hC : ∀ z : E, ‖z‖ ≤ C * ‖T z‖) :
    IsUnit T.abs := by
  have hu_sq : IsUnit (T.abs * T.abs) := by
    rw [AdjointableMap.abs_mul_abs]
    exact (IsStrictlyPositive.iff_of_unital.mp
      (isStrictlyPositive_adjoint_comp_self_of_norm_le T hC)).2
  exact ((Commute.refl _).isUnit_mul_iff.mp hu_sq).1

/-- Over any (possibly non-unital) C⋆-algebra `A`, if `T : AdjointableMap A E F` has a bounded
complex-linear left inverse `T_inv : F →L[ℂ] E`, then `T* ∘ T` is strictly positive in
`AdjointableMap A E E`. -/
theorem isStrictlyPositive_adjoint_comp_self_of_leftInverse (T : AdjointableMap A E F)
    {T_inv : F →L[ℂ] E} (hleft : Function.LeftInverse T_inv T) :
    IsStrictlyPositive (T.adjoint.comp T) :=
  T.isStrictlyPositive_adjoint_comp_self_of_norm_le fun z ↦ by
    simpa [hleft z] using T_inv.le_opNorm (T z)

/-- If `T : AdjointableMap A E F` has a bounded complex-linear left inverse `T_inv`, then its
modulus `T.abs = √(T* ∘ T)` is a unit in `AdjointableMap A E E`. -/
theorem isUnit_abs_of_leftInverse (T : AdjointableMap A E F) {T_inv : F →L[ℂ] E}
    (hleft : Function.LeftInverse T_inv T) :
    IsUnit T.abs :=
  T.isUnit_abs_of_norm_le fun z ↦ by simpa [hleft z] using T_inv.le_opNorm (T z)

private noncomputable def invAbs (T : AdjointableMap A E F) {T_inv : F →L[ℂ] E}
    (hleft : Function.LeftInverse T_inv T) :
    AdjointableMap A E E :=
  ((T.isUnit_abs_of_leftInverse hleft).unit⁻¹ : (AdjointableMap A E E)ˣ)

/-- Unitary polar factor `U = T ∘ |T|⁻¹ : CStarModuleUnitary A E F` of an adjointable operator
`T : AdjointableMap A E F` with a bounded complex-linear two-sided inverse `T_inv`. -/
noncomputable def polarUnitary (T : AdjointableMap A E F) {T_inv : F →L[ℂ] E}
    (hleft : Function.LeftInverse T_inv T) (hright : Function.RightInverse T_inv T) :
    CStarModuleUnitary A E F :=
  CStarModuleUnitary.ofSurjective (fun x ↦ T (T.invAbs hleft x))
    (fun y ↦ ⟨T.abs (T_inv y), by
      have hinv_mul : T.invAbs hleft * T.abs = 1 :=
        (T.isUnit_abs_of_leftInverse hleft).val_inv_mul
      dsimp only
      rw [← AdjointableMap.comp_apply (T.invAbs hleft) T.abs,
        ← AdjointableMap.mul_def, hinv_mul, AdjointableMap.one_def, AdjointableMap.id_apply,
        hright y]⟩)
    (fun x y ↦ by
      have hmul : T.abs * T.invAbs hleft = 1 :=
        (T.isUnit_abs_of_leftInverse hleft).mul_val_inv
      rw [← T.inner_abs_abs, ← AdjointableMap.comp_apply T.abs (T.invAbs hleft),
        ← AdjointableMap.comp_apply T.abs (T.invAbs hleft), ← AdjointableMap.mul_def, hmul,
        AdjointableMap.one_def]
      simp_rw [AdjointableMap.id_apply])

/-- The polar factorization `U (|T| x) = T x` for `polarUnitary`. -/
@[simp]
theorem polarUnitary_apply_abs (T : AdjointableMap A E F) {T_inv : F →L[ℂ] E}
    (hleft : Function.LeftInverse T_inv T) (hright : Function.RightInverse T_inv T) (x : E) :
    T.polarUnitary hleft hright (T.abs x) = T x := by
  have hinv_mul : T.invAbs hleft * T.abs = 1 :=
    (T.isUnit_abs_of_leftInverse hleft).val_inv_mul
  calc T.polarUnitary hleft hright (T.abs x)
      = T (T.invAbs hleft (T.abs x)) := by
          rw [polarUnitary]
          exact CStarModuleUnitary.ofSurjective_apply _ _ _ (T.abs x)
    _ = T x := by
          rw [← AdjointableMap.comp_apply (T.invAbs hleft) T.abs,
            ← AdjointableMap.mul_def, hinv_mul, AdjointableMap.one_def, AdjointableMap.id_apply]

/-- Applying the inverse polar unitary to `T x` recovers `|T| x`. -/
@[simp]
theorem polarUnitary_symm_map (T : AdjointableMap A E F) {T_inv : F →L[ℂ] E}
    (hleft : Function.LeftInverse T_inv T) (hright : Function.RightInverse T_inv T) (x : E) :
    (T.polarUnitary hleft hright).symm (T x) = T.abs x :=
  (T.polarUnitary hleft hright).symm_apply_eq.mpr (T.polarUnitary_apply_abs hleft hright x).symm

/-- Applying the inverse polar unitary to `y : F` gives `|T| (T_inv y)`. -/
theorem polarUnitary_symm_apply (T : AdjointableMap A E F) {T_inv : F →L[ℂ] E}
    (hleft : Function.LeftInverse T_inv T) (hright : Function.RightInverse T_inv T) (y : F) :
    (T.polarUnitary hleft hright).symm y = T.abs (T_inv y) := by
  conv_lhs => rw [← hright y]
  exact T.polarUnitary_symm_map hleft hright (T_inv y)

/-- Uniqueness of the positive self-adjoint modulus `T.abs`: any map `P : E → E` that is
symmetric for `⟪·, ·⟫_A`, positive (`0 ≤ ⟪z, P z⟫_A`), and satisfies `⟪P y, P z⟫_A = ⟪T y, T z⟫_A`
agrees pointwise with `T.abs`. -/
theorem eq_abs_of_inner_eq (T : AdjointableMap A E F) (P : E → E)
    (hP_sa : ∀ y z : E, inner A (P y) z = inner A y (P z))
    (hP_nonneg : ∀ z : E, 0 ≤ inner A z (P z))
    (hP_inner : ∀ y z : E, inner A (P y) (P z) = inner A (T y) (T z)) (z : E) :
    P z = T.abs z := by
  let P_op : AdjointableMap A E E := AdjointableMap.ofAdjointPair P P hP_sa
  have hP_pos : 0 ≤ P_op := AdjointableMap.nonneg_iff_forall_inner_nonneg.mpr fun w ↦ by
    simpa [P_op] using hP_nonneg w
  have hP_sq : P_op.adjoint.comp P_op = T.adjoint.comp T := by
    refine AdjointableMap.ext fun v ↦ CStarModule.ext_inner_left (A := A) fun u ↦ ?_
    have h1 : inner A (P_op u) (P_op v) = inner A (T u) (T v) := by
      simpa [P_op] using hP_inner u v
    rw [AdjointableMap.comp_apply, P_op.adjoint_inner_right, h1, ← T.adjoint_inner_right,
      ← AdjointableMap.comp_apply]
  have hPM : P_op = T.abs := calc
    P_op = P_op.abs := (AdjointableMap.abs_of_nonneg hP_pos).symm
    _ = CFC.sqrt (P_op.abs * P_op.abs) := (CFC.sqrt_mul_self _ (AdjointableMap.abs_nonneg _)).symm
    _ = CFC.sqrt (T.abs * T.abs) := by
        rw [AdjointableMap.abs_mul_abs, hP_sq, ← AdjointableMap.abs_mul_abs]
    _ = T.abs := CFC.sqrt_mul_self _ (AdjointableMap.abs_nonneg _)
  simpa [P_op] using congrArg (fun (f : AdjointableMap A E E) ↦ f z) hPM

end Polar

end TauCeti.AdjointableMap
