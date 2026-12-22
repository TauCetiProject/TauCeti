/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic

/-!
# Nonreal shifts of a closed Hermitian form

Let `j : V →L[𝕜] H` be a continuous linear map from a complete inner-product space `V` (the form
domain, for instance `H¹`) into an inner-product space `H` (for instance `L²`), and let
`q : V →L⋆[𝕜] V →L[𝕜] 𝕜` be a bounded sesquilinear form. For a scalar `z : 𝕜` the shifted form

`q_z(u, v) = q u v + ⟪z • j u, j v⟫_𝕜` (`ContinuousLinearMap.scalarShiftedForm`)

is, when `H` is normed and `j` is injective with dense range, the form of `A + z`, where `A` is
the operator represented by `q` (`ContinuousLinearMap.closedFormOperator`): `x = j u` lies in the
domain of `A` with `(A + z) x = h` exactly when `q_z(u, v) = ⟪h, j v⟫_𝕜` for every `v`
(`ContinuousLinearMap.closedFormDomain_scalarShiftedForm`,
`ContinuousLinearMap.closedFormOperator_scalarShiftedForm`). The weak-solvability results below
need neither injectivity nor dense range of `j`. At real `z = α`, `q_z` is the real shift
`ContinuousLinearMap.shiftedForm j q α` (`ContinuousLinearMap.scalarShiftedForm_ofReal`).

Suppose that `q` has real diagonal, `im (q u u) = 0` (for instance, `q` Hermitian), and satisfies
**Gårding's inequality** `c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` with `0 < c`. The real shifts
`q_α` with `α ≥ ω` are coercive (`ContinuousLinearMap.mul_norm_sq_le_re_shiftedForm_self`), and
**every nonreal shift is coercive after a rotation**: for `im z ≠ 0` and `t = (re z - ω) / im z`,

`re ((1 - t i) q_z(u, u)) = re (q u u) + (re z - t im z) ‖j u‖ ^ 2 = re (q u u) + ω ‖j u‖ ^ 2`

(`ContinuousLinearMap.re_mul_scalarShiftedForm_self`,
`ContinuousLinearMap.mul_norm_sq_le_re_mul_scalarShiftedForm_self`). The sesquilinear
Lax--Milgram theorem for the rotated form
(`InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_re_mul_coercive`) then makes the
Fréchet--Riesz operator of `q_z` itself invertible
(`ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_scalarShiftedForm`), so for every `h : H`
the weak equation `q_z(u, ·) = ⟪h, j ·⟫_𝕜` has a unique solution `u : V`
(`ContinuousLinearMap.existsUnique_forall_scalarShiftedForm_apply_eq_inner`), with
`‖u‖ ≤ ‖1 - t i‖ c⁻¹ ‖j‖ ‖h‖`
(`ContinuousLinearMap.norm_formSolutionMap_scalarShiftedForm_apply_le`).

This is the complex-coefficient step of the Hodge-theoretic construction of the self-adjoint
realization of a nonnegative Laplace-type operator `P` on a Hermitian bundle, with `q` its energy
form on `H¹` and `j : H¹ → L²` the inclusion. For `z = ±i` and `ω = λ` the rotation is
`1 ± λ i`; when moreover `0 ≤ re (q u u)` and `λ ≥ 1`, the rotation `1 ± i` already works, since
by the rotation identity its real diagonal is `re (q u u) + ‖j u‖ ^ 2 ≥ (c / λ) ‖u‖ ^ 2`. The weak
solutions `u` of `q_(±i)(u, ·) = ⟪h, j ·⟫_𝕜` are what elliptic regularity places in `H²`, making
`P ± i` surjective. Here the rotated form is fed to the sesquilinear Lax--Milgram theorem over `𝕜`
directly, rather than through the realification of `V` and the real Lax--Milgram theorem.

## Main declarations

* `ContinuousLinearMap.scalarShiftedForm`: the form `q + ⟪z • j ·, j ·⟫_𝕜` (the form of `A + z`
  when `j` is injective with dense range), with `ContinuousLinearMap.scalarShiftedForm_zero`,
  `ContinuousLinearMap.scalarShiftedForm_scalarShiftedForm`, and
  `ContinuousLinearMap.scalarShiftedForm_ofReal`.
* `ContinuousLinearMap.closedFormDomain_scalarShiftedForm` and
  `ContinuousLinearMap.closedFormOperator_scalarShiftedForm`: shifting the form by `z` shifts the
  represented operator `A` to `A + z`.
* `ContinuousLinearMap.re_mul_scalarShiftedForm_self` and
  `ContinuousLinearMap.mul_norm_sq_le_re_mul_scalarShiftedForm_self`: the rotation identity and
  rotated coercivity at nonreal shifts.
* `ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_scalarShiftedForm`,
  `ContinuousLinearMap.existsUnique_forall_scalarShiftedForm_apply_eq_inner`, and
  `ContinuousLinearMap.norm_formSolutionMap_scalarShiftedForm_apply_le`: unique weak solvability at
  nonreal shifts, with a bound in the form-domain norm.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §2.1.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### The scalar shift of a form -/

section Form

variable {𝕜 V H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The shift `q_z(u, v) = q u v + ⟪z • j u, j v⟫_𝕜` of a sesquilinear form `q` by a scalar
`z : 𝕜`. When `j` is injective with dense range, it is the form of `A + z` for the operator `A`
represented by `q` (`closedFormOperator_scalarShiftedForm`). At real `z` it is `shiftedForm`
(`scalarShiftedForm_ofReal`). -/
def scalarShiftedForm (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (z : 𝕜) :
    V →L⋆[𝕜] V →L[𝕜] 𝕜 :=
  q + (innerSL 𝕜).bilinearComp (z • j) j

/-- Pointwise evaluation of `scalarShiftedForm`. -/
@[simp]
theorem scalarShiftedForm_apply (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (z : 𝕜) (u v : V) :
    scalarShiftedForm j q z u v = q u v + ⟪z • j u, j v⟫_𝕜 := by
  simp only [scalarShiftedForm, add_apply, bilinearComp_apply, smul_apply, innerSL_apply_apply]

/-- Shifting `q` by `0` leaves `q` unchanged. -/
@[simp]
theorem scalarShiftedForm_zero (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) :
    scalarShiftedForm j q 0 = q := by
  ext u v
  simp

/-- Successive scalar shifts of `q` add their shift parameters. -/
@[simp]
theorem scalarShiftedForm_scalarShiftedForm (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (z w : 𝕜) :
    scalarShiftedForm j (scalarShiftedForm j q z) w = scalarShiftedForm j q (z + w) := by
  ext u v
  simp [add_smul, inner_add_left, add_assoc]

/-- At a real scalar, `scalarShiftedForm` is the real shift `shiftedForm`. -/
@[simp]
theorem scalarShiftedForm_ofReal (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (α : ℝ) :
    scalarShiftedForm j q (α : 𝕜) = shiftedForm j q α := by
  ext u v
  rw [scalarShiftedForm_apply, shiftedForm_apply, inner_smul_left, RCLike.conj_ofReal]

/-- **The rotation identity.** If `q u u` is real, then for every real `t`,
`re ((1 - t i) q_z(u, u)) = re (q u u) + (re z - t im z) ‖j u‖ ^ 2`. -/
theorem re_mul_scalarShiftedForm_self (j : V →L[𝕜] H) {q : V →L⋆[𝕜] V →L[𝕜] 𝕜} {u : V}
    (hq : RCLike.im (q u u) = 0) (z : 𝕜) (t : ℝ) :
    RCLike.re ((1 - (t : 𝕜) * RCLike.I) * scalarShiftedForm j q z u u) =
      RCLike.re (q u u) + (RCLike.re z - t * RCLike.im z) * ‖j u‖ ^ 2 := by
  have hform : scalarShiftedForm j q z u u =
      q u u + starRingEnd 𝕜 z * ((‖j u‖ ^ 2 : ℝ) : 𝕜) := by
    rw [scalarShiftedForm_apply, inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  rw [hform, sub_mul, one_mul, mul_assoc, map_sub, RCLike.re_ofReal_mul, RCLike.I_mul_re]
  simp only [map_add, hq, RCLike.re_mul_ofReal, RCLike.im_mul_ofReal, RCLike.conj_re,
    RCLike.conj_im]
  ring

/-- **Rotated coercivity at a nonreal shift.** If `q` has real diagonal and satisfies Gårding's
inequality `c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2`, then for `im z ≠ 0` and
`t = (re z - ω) / im z` the rotated form `(1 - t i) q_z` has diagonal real part at least
`c * ‖u‖ ^ 2`. -/
theorem mul_norm_sq_le_re_mul_scalarShiftedForm_self (j : V →L[𝕜] H)
    {q : V →L⋆[𝕜] V →L[𝕜] 𝕜} {z : 𝕜} {ω c : ℝ} (hq : ∀ u, RCLike.im (q u u) = 0)
    (hz : RCLike.im z ≠ 0) (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2)
    (u : V) :
    c * ‖u‖ ^ 2 ≤ RCLike.re ((1 - (((RCLike.re z - ω) / RCLike.im z : ℝ) : 𝕜) * RCLike.I) *
      scalarShiftedForm j q z u u) := by
  rw [re_mul_scalarShiftedForm_self j (hq u), div_mul_cancel₀ _ hz, sub_sub_cancel]
  exact hcoercive u

end Form

/-! ### The operator of a scalar shift -/

section Operator

variable {𝕜 V H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Shifting `q` by a scalar multiple of `⟪j ·, j ·⟫_𝕜` leaves `closedFormDomain` unchanged. -/
@[simp]
theorem closedFormDomain_scalarShiftedForm (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (z : 𝕜) :
    closedFormDomain j (scalarShiftedForm j q z) = closedFormDomain j q := by
  ext x
  simp only [mem_closedFormDomain_iff, scalarShiftedForm_apply]
  refine exists_congr fun u => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨h, hh⟩
    exact ⟨h - z • j u, fun v => by rw [inner_sub_left, ← hh v, add_sub_cancel_right]⟩
  · rintro ⟨h, hh⟩
    exact ⟨h + z • j u, fun v => by rw [inner_add_left, hh v]⟩

/-- **The operator of a scalar shift.** Shifting `q` by `z` shifts the operator `A` represented
by `q` to `A + z`, that is, `LinearPMap.subScalar A (-z)`. -/
theorem closedFormOperator_scalarShiftedForm (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (z : 𝕜) :
    closedFormOperator j hj hdense (scalarShiftedForm j q z) =
      LinearPMap.subScalar (closedFormOperator j hj hdense q) (-z) := by
  refine LinearPMap.ext (by simp) fun x hx₁ hx₂ => ?_
  rw [LinearPMap.subScalar_apply]
  have hx₀ : x ∈ (closedFormOperator j hj hdense q).domain :=
    LinearPMap.subScalar_domain (closedFormOperator j hj hdense q) (-z) ▸ hx₂
  obtain ⟨u, hu, _⟩ := (mem_domain_closedFormOperator_iff j hj hdense q).mp hx₀
  refine closedFormOperator_apply_eq j hj hdense (scalarShiftedForm j q z) (u := u) hu
    fun v => ?_
  rw [scalarShiftedForm_apply, _root_.neg_smul, sub_neg_eq_add, inner_add_left,
    inner_closedFormOperator j hj hdense q (x := ⟨x, hx₀⟩) hu v, hu]

end Operator

/-! ### Weak solvability at nonreal shifts -/

section Solvability

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Invertibility at a nonreal shift.** If `q` has real diagonal and satisfies Gårding's
inequality `c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` with `0 < c`, then for every `z` with
`im z ≠ 0` the Fréchet--Riesz operator of `scalarShiftedForm j q z` is a unit. -/
theorem isUnit_continuousLinearMapOfBilin_scalarShiftedForm (j : V →L[𝕜] H)
    {q : V →L⋆[𝕜] V →L[𝕜] 𝕜} {z : 𝕜} {ω c : ℝ} (hc : 0 < c) (hq : ∀ u, RCLike.im (q u u) = 0)
    (hz : RCLike.im z ≠ 0) (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2) :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z)) :=
  InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_re_mul_coercive _ hc
    (mul_norm_sq_le_re_mul_scalarShiftedForm_self j hq hz hcoercive)

/-- **Weak solvability at a nonreal shift.** If `q` has real diagonal and satisfies Gårding's
inequality with `0 < c`, then for every `z` with `im z ≠ 0` and every `h : H` there is exactly one
`u : V` with `q u v + ⟪z • j u, j v⟫_𝕜 = ⟪h, j v⟫_𝕜` for all `v : V`. -/
theorem existsUnique_forall_scalarShiftedForm_apply_eq_inner (j : V →L[𝕜] H)
    {q : V →L⋆[𝕜] V →L[𝕜] 𝕜} {z : 𝕜} {ω c : ℝ} (hc : 0 < c) (hq : ∀ u, RCLike.im (q u u) = 0)
    (hz : RCLike.im z ≠ 0) (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2)
    (h : H) :
    ∃! u : V, ∀ v : V, q u v + ⟪z • j u, j v⟫_𝕜 = ⟪h, j v⟫_𝕜 := by
  have hunit := isUnit_continuousLinearMapOfBilin_scalarShiftedForm j hc hq hz hcoercive
  simpa only [scalarShiftedForm_apply, toSesqForm_apply_coe, comp_apply, innerSL_apply_apply] using
    InnerProductSpace.existsUnique_forall_apply_eq _ hunit (toSesqForm j h)

/-- **Form-domain bound at a nonreal shift.** Under the hypotheses of
`isUnit_continuousLinearMapOfBilin_scalarShiftedForm`, with `t = (re z - ω) / im z`, the weak
solution `u` of `q_z(u, ·) = ⟪h, j ·⟫_𝕜` satisfies `‖u‖ ≤ ‖1 - t i‖ * c⁻¹ * ‖j‖ * ‖h‖`. -/
theorem norm_formSolutionMap_scalarShiftedForm_apply_le (j : V →L[𝕜] H)
    {q : V →L⋆[𝕜] V →L[𝕜] 𝕜} {z : 𝕜} {ω c : ℝ} (hc : 0 < c) (hq : ∀ u, RCLike.im (q u u) = 0)
    (hz : RCLike.im z ≠ 0) (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2)
    (h : H) :
    ‖InnerProductSpace.formSolutionMap (scalarShiftedForm j q z)
        (isUnit_continuousLinearMapOfBilin_scalarShiftedForm j hc hq hz hcoercive) j h‖ ≤
      ‖1 - (((RCLike.re z - ω) / RCLike.im z : ℝ) : 𝕜) * RCLike.I‖ * c⁻¹ * ‖j‖ * ‖h‖ := by
  set w : 𝕜 := 1 - (((RCLike.re z - ω) / RCLike.im z : ℝ) : 𝕜) * RCLike.I
  have hw : w ≠ 0 := fun hw => by
    simpa only [w, map_sub, RCLike.one_re, RCLike.re_ofReal_mul, RCLike.I_re, mul_zero, sub_zero,
      map_zero, one_ne_zero] using congrArg RCLike.re hw
  have hc' : 0 < c / ‖w‖ := div_pos hc (norm_pos_iff.mpr hw)
  have hle : ∀ u, c / ‖w‖ * ‖u‖ ≤
      ‖InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z) u‖ := fun u => by
    rw [div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.mpr hw), mul_comm _ ‖w‖]
    exact InnerProductSpace.mul_norm_le_norm_mul_norm_continuousLinearMapOfBilin _
      (mul_norm_sq_le_re_mul_scalarShiftedForm_self j hq hz hcoercive) u
  calc _ ≤ (c / ‖w‖)⁻¹ * ‖j‖ * ‖h‖ :=
        InnerProductSpace.norm_formSolutionMap_apply_le _ _ hc' hle j h
    _ = ‖w‖ * c⁻¹ * ‖j‖ * ‖h‖ := by rw [inv_div, div_eq_mul_inv]

end Solvability

end ContinuousLinearMap
