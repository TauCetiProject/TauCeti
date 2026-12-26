/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Adjoint.Finrank
import TauCeti.Analysis.InnerProductSpace.Projection.OrthogonalVector

/-!
# The conformal Killing operator on Euclidean space

Let `E` be a real inner product space of finite dimension `n`. The *conformal Killing operator*
(or Ahlfors operator) sends a vector field `X : E → E` to the trace-free part of the Lie derivative
of the metric along `X`,

`L X = DX + (DX)† - (2 / n) (div X) id`,

where `div X = tr DX`. Its kernel consists of the *conformal Killing fields*, the infinitesimal
conformal transformations: `L X = 0` at `x` exactly when the symmetric part of `DX` at `x` is a
multiple of the identity (`TauCeti.conformalKillingOperator_eq_zero_iff`).

In dimension `n ≥ 3` there are few of them. This is the infinitesimal form of Liouville's theorem
on conformal maps: a `C³` conformal Killing field on a connected open set is

`X x = a + A x + c x + 2 ⟪b, x⟫ x - ‖x‖² b`

with `a b : E`, `c : ℝ` and `A` skew-adjoint, the sum of a translation, an infinitesimal rotation,
a dilation and an infinitesimal special conformal transformation
(`TauCeti.forall_mem_conformalKillingOperator_eq_zero_iff`). Hence the conformal Killing fields on
`E` form a space of dimension `(n + 1) (n + 2) / 2`, and none of them but `0` tends to `0` at
infinity. In dimension `2` this fails: on `ℂ` the conformal Killing fields are the holomorphic
functions (`TauCeti.conformalKillingOperator_eq_zero_iff_differentiableAt_complex`).

## The argument

Write `⟪DX u, v⟫ + ⟪u, DX v⟫ = 2 f ⟪u, v⟫`. Differentiating this and solving for the second
derivative of `X` (the Koszul formula) gives, in every dimension,

`D²X(w, u) = ⟪∇f, w⟫ u + ⟪∇f, u⟫ w - ⟪w, u⟫ ∇f`.

Differentiating once more, the symmetry of `D³X` in its first two arguments is a linear condition
on `Hess f`, which in dimension at least `3` forces `Hess f = 0`. So `∇f` is a constant vector
`2 b`, the field `X` has the same second derivative as `x ↦ 2 ⟪b, x⟫ x - ‖x‖² b`, and the
difference of the two is an affine map whose linear part has symmetric part a multiple of the
identity.

## Main definitions

* `TauCeti.conformalKillingOperator`: the conformal Killing operator.
* `TauCeti.conformalKillingFields`: the real vector space of smooth conformal Killing fields on `E`.

## Main results

* `TauCeti.fderiv_fderiv_apply_eq_of_inner_fderiv_add`: the second derivative of a conformal
  Killing field in terms of the gradient of its conformal factor `f`.
* `TauCeti.fderiv_gradient_eq_zero_of_inner_fderiv_add`: in dimension at least `3`, the Hessian of
  the conformal factor vanishes.
* `TauCeti.forall_mem_conformalKillingOperator_eq_zero_iff` and
  `TauCeti.forall_conformalKillingOperator_eq_zero_iff`: the classification of the conformal Killing
  fields on a connected open set and on `E`, in dimension at least `3`.
* `TauCeti.eq_zero_of_conformalKillingOperator_eq_zero_of_tendsto_zero`: in dimension at least `3`,
  a conformal Killing field on `E` that tends to `0` at infinity is `0`.
* `TauCeti.finrank_conformalKillingFields`: in dimension `n ≥ 3` the conformal Killing fields on `E`
  form a space of dimension `(n + 1) (n + 2) / 2`.
* `TauCeti.conformalKillingOperator_eq_zero_iff_differentiableAt_complex`: on `ℂ`, the equation
  `L X = 0` is the Cauchy–Riemann equation.

## References

* R. Bartnik, J. Isenberg, *The constraint equations*, in *The Einstein equations and the large
  scale behavior of gravitational fields*, Birkhäuser, 2004 (the conformal Killing operator).
* Y. Choquet-Bruhat, *General Relativity and the Einstein Equations*, Oxford University Press,
  2009, Chapter VII.
-/

public section

open ContinuousLinearMap Filter Module Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y : E → E} {U : Set E} {x : E}

/-! ### The operator -/

/-- The **conformal Killing operator** `L X = DX + (DX)† - (2 / n) (div X) id` of a vector field
`X` on a real inner product space of dimension `n`, where `div X = tr DX`. It is the trace-free part
of the Lie derivative of the metric along `X`. -/
noncomputable def conformalKillingOperator (X : E → E) (x : E) : E →L[ℝ] E :=
  fderiv ℝ X x + adjoint (fderiv ℝ X x) -
    (2 / (finrank ℝ E : ℝ) * LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) •
      ContinuousLinearMap.id ℝ E

/-- The conformal Killing operator, written out. -/
theorem conformalKillingOperator_def (X : E → E) (x : E) :
    conformalKillingOperator X x = fderiv ℝ X x + adjoint (fderiv ℝ X x) -
      (2 / (finrank ℝ E : ℝ) * LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) •
        ContinuousLinearMap.id ℝ E :=
  (rfl)

/-- The conformal Killing operator as a bilinear form:
`⟪(L X) u, v⟫ = ⟪DX u, v⟫ + ⟪u, DX v⟫ - (2 / n) (div X) ⟪u, v⟫`. -/
theorem inner_conformalKillingOperator_apply (X : E → E) (x u v : E) :
    ⟪conformalKillingOperator X x u, v⟫ = ⟪fderiv ℝ X x u, v⟫ + ⟪u, fderiv ℝ X x v⟫ -
      2 / (finrank ℝ E : ℝ) * LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap * ⟪u, v⟫ := by
  simp [conformalKillingOperator_def, inner_sub_left, inner_add_left, adjoint_inner_left,
    real_inner_smul_left]

/-- The conformal Killing operator takes values in the self-adjoint operators. -/
@[simp]
theorem adjoint_conformalKillingOperator (X : E → E) (x : E) :
    adjoint (conformalKillingOperator X x) = conformalKillingOperator X x := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [adjoint_inner_left, ← real_inner_comm, inner_conformalKillingOperator_apply,
    inner_conformalKillingOperator_apply, real_inner_comm u v,
    real_inner_comm u (fderiv ℝ X x v), real_inner_comm (fderiv ℝ X x u) v]
  ring

/-- The conformal Killing operator takes values in the trace-free operators. -/
@[simp]
theorem trace_conformalKillingOperator (X : E → E) (x : E) :
    LinearMap.trace ℝ E (conformalKillingOperator X x).toLinearMap = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [show (conformalKillingOperator X x).toLinearMap = 0 from Subsingleton.elim _ _, map_zero]
  · have hn : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℝ) (M := E)).ne'
    let b := stdOrthonormalBasis ℝ E
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp only [coe_coe, real_inner_comm (conformalKillingOperator X x _),
      inner_conformalKillingOperator_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    simp only [LinearMap.trace_eq_sum_inner _ b, real_inner_self_eq_norm_sq, b.norm_eq_one,
      coe_coe, real_inner_comm (b _) (fderiv ℝ X x _)]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp
    ring

/-- `L X` vanishes at `x` exactly when the symmetric part of `DX` at `x` is a multiple `c` of the
identity. -/
theorem conformalKillingOperator_eq_zero_iff :
    conformalKillingOperator X x = 0 ↔
      ∃ c : ℝ, ∀ u v, ⟪fderiv ℝ X x u, v⟫ + ⟪u, fderiv ℝ X x v⟫ = 2 * c * ⟪u, v⟫ := by
  refine ⟨fun h ↦ ⟨(finrank ℝ E : ℝ)⁻¹ * LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap,
    fun u v ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have := inner_conformalKillingOperator_apply X x u v
    rw [h, zero_apply, inner_zero_left] at this
    linear_combination -this
  · have hL : conformalKillingOperator X x = (2 * c - 2 / (finrank ℝ E : ℝ) *
        LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) • ContinuousLinearMap.id ℝ E := by
      refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
      rw [inner_conformalKillingOperator_apply, hc, smul_apply, id_apply, real_inner_smul_left]
      ring
    have ht := trace_conformalKillingOperator X x
    rw [hL, toLinearMap_smul, map_smul, coe_id, LinearMap.trace_id, smul_eq_mul,
      mul_eq_zero] at ht
    rcases ht with ht | ht
    · rw [hL, ht, zero_smul]
    · have : Subsingleton E := finrank_zero_iff.mp (by exact_mod_cast ht)
      exact Subsingleton.elim _ _

/-- The conformal Killing operator at `x` depends only on the germ of the field at `x`. -/
theorem conformalKillingOperator_congr (h : X =ᶠ[𝓝 x] Y) :
    conformalKillingOperator X x = conformalKillingOperator Y x := by
  rw [conformalKillingOperator_def, conformalKillingOperator_def, h.fderiv_eq]

/-- The conformal Killing operator of a sum. -/
theorem conformalKillingOperator_add (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    conformalKillingOperator (X + Y) x =
      conformalKillingOperator X x + conformalKillingOperator Y x := by
  simp only [conformalKillingOperator_def, fderiv_add hX hY, map_add, toLinearMap_add]
  module

/-- The conformal Killing operator of a constant multiple. -/
theorem conformalKillingOperator_const_smul (c : ℝ) (X : E → E) (x : E) :
    conformalKillingOperator (c • X) x = c • conformalKillingOperator X x := by
  simp only [conformalKillingOperator_def, fderiv_const_smul_field, toLinearMap_smul, map_smul,
    smul_eq_mul, Pi.smul_apply, ← star_eq_adjoint]
  module

/-! ### The explicit fields -/

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_quadratic (b x : E) :
    HasFDerivAt (fun x : E ↦ (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b)
      ((2 * ⟪b, x⟫) • ContinuousLinearMap.id ℝ E + ((2 : ℝ) • innerSL ℝ b).smulRight x -
        ((2 : ℝ) • innerSL ℝ x).smulRight b) x := by
  have h1 : HasFDerivAt (fun x : E ↦ 2 * ⟪b, x⟫) ((2 : ℝ) • innerSL ℝ b) x :=
    ((innerSL ℝ b).hasFDerivAt).const_mul 2
  have h2 : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  exact (h1.smul (hasFDerivAt_id x)).sub (h2.smul_const b)

omit [FiniteDimensional ℝ E] in
private theorem contDiff_quadratic (b : E) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun x : E ↦ (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b :=
  ((contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).smul contDiff_id).sub
    ((contDiff_norm_sq ℝ).smul contDiff_const)

omit [FiniteDimensional ℝ E] in
private theorem contDiff_affine_add_quadratic (a b : E) (A : E →L[ℝ] E) (c : ℝ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n fun x : E ↦ a + A x + c • x + (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b := by
  simpa only [add_sub_assoc, id] using
    ((contDiff_const.add A.contDiff).add (contDiff_id.const_smul c)).add (contDiff_quadratic b)

omit [FiniteDimensional ℝ E] in
private theorem inner_fderiv_quadratic_add (b x u v : E) :
    ⟪fderiv ℝ (fun x : E ↦ (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b) x u, v⟫ +
      ⟪u, fderiv ℝ (fun x : E ↦ (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b) x v⟫ =
        2 * (2 * ⟪b, x⟫) * ⟪u, v⟫ := by
  rw [(hasFDerivAt_quadratic b x).fderiv]
  simp only [add_apply, sub_apply, smul_apply, id_apply, smulRight_apply, innerSL_apply_apply,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul]
  rw [real_inner_comm u x, real_inner_comm u b]
  ring

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_explicit (a b : E) (A : E →L[ℝ] E) (c : ℝ) (x : E) :
    HasFDerivAt (fun x : E ↦ a + A x + c • x + (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b)
      (A + c • ContinuousLinearMap.id ℝ E +
        ((2 * ⟪b, x⟫) • ContinuousLinearMap.id ℝ E + ((2 : ℝ) • innerSL ℝ b).smulRight x -
          ((2 : ℝ) • innerSL ℝ x).smulRight b)) x := by
  have h := (((A.hasFDerivAt (x := x)).const_add a).add
    ((hasFDerivAt_id x).const_smul c)).add (hasFDerivAt_quadratic b x)
  refine h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  simp [add_sub_assoc]

/-- **The explicit conformal Killing fields.** In every dimension, the field
`x ↦ a + A x + c x + 2 ⟪b, x⟫ x - ‖x‖² b` with `A` skew-adjoint is a conformal Killing field. -/
theorem conformalKillingOperator_affine_add_quadratic (a b : E) {A : E →L[ℝ] E}
    (hA : adjoint A = -A) (c : ℝ) (x : E) :
    conformalKillingOperator
      (fun x ↦ a + A x + c • x + (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b) x = 0 := by
  refine conformalKillingOperator_eq_zero_iff.mpr ⟨c + 2 * ⟪b, x⟫, fun u v ↦ ?_⟩
  have h : ⟪A u, v⟫ = -⟪u, A v⟫ := by
    rw [← adjoint_inner_right, hA, neg_apply, inner_neg_right]
  rw [(hasFDerivAt_explicit a b A c x).fderiv]
  simp only [add_apply, sub_apply, smul_apply, id_apply, smulRight_apply, innerSL_apply_apply,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul, h]
  rw [real_inner_comm u x, real_inner_comm u b]
  ring

/-! ### The derivatives of a conformal Killing field and of its conformal factor -/

omit [FiniteDimensional ℝ E] in
/-- **The second derivative of a conformal Killing field.** If the symmetric part of `DX` is
`f • id` near `x`, then `D²X(w, u) = ⟪∇f, w⟫ u + ⟪∇f, u⟫ w - ⟪w, u⟫ ∇f` at `x`. -/
theorem fderiv_fderiv_apply_eq_of_inner_fderiv_add [CompleteSpace E] {f : E → ℝ}
    (hX : ContDiffAt ℝ 2 X x) (hf : DifferentiableAt ℝ f x)
    (h : ∀ᶠ y in 𝓝 x, ∀ u v, ⟪fderiv ℝ X y u, v⟫ + ⟪u, fderiv ℝ X y v⟫ = 2 * f y * ⟪u, v⟫)
    (w u : E) :
    fderiv ℝ (fderiv ℝ X) x w u = ⟪∇ f x, w⟫ • u + ⟪∇ f x, u⟫ • w - ⟪w, u⟫ • ∇ f x := by
  -- Differentiate the identity in the direction `w`.
  have hd (w u v : E) : ⟪fderiv ℝ (fderiv ℝ X) x w u, v⟫ + ⟪fderiv ℝ (fderiv ℝ X) x w v, u⟫ =
      2 * ⟪∇ f x, w⟫ * ⟪u, v⟫ := by
    have hD (u : E) := hX.hasFDerivAt_fderiv_apply le_rfl u
    have h1 := ((hD u).inner ℝ (hasFDerivAt_const v x)).add
      ((hasFDerivAt_const u x).inner ℝ (hD v))
    have h2 := (hf.hasFDerivAt.const_mul 2).mul_const ⟪u, v⟫
    have h3 := congr($((h1.congr_of_eventuallyEq (h.mono fun y hy ↦ (hy u v).symm)).unique h2) w)
    simp only [add_apply, comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      zero_apply, inner_zero_left, inner_zero_right, zero_add, add_zero, flip_apply, smul_apply,
      smul_eq_mul] at h3
    rw [inner_gradient_left, real_inner_comm u (fderiv ℝ (fderiv ℝ X) x w v)]
    linear_combination h3
  have hs (w u : E) : fderiv ℝ (fderiv ℝ X) x w u = fderiv ℝ (fderiv ℝ X) x u w :=
    hX.isSymmSndFDerivAt (by simp) w u
  -- Solve for the second derivative by the Koszul formula.
  refine ext_inner_right ℝ fun v ↦ ?_
  have h1 := hd w u v
  have h2 := hd u w v
  have h3 := hd v w u
  rw [hs u w] at h2
  rw [hs v w, hs v u] at h3
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
  linear_combination (h1 + h2 - h3) / 2

omit [FiniteDimensional ℝ E] in
/-- In dimension at least `3`, an operator `G` is zero if the expression
`⟪G z, w⟫ u + ⟪G z, u⟫ w - ⟪w, u⟫ G z` is symmetric in `z` and `w`. -/
private theorem eq_zero_of_inner_smul_symm (hn : 3 ≤ finrank ℝ E) {G : E →L[ℝ] E}
    (h : ∀ z w u, ⟪G z, w⟫ • u + ⟪G z, u⟫ • w - ⟪w, u⟫ • G z =
      ⟪G w, z⟫ • u + ⟪G w, u⟫ • z - ⟪z, u⟫ • G w) : G = 0 := by
  classical
  -- Pairing the identity with a unit vector `w` orthogonal to `z` and `u`.
  have key (z w u : E) (hw : ‖w‖ = 1) (hz : ⟪z, w⟫ = 0) (hu : ⟪u, w⟫ = 0) :
      ⟪G z, u⟫ = -(⟪z, u⟫ * ⟪G w, w⟫) := by
    have := congr(⟪$(h z w u), w⟫)
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hz, hu,
      real_inner_self_eq_norm_sq, hw, real_inner_comm u w] at this
    linear_combination this
  have hex (z u : E) : ∃ w : E, ‖w‖ = 1 ∧ ⟪z, w⟫ = 0 ∧ ⟪u, w⟫ = 0 := by
    obtain ⟨w, hw, hw'⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (𝕜 := ℝ)
      {z, u} (Finset.card_le_two.trans_lt hn)
    exact ⟨w, hw, hw' z (by simp), hw' u (by simp)⟩
  -- The quadratic form of `G` changes sign between orthogonal unit vectors, so it vanishes.
  have hq (w : E) (hw : ‖w‖ = 1) : ⟪G w, w⟫ = 0 := by
    obtain ⟨b, hb, hwb, -⟩ := hex w w
    obtain ⟨c, hc, hwc, hbc⟩ := hex w b
    have h1 := key w b w hb hwb hwb
    have h2 := key w c w hc hwc hwc
    have h3 := key b c b hc hbc hbc
    rw [real_inner_self_eq_norm_sq, hw] at h1 h2
    rw [real_inner_self_eq_norm_sq, hb] at h3
    linarith
  refine ContinuousLinearMap.ext fun z ↦ ext_inner_right ℝ fun u ↦ ?_
  obtain ⟨w, hw, hz, hu⟩ := hex z u
  rw [key z w u hw hz hu, hq w hw, mul_zero, neg_zero, zero_apply, inner_zero_left]

/-- **The conformal factor of a conformal Killing field has zero Hessian** in dimension at least
`3`: if the symmetric part of `DX` is `f • id` near `x`, then `Hess f = 0` at `x`. -/
theorem fderiv_gradient_eq_zero_of_inner_fderiv_add (hn : 3 ≤ finrank ℝ E) {f : E → ℝ}
    (hX : ContDiffAt ℝ 3 X x) (hf : ContDiffAt ℝ 2 f x)
    (h : ∀ᶠ y in 𝓝 x, ∀ u v, ⟪fderiv ℝ X y u, v⟫ + ⟪u, fderiv ℝ X y v⟫ = 2 * f y * ⟪u, v⟫) :
    fderiv ℝ (∇ f) x = 0 := by
  have hg : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) x) x :=
    ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hDX : ContDiffAt ℝ 2 (fderiv ℝ X) x := hX.fderiv_right (by norm_num)
  have hD2 : ∀ᶠ y in 𝓝 x, ∀ w u, fderiv ℝ (fderiv ℝ X) y w u =
      ⟪∇ f y, w⟫ • u + ⟪∇ f y, u⟫ • w - ⟪w, u⟫ • ∇ f y := by
    filter_upwards [h.eventually_nhds, (hX.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually
      (by simp), hf.eventually (by simp)] with y hy hXy hfy
    exact fderiv_fderiv_apply_eq_of_inner_fderiv_add hXy (hfy.differentiableAt (by simp)) hy
  -- The third derivative of `X`, computed from the formula for the second derivative.
  have hD3 (z w u : E) : fderiv ℝ (fderiv ℝ (fderiv ℝ X)) x z w u =
      ⟪fderiv ℝ (∇ f) x z, w⟫ • u + ⟪fderiv ℝ (∇ f) x z, u⟫ • w -
        ⟪w, u⟫ • fderiv ℝ (∇ f) x z := by
    have h1 := (hDX.hasFDerivAt_fderiv_apply le_rfl w).clm_apply (hasFDerivAt_const u x)
    have hin (v : E) := hg.inner ℝ (hasFDerivAt_const v x)
    have h2 := (((hin w).smul_const u).add ((hin u).smul_const w)).sub (hg.const_smul ⟪w, u⟫)
    have h3 := congr($((h1.congr_of_eventuallyEq (hD2.mono fun y hy ↦ (hy w u).symm)).unique h2) z)
    simpa [fderivInnerCLM_apply] using h3
  refine eq_zero_of_inner_smul_symm hn fun z w u ↦ ?_
  rw [← hD3, ← hD3, hDX.isSymmSndFDerivAt (by simp) z w]

/-! ### Classification -/

/-- If the symmetric part of `DX` is `f • id` on a connected open set `U`, in dimension at
least `3`, then on `U` the field `X` is the sum of `x ↦ 2 ⟪b, x⟫ x - ‖x‖² b` for a vector `b` and
an affine map `x ↦ B x + a`. -/
private theorem exists_eq_quadratic_add (hn : 3 ≤ finrank ℝ E) {f : E → ℝ}
    (hX : ContDiffOn ℝ 3 X U) (hf : ContDiffOn ℝ 2 f U) (hU : IsOpen U) (hU' : IsPreconnected U)
    (h : ∀ x ∈ U, ∀ u v, ⟪fderiv ℝ X x u, v⟫ + ⟪u, fderiv ℝ X x v⟫ = 2 * f x * ⟪u, v⟫) :
    ∃ (a b : E) (B : E →L[ℝ] E),
      ∀ x ∈ U, X x = (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b + B x + a := by
  have hev : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, ∀ u v,
      ⟪fderiv ℝ X y u, v⟫ + ⟪u, fderiv ℝ X y v⟫ = 2 * f y * ⟪u, v⟫ := fun x hx ↦
    (hU.eventually_mem hx).mono h
  -- The gradient of `f` is a constant vector `2 b`.
  obtain ⟨g, hg⟩ := hU.exists_is_const_of_fderiv_eq_zero hU'
    ((hf.gradient_of_isOpen hU (m := 1) (by norm_num)).differentiableOn one_ne_zero) fun x hx ↦
      fderiv_gradient_eq_zero_of_inner_fderiv_add hn (hX.contDiffAt (hU.mem_nhds hx))
        (hf.contDiffAt (hU.mem_nhds hx)) (hev x hx)
  obtain ⟨b, rfl⟩ : ∃ b : E, (2 : ℝ) • b = g :=
    ⟨(2 : ℝ)⁻¹ • g, smul_inv_smul₀ two_ne_zero g⟩
  -- So `X` has the same second derivative as the quadratic field `P` of `b`.
  let P : E → E := fun x ↦ (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b
  have hP : ContDiff ℝ 3 P := contDiff_quadratic b
  have hD2 : ∀ x ∈ U, fderiv ℝ (fderiv ℝ X) x = fderiv ℝ (fderiv ℝ P) x := fun x hx ↦ by
    have hgb : HasGradientAt (fun y : E ↦ 2 * ⟪b, y⟫) ((2 : ℝ) • b) x := by
      simpa only [real_inner_smul_left] using
        hasGradientAt_inner_const_left (𝕜 := ℝ) ((2 : ℝ) • b) x
    ext w u
    rw [fderiv_fderiv_apply_eq_of_inner_fderiv_add
        ((hX.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num))
        ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) (hev x hx),
      fderiv_fderiv_apply_eq_of_inner_fderiv_add (hP.contDiffAt.of_le (by norm_num))
        hgb.differentiableAt (.of_forall (inner_fderiv_quadratic_add b)), hg x hx, hgb.gradient]
  -- Integrate twice.
  obtain ⟨B, hB⟩ := hU.exists_eq_add_of_fderiv_eq hU'
    ((hX.fderiv_of_isOpen hU (m := 2) (by norm_num)).differentiableOn (by simp))
    ((hP.fderiv_right (m := 2) (by norm_num)).differentiable (by simp)).differentiableOn hD2
  obtain ⟨a, ha⟩ := hU.exists_eq_add_of_fderiv_eq hU' (g := fun x ↦ P x + B x)
    (hX.differentiableOn (by simp))
    ((hP.differentiable (by simp)).add B.differentiable).differentiableOn fun x hx ↦ by
      rw [hB hx, fderiv_fun_add (hP.differentiable (by simp) x) B.differentiableAt, B.fderiv]
  exact ⟨a, b, B, ha⟩

/-- The hard direction of `TauCeti.forall_mem_conformalKillingOperator_eq_zero_iff`. -/
private theorem exists_eq_of_conformalKillingOperator_eq_zero (hn : 3 ≤ finrank ℝ E)
    (hX : ContDiffOn ℝ 3 X U) (hU : IsOpen U) (hU' : IsPreconnected U)
    (hL : ∀ x ∈ U, conformalKillingOperator X x = 0) :
    ∃ (a b : E) (A : E →L[ℝ] E) (c : ℝ), adjoint A = -A ∧
      ∀ x ∈ U, X x = a + A x + c • x + (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, 0, 0, 0, by simp, by simp⟩
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  -- The conformal factor is `f = ⟪DX e, e⟫` for a unit vector `e`, a `C²` function on `U`.
  let f : E → ℝ := fun x ↦ ⟪fderiv ℝ X x e, e⟫
  have hf : ContDiffOn ℝ 2 f U :=
    ((hX.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const).inner ℝ contDiffOn_const
  have hfX : ∀ x ∈ U, ∀ u v,
      ⟪fderiv ℝ X x u, v⟫ + ⟪u, fderiv ℝ X x v⟫ = 2 * f x * ⟪u, v⟫ := fun x hx ↦ by
    obtain ⟨c, hc⟩ := conformalKillingOperator_eq_zero_iff.mp (hL x hx)
    have : c = f x := by
      have := hc e e
      rw [real_inner_self_eq_norm_sq, he, real_inner_comm (fderiv ℝ X x e) e] at this
      linarith
    exact this ▸ hc
  obtain ⟨a, b, B, hB⟩ := exists_eq_quadratic_add hn hX hf hU hU' hfX
  -- The symmetric part of `B` is a multiple `c` of the identity.
  set c : ℝ := f x₀ - 2 * ⟪b, x₀⟫ with hc
  have hD : fderiv ℝ X x₀ = fderiv ℝ (fun x : E ↦ (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b) x₀ + B := by
    have hd := (hasFDerivAt_quadratic b x₀).differentiableAt
    rw [Filter.EventuallyEq.fderiv_eq ((hU.eventually_mem hx₀).mono hB), fderiv_add_const,
      fderiv_fun_add hd B.differentiableAt, B.fderiv]
  have hBc (u v : E) : ⟪B u, v⟫ + ⟪u, B v⟫ = 2 * c * ⟪u, v⟫ := by
    have h1 := hfX x₀ hx₀ u v
    simp only [hD, add_apply, inner_add_left, inner_add_right] at h1
    linear_combination (norm := (rw [hc]; ring)) h1 - inner_fderiv_quadratic_add b x₀ u v
  refine ⟨a, b, B - c • ContinuousLinearMap.id ℝ E, c, ?_, fun x hx ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [adjoint_inner_left]
    simp only [neg_apply, sub_apply, smul_apply, id_apply, inner_neg_left, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    linear_combination hBc u v
  · simp only [hB x hx, sub_apply, smul_apply, id_apply]
    abel

/-- **Classification of the conformal Killing fields on a connected open set.** In dimension at
least `3`, a `C³` vector field `X` on a connected open set `U` satisfies `L X = 0` on `U` if and
only if `X x = a + A x + c x + 2 ⟪b, x⟫ x - ‖x‖² b` on `U`, for vectors `a` and `b`, a skew-adjoint
operator `A` and a real number `c`. -/
theorem forall_mem_conformalKillingOperator_eq_zero_iff (hn : 3 ≤ finrank ℝ E)
    (hX : ContDiffOn ℝ 3 X U) (hU : IsOpen U) (hU' : IsPreconnected U) :
    (∀ x ∈ U, conformalKillingOperator X x = 0) ↔
      ∃ (a b : E) (A : E →L[ℝ] E) (c : ℝ), adjoint A = -A ∧
        ∀ x ∈ U, X x = a + A x + c • x + (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b := by
  refine ⟨exists_eq_of_conformalKillingOperator_eq_zero hn hX hU hU', ?_⟩
  rintro ⟨a, b, A, c, hA, h⟩ x hx
  rw [conformalKillingOperator_congr ((hU.eventually_mem hx).mono h)]
  exact conformalKillingOperator_affine_add_quadratic a b hA c x

/-- **Classification of the conformal Killing fields on Euclidean space.** In dimension at least
`3`, a `C³` vector field `X` on `E` satisfies `L X = 0` if and only if
`X x = a + A x + c x + 2 ⟪b, x⟫ x - ‖x‖² b` for vectors `a` and `b`, a skew-adjoint operator `A` and
a real number `c`. -/
theorem forall_conformalKillingOperator_eq_zero_iff (hn : 3 ≤ finrank ℝ E)
    (hX : ContDiff ℝ 3 X) :
    (∀ x, conformalKillingOperator X x = 0) ↔
      ∃ (a b : E) (A : E →L[ℝ] E) (c : ℝ), adjoint A = -A ∧
        ∀ x, X x = a + A x + c • x + (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b := by
  simpa using forall_mem_conformalKillingOperator_eq_zero_iff hn hX.contDiffOn isOpen_univ
    isPreconnected_univ

/-! ### Conformal Killing fields vanishing at infinity -/

/-- A quadratic polynomial with vector coefficients that tends to `0` at infinity is `0`. -/
private theorem eq_zero_of_tendsto_quadratic {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a p q : F}
    (h : Tendsto (fun t : ℝ ↦ a + t • p + t ^ 2 • q) atTop (𝓝 0)) : a = 0 ∧ p = 0 ∧ q = 0 := by
  have hi : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hq : q = 0 := by
    have h1 := ((hi.pow 2).smul h).sub (((hi.pow 2).smul_const a).add (hi.smul_const p))
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (by simpa using h1)
    filter_upwards [eventually_ne_atTop 0] with t ht
    match_scalars <;> field_simp <;> ring
  subst hq
  have hp : p = 0 := by
    have h1 := (hi.smul h).sub (hi.smul_const a)
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (by simpa using h1)
    filter_upwards [eventually_ne_atTop 0] with t ht
    match_scalars
    field_simp
  subst hp
  exact ⟨by simpa using h, rfl, rfl⟩

/-- If an explicit conformal Killing field `x ↦ a + A x + c x + 2 ⟪b, x⟫ x - ‖x‖² b`, with `A`
skew-adjoint, tends to `0` at infinity, then all its coefficients are zero. In particular the
coefficients are determined by the field. -/
theorem affine_add_quadratic_eq_zero_of_tendsto_zero [Nontrivial E] {a b : E}
    {A : E →L[ℝ] E} {c : ℝ} (hA : adjoint A = -A)
    (h : Tendsto (fun x ↦ a + A x + c • x + (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b) (cocompact E) (𝓝 0)) :
    a = 0 ∧ b = 0 ∧ A = 0 ∧ c = 0 := by
  have key (v : E) (hv : v ≠ 0) :
      a = 0 ∧ A v + c • v = 0 ∧ (2 * ⟪b, v⟫) • v - ‖v‖ ^ 2 • b = 0 := by
    have hv' : Tendsto (fun t : ℝ ↦ t • v) atTop (cocompact E) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simp only [norm_smul]
      exact tendsto_norm_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hv)
    refine eq_zero_of_tendsto_quadratic ((h.comp hv').congr fun t ↦ ?_)
    simp only [Function.comp_apply, map_smul, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    module
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hb : b = 0 := by
    by_contra hb
    have := (key b hb).2.2
    rw [real_inner_self_eq_norm_sq, ← sub_smul, smul_eq_zero] at this
    have := norm_pos_iff.mpr hb
    rcases ‹_ ∨ _› with h | h
    · nlinarith
    · exact hb h
  have hskew (u : E) : ⟪A u, u⟫ = 0 := by
    have h1 : ⟪A u, u⟫ = -⟪u, A u⟫ := by
      rw [← adjoint_inner_right, hA, neg_apply, inner_neg_right]
    rw [real_inner_comm] at h1 ⊢
    linarith
  have hc : c = 0 := by
    have := congr(⟪$((key v hv).2.1), v⟫)
    rw [inner_add_left, hskew, real_inner_smul_left, inner_zero_left, zero_add, mul_eq_zero] at this
    exact this.resolve_right (by simpa using hv)
  refine ⟨(key v hv).1, hb, ContinuousLinearMap.ext fun u ↦ ?_, hc⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · simpa [hc] using (key u hu).2.1

/-- **A conformal Killing field on Euclidean space that tends to `0` at infinity is zero**, in
dimension at least `3`. -/
theorem eq_zero_of_conformalKillingOperator_eq_zero_of_tendsto_zero (hn : 3 ≤ finrank ℝ E)
    (hX : ContDiff ℝ 3 X) (hL : ∀ x, conformalKillingOperator X x = 0)
    (hlim : Tendsto X (cocompact E) (𝓝 0)) : X = 0 := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨a, b, A, c, hA, h⟩ := (forall_conformalKillingOperator_eq_zero_iff hn hX).mp hL
  obtain ⟨rfl, rfl, rfl, rfl⟩ := affine_add_quadratic_eq_zero_of_tendsto_zero hA (hlim.congr h)
  funext x
  simp [h x]

/-! ### The space of conformal Killing fields -/

variable (E) in
/-- The real vector space of smooth **conformal Killing fields** on `E`: the smooth vector fields
`X` with `L X = 0` everywhere. In dimension at least `3`, a `C³` field with `L X = 0` is
automatically smooth, by `TauCeti.forall_conformalKillingOperator_eq_zero_iff`. -/
def conformalKillingFields : Submodule ℝ (E → E) where
  carrier := {X | ContDiff ℝ ∞ X ∧ ∀ x, conformalKillingOperator X x = 0}
  add_mem' hX hY := ⟨hX.1.add hY.1, fun x ↦ by
    rw [conformalKillingOperator_add (hX.1.differentiable (by simp) x)
      (hY.1.differentiable (by simp) x), hX.2, hY.2, add_zero]⟩
  zero_mem' := ⟨contDiff_const, fun x ↦ by
    simpa using conformalKillingOperator_const_smul 0 (0 : E → E) x⟩
  smul_mem' c X hX := ⟨hX.1.const_smul c, fun x ↦ by
    rw [conformalKillingOperator_const_smul, hX.2, smul_zero]⟩

/-- A field is in `conformalKillingFields E` exactly when it is smooth and `L X = 0`. -/
@[simp]
theorem mem_conformalKillingFields :
    X ∈ conformalKillingFields E ↔ ContDiff ℝ ∞ X ∧ ∀ x, conformalKillingOperator X x = 0 :=
  Iff.rfl

variable (E) in
/-- The parametrization of the explicit conformal Killing fields by their coefficients
`(a, A, c, b)`, as a linear map. -/
private noncomputable def explicitField :
    E × skewAdjoint.submodule ℝ (E →L[ℝ] E) × ℝ × E →ₗ[ℝ] E → E where
  toFun p x := p.1 + (p.2.1 : E →L[ℝ] E) x + p.2.2.1 • x + (2 * ⟪p.2.2.2, x⟫) • x -
    ‖x‖ ^ 2 • p.2.2.2
  map_add' p q := by
    ext x
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_apply, inner_add_left,
      Pi.add_apply]
    module
  map_smul' r p := by
    ext x
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_apply,
      real_inner_smul_left, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    module

/-- **The dimension of the space of conformal Killing fields.** On a Euclidean space of dimension
`n ≥ 3` the conformal Killing fields form a real vector space of dimension
`(n + 1) (n + 2) / 2`. -/
theorem finrank_conformalKillingFields (hn : 3 ≤ finrank ℝ E) :
    finrank ℝ (conformalKillingFields E) = (finrank ℝ E + 1) * (finrank ℝ E + 2) / 2 := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hskew {A : E →L[ℝ] E} : A ∈ skewAdjoint.submodule ℝ (E →L[ℝ] E) ↔ adjoint A = -A :=
    Iff.rfl
  have hinj : Function.Injective (explicitField E) := by
    refine (injective_iff_map_eq_zero _).mpr fun ⟨a, A, c, b⟩ h ↦ ?_
    obtain ⟨rfl, rfl, hA, rfl⟩ := affine_add_quadratic_eq_zero_of_tendsto_zero (a := a)
      (b := b) (c := c) (hskew.mp A.property) (tendsto_const_nhds.congr fun x ↦ (congrFun h x).symm)
    simp [Subtype.ext_iff, hA]
  have hrange : LinearMap.range (explicitField E) = conformalKillingFields E := by
    ext X
    refine ⟨?_, fun ⟨hX, hL⟩ ↦ ?_⟩
    · rintro ⟨⟨a, A, c, b⟩, rfl⟩
      refine ⟨?_, conformalKillingOperator_affine_add_quadratic a b (hskew.mp A.property) c⟩
      exact contDiff_affine_add_quadratic a b A.val c
    · obtain ⟨a, b, A, c, hA, h⟩ := (forall_conformalKillingOperator_eq_zero_iff hn
        (mod_cast contDiff_infty.mp hX 3)).mp hL
      exact ⟨⟨a, ⟨A, hskew.mpr hA⟩, c, b⟩, funext fun x ↦ (h x).symm⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_prod, finrank_prod, finrank_prod,
    finrank_self, finrank_skewAdjoint_continuousLinearMap]
  generalize finrank ℝ E = n
  rw [mul_comm, ← Nat.add_sub_cancel (n := n + 1) (m := 1), ← Nat.choose_two_right,
    Nat.choose_succ_succ' (n + 1) 1, Nat.choose_succ_succ' n 1]
  simp only [Nat.choose_one_right, Nat.reduceAdd]
  ring

/-! ### The complex plane -/

/-- **In the plane, conformal Killing fields are holomorphic functions.** For a function
`X : ℂ → ℂ` that is real differentiable at `z`, the conformal Killing equation `L X = 0` at `z`
holds if and only if `X` is complex differentiable at `z`. So the classification in dimension at
least `3` has no analogue in dimension `2`. -/
theorem conformalKillingOperator_eq_zero_iff_differentiableAt_complex {X : ℂ → ℂ} {z : ℂ}
    (hX : DifferentiableAt ℝ X z) :
    conformalKillingOperator X z = 0 ↔ DifferentiableAt ℂ X z := by
  rw [conformalKillingOperator_eq_zero_iff, differentiableAt_complex_iff_differentiableAt_real,
    and_iff_right hX]
  set L := fderiv ℝ X z
  have hL (u : ℂ) : L u = u.re • L 1 + u.im • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  constructor
  · rintro ⟨c, hc⟩
    have h1 := hc 1 1
    have h2 := hc 1 Complex.I
    have h3 := hc Complex.I Complex.I
    simp [Complex.inner] at h1 h2 h3
    apply Complex.ext <;> simp <;> linarith
  · intro h
    refine ⟨(L 1).re, fun u v ↦ ?_⟩
    rw [hL u, hL v, h]
    simp [Complex.inner]
    ring

end TauCeti
