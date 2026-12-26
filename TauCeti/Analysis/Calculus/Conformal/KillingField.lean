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
public import TauCeti.Analysis.InnerProductSpace.Trace.Free
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Asymptotics.VectorPolynomial
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Adjoint.Finrank
import TauCeti.Analysis.InnerProductSpace.KulkarniNomizu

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
  traceFreePart ℝ E (fderiv ℝ X x + adjoint (fderiv ℝ X x))

/-- The conformal Killing operator is the trace-free part of `DX + (DX)†`. -/
theorem conformalKillingOperator_eq_traceFreePart (X : E → E) (x : E) :
    conformalKillingOperator X x = traceFreePart ℝ E (fderiv ℝ X x + adjoint (fderiv ℝ X x)) :=
  (rfl)

/-- The conformal Killing operator, written out. -/
theorem conformalKillingOperator_def (X : E → E) (x : E) :
    conformalKillingOperator X x = fderiv ℝ X x + adjoint (fderiv ℝ X x) -
      (2 / (finrank ℝ E : ℝ) * LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) •
        ContinuousLinearMap.id ℝ E := by
  rw [conformalKillingOperator_eq_traceFreePart, traceFreePart_apply, toLinearMap_add, map_add,
    trace_adjoint, RCLike.conj_to_real, ← two_mul, mul_div_right_comm]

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
  rw [← star_eq_adjoint, conformalKillingOperator_eq_traceFreePart, ← star_eq_adjoint]
  exact (IsSelfAdjoint.add_star_self (fderiv ℝ X x)).traceFreePart.star_eq

/-- The conformal Killing operator takes values in the trace-free operators. -/
@[simp]
theorem trace_conformalKillingOperator (X : E → E) (x : E) :
    LinearMap.trace ℝ E (conformalKillingOperator X x).toLinearMap = 0 := by
  rw [conformalKillingOperator_eq_traceFreePart, trace_traceFreePart]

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

/-- The conformal Killing operator of the zero field. -/
@[simp]
theorem conformalKillingOperator_zero (x : E) : conformalKillingOperator (0 : E → E) x = 0 := by
  simp [conformalKillingOperator_eq_traceFreePart]

/-- The conformal Killing operator of a sum. -/
theorem conformalKillingOperator_add (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    conformalKillingOperator (X + Y) x =
      conformalKillingOperator X x + conformalKillingOperator Y x := by
  simp only [conformalKillingOperator_eq_traceFreePart, fderiv_add hX hY, map_add]
  abel

/-- The conformal Killing operator of the negative of a field. -/
@[simp]
theorem conformalKillingOperator_neg (X : E → E) (x : E) :
    conformalKillingOperator (-X) x = -conformalKillingOperator X x := by
  simp only [conformalKillingOperator_eq_traceFreePart, fderiv_neg, map_neg, ← neg_add]

/-- The conformal Killing operator of a difference. -/
theorem conformalKillingOperator_sub (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    conformalKillingOperator (X - Y) x =
      conformalKillingOperator X x - conformalKillingOperator Y x := by
  rw [sub_eq_add_neg, conformalKillingOperator_add hX hY.neg, conformalKillingOperator_neg,
    sub_eq_add_neg]

/-- The conformal Killing operator of a constant multiple. -/
theorem conformalKillingOperator_const_smul (c : ℝ) (X : E → E) (x : E) :
    conformalKillingOperator (c • X) x = c • conformalKillingOperator X x := by
  simp only [conformalKillingOperator_eq_traceFreePart, fderiv_const_smul_field, Pi.smul_apply,
    map_smulₛₗ, RCLike.conj_to_real, ← smul_add, RingHom.id_apply]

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

/-- **The explicit conformal Killing fields.** In every dimension, the field
`x ↦ a + A x + c x + 2 ⟪b, x⟫ x - ‖x‖² b` with `A` skew-adjoint is a conformal Killing field. -/
theorem conformalKillingOperator_affine_add_quadratic (a b : E) {A : E →L[ℝ] E}
    (hA : adjoint A = -A) (c : ℝ) (x : E) :
    conformalKillingOperator
      (fun x ↦ a + A x + c • x + (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b) x = 0 := by
  refine conformalKillingOperator_eq_zero_iff.mpr ⟨c + 2 * ⟪b, x⟫, fun u v ↦ ?_⟩
  have h : ⟪A u, v⟫ = -⟪u, A v⟫ := by
    rw [← adjoint_inner_right, hA, neg_apply, inner_neg_right]
  have hD : fderiv ℝ (fun x ↦ a + A x + c • x + (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b) x =
      A + c • ContinuousLinearMap.id ℝ E +
        fderiv ℝ (fun x : E ↦ (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b) x := by
    have h1 := ((A.hasFDerivAt.const_add a).add ((hasFDerivAt_id x).const_smul c)).add
      (hasFDerivAt_quadratic b x).differentiableAt.hasFDerivAt
    exact (h1.congr_of_eventuallyEq (.of_forall fun y ↦ by simp [add_sub_assoc])).fderiv
  simp only [hD, add_apply, smul_apply, id_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h]
  linear_combination inner_fderiv_quadratic_add b x u v

/-! ### The derivatives of a conformal Killing field and of its conformal factor -/

omit [FiniteDimensional ℝ E] in
/-- The conformal factor `f` is one derivative less regular than `X`, because `f = ⟪DX e, e⟫` for
a unit vector `e`. -/
private theorem contDiffAt_of_inner_fderiv_add [Nontrivial E] {f : E → ℝ} {m n : ℕ∞ω}
    (hX : ContDiffAt ℝ n X x) (hmn : m + 1 ≤ n)
    (h : ∀ᶠ y in 𝓝 x, ∀ u v, ⟪fderiv ℝ X y u, v⟫ + ⟪u, fderiv ℝ X y v⟫ = 2 * f y * ⟪u, v⟫) :
    ContDiffAt ℝ m f x := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hf : ContDiffAt ℝ m (fun y ↦ ⟪fderiv ℝ X y e, e⟫) x :=
    ((hX.fderiv_right hmn).clm_apply contDiffAt_const).inner ℝ contDiffAt_const
  refine hf.congr_of_eventuallyEq (h.mono fun y hy ↦ ?_)
  have := hy e e
  rw [real_inner_self_eq_norm_sq, he, real_inner_comm (fderiv ℝ X y e) e] at this
  linarith

omit [FiniteDimensional ℝ E] in
/-- **The second derivative of a conformal Killing field.** If the symmetric part of `DX` is
`f • id` near `x`, then `D²X(w, u) = ⟪∇f, w⟫ u + ⟪∇f, u⟫ w - ⟪w, u⟫ ∇f` at `x`. -/
theorem fderiv_fderiv_apply_eq_of_inner_fderiv_add [CompleteSpace E] {f : E → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (h : ∀ᶠ y in 𝓝 x, ∀ u v, ⟪fderiv ℝ X y u, v⟫ + ⟪u, fderiv ℝ X y v⟫ = 2 * f y * ⟪u, v⟫)
    (w u : E) :
    fderiv ℝ (fderiv ℝ X) x w u = ⟪∇ f x, w⟫ • u + ⟪∇ f x, u⟫ • w - ⟪w, u⟫ • ∇ f x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  have hf : DifferentiableAt ℝ f x :=
    (contDiffAt_of_inner_fderiv_add (m := 1) hX (by norm_num) h).differentiableAt one_ne_zero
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

/-- **The conformal factor of a conformal Killing field has zero Hessian** in dimension at least
`3`: if the symmetric part of `DX` is `f • id` near `x`, then `Hess f = 0` at `x`. -/
theorem fderiv_gradient_eq_zero_of_inner_fderiv_add (hn : 3 ≤ finrank ℝ E) {f : E → ℝ}
    (hX : ContDiffAt ℝ 3 X x)
    (h : ∀ᶠ y in 𝓝 x, ∀ u v, ⟪fderiv ℝ X y u, v⟫ + ⟪u, fderiv ℝ X y v⟫ = 2 * f y * ⟪u, v⟫) :
    fderiv ℝ (∇ f) x = 0 := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hf : ContDiffAt ℝ 2 f x := contDiffAt_of_inner_fderiv_add hX (by norm_num) h
  have hg : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) x) x :=
    ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hDX : ContDiffAt ℝ 2 (fderiv ℝ X) x := hX.fderiv_right (by norm_num)
  have hD2 : ∀ᶠ y in 𝓝 x, ∀ w u, fderiv ℝ (fderiv ℝ X) y w u =
      ⟪∇ f y, w⟫ • u + ⟪∇ f y, u⟫ • w - ⟪w, u⟫ • ∇ f y := by
    filter_upwards [h.eventually_nhds, (hX.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually
      (by simp)] with y hy hXy
    exact fderiv_fderiv_apply_eq_of_inner_fderiv_add hXy hy
  -- The third derivative of `X`, computed from the formula for the second derivative.
  have hD3 (z w u : E) : fderiv ℝ (fderiv ℝ (fderiv ℝ X)) x z w u =
      ⟪fderiv ℝ (∇ f) x z, w⟫ • u + ⟪fderiv ℝ (∇ f) x z, u⟫ • w -
        ⟪w, u⟫ • fderiv ℝ (∇ f) x z := by
    have h1 := (hDX.hasFDerivAt_fderiv_apply le_rfl w).clm_apply (hasFDerivAt_const u x)
    have hin (v : E) := hg.inner ℝ (hasFDerivAt_const v x)
    have h2 := (((hin w).smul_const u).add ((hin u).smul_const w)).sub (hg.const_smul ⟪w, u⟫)
    have h3 := congr($((h1.congr_of_eventuallyEq (hD2.mono fun y hy ↦ (hy w u).symm)).unique h2) z)
    simpa [fderivInnerCLM_apply] using h3
  have hG (a b : E) : ⟪fderiv ℝ (∇ f) x a, b⟫ = ⟪fderiv ℝ (∇ f) x b, a⟫ :=
    (isSymmetric_of_hasFDerivAt_gradient
      ((hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)) hg a b).trans
      (real_inner_comm _ _)
  -- The symmetry of `D³X` says that the Kulkarni–Nomizu product of `Hess f` with `⟪·, ·⟫` is zero.
  have hK : LinearMap.BilinForm.kulkarniNomizu
      ((innerₗ E).comp (fderiv ℝ (∇ f) x : E →ₗ[ℝ] E)) (innerₗ E) = 0 := by
    ext z w v u
    have h1 := congr(⟪$(hDX.isSymmSndFDerivAt (by simp) z w) u, v⟫)
    rw [hD3, hD3] at h1
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at h1
    simp only [LinearMap.BilinForm.kulkarniNomizu_apply, LinearMap.comp_apply, coe_coe,
      innerₗ_apply_apply, LinearMap.zero_apply]
    linear_combination (norm := (simp only [real_inner_comm]; ring)) h1 - ⟪u, v⟫ * hG z w
  have hB := (LinearMap.BilinForm.kulkarniNomizu_innerₗ_eq_zero_iff hn).1 hK
  exact ContinuousLinearMap.ext fun a ↦ ext_inner_right ℝ fun b ↦ by
    simpa using congr($hB a b)

/-! ### Classification -/

/-- If the symmetric part of `DX` is `f • id` on a connected open set `U`, in dimension at
least `3`, then on `U` the field `X` is the sum of `x ↦ 2 ⟪b, x⟫ x - ‖x‖² b` for a vector `b` and
an affine map `x ↦ B x + a`. -/
private theorem exists_eq_quadratic_add (hn : 3 ≤ finrank ℝ E) {f : E → ℝ}
    (hX : ContDiffOn ℝ 3 X U) (hU : IsOpen U) (hU' : IsPreconnected U)
    (h : ∀ x ∈ U, ∀ u v, ⟪fderiv ℝ X x u, v⟫ + ⟪u, fderiv ℝ X x v⟫ = 2 * f x * ⟪u, v⟫) :
    ∃ (a b : E) (B : E →L[ℝ] E),
      ∀ x ∈ U, X x = (2 * ⟪b, x⟫) • x - ‖x‖ ^ 2 • b + B x + a := by
  have hev : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, ∀ u v,
      ⟪fderiv ℝ X y u, v⟫ + ⟪u, fderiv ℝ X y v⟫ = 2 * f y * ⟪u, v⟫ := fun x hx ↦
    (hU.eventually_mem hx).mono h
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hf : ContDiffOn ℝ 2 f U := fun x hx ↦
    (contDiffAt_of_inner_fderiv_add (hX.contDiffAt (hU.mem_nhds hx)) (by norm_num)
      (hev x hx)).contDiffWithinAt
  -- The gradient of `f` is a constant vector `2 b`.
  obtain ⟨g, hg⟩ := hU.exists_is_const_of_fderiv_eq_zero hU'
    ((hf.gradient_of_isOpen hU (m := 1) (by norm_num)).differentiableOn one_ne_zero) fun x hx ↦
      fderiv_gradient_eq_zero_of_inner_fderiv_add hn (hX.contDiffAt (hU.mem_nhds hx)) (hev x hx)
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
        ((hX.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num)) (hev x hx),
      fderiv_fderiv_apply_eq_of_inner_fderiv_add (hP.contDiffAt.of_le (by norm_num))
        (.of_forall (inner_fderiv_quadratic_add b)), hg x hx, hgb.gradient]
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
  -- The conformal factor is `f = ⟪DX e, e⟫` for a unit vector `e`.
  let f : E → ℝ := fun x ↦ ⟪fderiv ℝ X x e, e⟫
  have hfX : ∀ x ∈ U, ∀ u v,
      ⟪fderiv ℝ X x u, v⟫ + ⟪u, fderiv ℝ X x v⟫ = 2 * f x * ⟪u, v⟫ := fun x hx ↦ by
    obtain ⟨c, hc⟩ := conformalKillingOperator_eq_zero_iff.mp (hL x hx)
    have : c = f x := by
      have := hc e e
      rw [real_inner_self_eq_norm_sq, he, real_inner_comm (fderiv ℝ X x e) e] at this
      linarith
    exact this ▸ hc
  obtain ⟨a, b, B, hB⟩ := exists_eq_quadratic_add hn hX hU hU' hfX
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
    -- Along the line `t ↦ t • v` the field is a quadratic polynomial in `t`.
    let q : ℕ → E
      | 0 => a
      | 1 => A v + c • v
      | _ => (2 * ⟪b, v⟫) • v - ‖v‖ ^ 2 • b
    have hq := eq_zero_of_tendsto_sum_pow_smul (n := 3) (a := q)
      IsOrderBornology.atTop_le_cobounded ((h.comp hv').congr fun t ↦ by
        simp only [Function.comp_apply, map_smul, real_inner_smul_right, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs, Finset.sum_range_succ, Finset.sum_range_zero, q]
        module)
    exact ⟨hq 0 (by norm_num), hq 1 (by norm_num), hq 2 (by norm_num)⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hb : b = 0 := by
    by_contra hb
    have h0 := (key b hb).2.2
    rw [real_inner_self_eq_norm_sq, ← sub_smul, smul_eq_zero, or_iff_left hb] at h0
    have hpos : 0 < ‖b‖ ^ 2 := by positivity
    linarith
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
  zero_mem' := ⟨contDiff_const, conformalKillingOperator_zero⟩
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
  have hskew {A : E →L[ℝ] E} : A ∈ skewAdjoint.submodule ℝ (E →L[ℝ] E) ↔ adjoint A = -A := by
    -- The analogue of Mathlib's `selfAdjoint.toAddSubgroup_submodule`.
    have h : (skewAdjoint.submodule ℝ (E →L[ℝ] E)).toAddSubgroup = skewAdjoint (E →L[ℝ] E) := rfl
    rw [← Submodule.mem_toAddSubgroup, h, skewAdjoint.mem_iff, star_eq_adjoint]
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
  -- `n + (n.choose 2 + (1 + n)) = (n + 1) (n + 2) / 2`
  refine (Nat.div_eq_of_eq_mul_left two_pos ?_).symm
  have h2 : n.choose 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel] at h2
    linear_combination -h2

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
    simp only [Complex.inner, one_mul, Complex.conj_re, map_one, mul_one, Complex.one_re,
      Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.conj_im, mul_neg,
      sub_neg_eq_add, zero_add, mul_zero, Complex.conj_I, Complex.neg_re,
      zero_sub, neg_neg] at h1 h2 h3
    apply Complex.ext
    · simp only [smul_eq_mul, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
        zero_sub]
      linarith
    · simp only [smul_eq_mul, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
        zero_add]
      linarith
  · intro h
    refine ⟨(L 1).re, fun u v ↦ ?_⟩
    rw [hL u, hL v, h]
    simp only [Complex.real_smul, smul_eq_mul, Complex.inner, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.conj_re, Complex.ofReal_im, Complex.conj_im, zero_mul, neg_zero,
      sub_zero, Complex.neg_re, Complex.I_re, Complex.I_im, one_mul, sub_neg_eq_add, zero_add,
      Complex.mul_im, Complex.add_im, add_zero, Complex.neg_im, zero_sub]
    ring

end TauCeti
