/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Ellipticity.BilinearForm
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Hopf's boundary-point lemma

The weak maximum principles of `TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple`
and `TauCeti.Analysis.InnerProductSpace.Laplacian.LowerOrderMaximumPrinciple` bound a subsolution
on a compact set by its frontier values; with a zeroth-order term `c ≥ 0`, by a nonnegative upper
bound of its frontier values.  This file proves the complementary *local* statement at a
point where such a bound is attained: **Hopf's boundary-point lemma**, for the operator
`-Δ - b·∇ + c` with bounded drift `b` and zeroth-order coefficient `c` bounded above, and in
particular for the Laplacian.

Let `B = ball y R` be a ball, let `e` be a unit vector, and let `x₀ = y + R • e` be the point
where the outward ray in direction `e` meets the sphere `∂B`. If `u` is twice continuously
differentiable on `B` and differentiable at `x₀`, satisfies
`c u ≤ Δ u + ⟪b, ∇u⟫` on `B` with `‖b‖ ≤ β` and `c ≤ γ`, and stays strictly below the value `u x₀`
inside `B`, then `u` leaves `x₀` in the direction `e` at a strictly positive rate
`0 < fderiv ℝ u x₀ e`, under one of three sign conditions: `c = 0` on `B`, or `c ≥ 0` on `B` and
`0 ≤ u x₀`, or `u x₀ = 0`.  The Laplacian (`b = 0`, `c = 0`) is the first case.

In orthonormal coordinates the Laplacian is the non-divergence operator with identity matrix.
The difference-quotient bound thus follows from the matrix Hopf lemma in
`TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma`. It requires only continuity at `x₀` relative
to the ball. If the outward derivatives along the inward ray converge, their limit gives the
one-sided derivative up to sign, so the same linear bound forces this limit to be positive.

## Main declarations

* `TauCeti.exists_pos_mul_le_sub_of_mul_le_laplacian_add_fderiv_of_lt_ball`: **Hopf's
  boundary-point lemma** for `-Δ - b·∇ + c` in difference-quotient form: `u` leaves `x₀` along the
  inward ray at a positive linear rate, with no differentiability at `x₀` and no bound on the
  sphere away from `x₀`.
* `TauCeti.pos_of_tendsto_fderiv_of_mul_le_laplacian_add_fderiv_of_lt_ball`: the
  normal-derivative form for the same operator.
* `TauCeti.fderiv_pos_of_mul_le_laplacian_add_fderiv_of_lt_ball`: **Hopf's
  boundary-point lemma** for `-Δ - b·∇ + c`.
* `TauCeti.fderiv_neg_of_laplacian_add_fderiv_le_mul_of_gt_ball`: its minimum form,
  for supersolutions.
* `TauCeti.exists_pos_mul_le_sub_of_laplacian_nonneg_of_lt_ball`: the
  difference-quotient form for subharmonic functions.
* `TauCeti.fderiv_pos_of_laplacian_nonneg_of_lt_ball`: Hopf's lemma for subharmonic
  functions with a strict bound inside the ball.
* `TauCeti.pos_of_tendsto_fderiv_of_laplacian_nonneg_of_lt_ball`: the
  normal-derivative form for subharmonic functions: a limit of the derivatives along the inward
  ray is positive.
* `TauCeti.fderiv_neg_of_laplacian_nonpos_of_gt_ball`: the minimum form.
* `TauCeti.exists_pos_mul_le_sub_of_laplacian_add_fderiv_le_mul_of_gt_ball` and
  `TauCeti.neg_of_tendsto_fderiv_of_laplacian_add_fderiv_le_mul_of_gt_ball`: the
  difference-quotient and normal-derivative forms for supersolutions.
* `TauCeti.exists_pos_mul_le_sub_of_laplacian_nonpos_of_gt_ball` and
  `TauCeti.neg_of_tendsto_fderiv_of_laplacian_nonpos_of_gt_ball`: the corresponding
  minimum forms for superharmonic functions.
* `TauCeti.pos_of_tendsto_fderiv_of_harmonicOnNhd_of_lt_ball` and
  `TauCeti.neg_of_tendsto_fderiv_of_harmonicOnNhd_of_gt_ball`: the normal-derivative
  forms for harmonic functions at a strict boundary maximum or minimum.
* `TauCeti.fderiv_pos_of_harmonicOnNhd_of_lt_ball`: the harmonic case of the lemma.
* `TauCeti.fderiv_neg_of_harmonicOnNhd_of_gt_ball`: the harmonic minimum form.

## References

L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 6.4.2 (Hopf's lemma);
D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
Lemma 3.4.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace Laplacian Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Hopf's boundary-point lemma for `-Δ - b·∇ + c`, difference-quotient form.** Let
`B = ball y R` be a ball in a finite-dimensional real inner product space, let `e` be a unit
vector, and let `x₀ = y + R • e` be the point where the outward ray in direction `e` meets the
sphere `∂B`. Let the drift satisfy `‖b‖ ≤ β` and the zeroth-order coefficient `c ≤ γ` on `B`.
Let `u` be twice continuously differentiable on `B` and continuous at `x₀` relative to `B`, a
subsolution `c u ≤ Δ u + ⟪b, ∇u⟫` on `B`, and strictly below the value `u x₀` inside `B`. If `c = 0`
on `B`, or `c ≥ 0` on `B` and `0 ≤ u x₀`, or `u x₀ = 0`, then `u` leaves `x₀` along the inward ray
at a positive linear rate: there are `κ > 0` and `δ > 0` with `κ t ≤ u x₀ - u (x₀ - t • e)` for
`0 < t < δ`.

Nothing is assumed about `u` on the sphere `∂B` away from `x₀`, nor differentiability at `x₀`. -/
theorem exists_pos_mul_le_sub_of_mul_le_laplacian_add_fderiv_of_lt_ball {u c : E → ℝ}
    {b : E → E} {y e : E} {R β γ : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hsub : ∀ x ∈ ball y R, c x * u x ≤ Δ u x + fderiv ℝ u x (b x))
    (hsign : (∀ x ∈ ball y R, c x = 0) ∨
      ((∀ x ∈ ball y R, 0 ≤ c x) ∧ 0 ≤ u (y + R • e)) ∨ u (y + R • e) = 0)
    (hlt : ∀ x ∈ ball y R, u x < u (y + R • e)) :
    ∃ κ > 0, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, κ * t ≤ u (y + R • e) - u (y + R • e - t • e) := by
  let l := (stdOrthonormalBasis ℝ E).repr
  let x₀ := y + R • e
  have hx : l x₀ ∈ sphere (l y) R := by
    simp [x₀, norm_smul, he, abs_of_pos hR]
  have hball : MapsTo l.symm (ball (l y) R) (ball y R) := by
    intro z hz
    simpa [mem_ball, ← l.dist_map] using hz
  -- In these coordinates the identity matrix has ellipticity one and trace dim E.
  have h := PDE.exists_pos_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
    (a := fun _ ↦ 1) (b := fun z ↦ l (b (l.symm z))) (c := c ∘ l.symm) (u := u ∘ l.symm)
    (Λ := (Module.finrank ℝ E : ℝ)) (β := β) (γ := γ) hR hx one_pos
    (fun _ _ ξ ↦ by rw [one_mul, PDE.toQuadraticForm'_one])
    (fun _ _ ↦ by simp) (fun z hz ↦ by simpa using hb _ (hball hz))
    (fun z hz ↦ hcγ _ (hball hz))
    (fun z hz ↦ (huinterior _ (hball hz)).comp z l.symm.contDiff.contDiffAt)
    (hcont.comp_of_eq l.symm.continuous.continuousWithinAt hball (l.symm_apply_apply x₀))
    ?_ (fun z hz ↦ by simpa using hlt _ (hball hz)) ?_
  · have hn : R⁻¹ • (x₀ - y) = e := by simp [x₀, inv_smul_smul₀ hR.ne']
    simpa only [Function.comp_apply, map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply,
      hn] using h
  · intro z hz
    -- The diagonal Hessian sum is the Laplacian, and the drift transforms by the chain rule.
    have hΔ := laplacian_eq_sum_fderiv_fderiv_orthonormalBasis
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ) (u ∘ l.symm) z
    rw [laplacian_comp_linearIsometryEquiv_right] at hΔ
    have hd := (huinterior _ (hball hz)).differentiableAt (by norm_num)
    have hs := hsub _ (hball hz)
    rw [← Function.comp_apply (f := Δ u) (g := l.symm), hΔ] at hs
    simpa [Matrix.one_apply, EuclideanSpace.basisFun_apply,
      fderiv_comp z hd l.symm.differentiableAt, l.symm.fderiv] using hs
  · simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    exact hsign.imp (fun h z hz ↦ h _ (hball hz))
      (Or.imp_left (And.imp_left fun h z hz ↦ h _ (hball hz)))

/-- Let `u` be a twice continuously differentiable supersolution of `-Δ - b·∇ + c` on
the ball, with `‖b‖ ≤ β` and `c ≤ γ` there. Suppose `u` is continuous at the strict boundary
minimum `x₀ = y + R • e` relative to the ball. If `c = 0` on the ball, or `c ≥ 0` there and
`u x₀ ≤ 0`, or `u x₀ = 0`, then `u` increases at least linearly along the inward ray. -/
theorem exists_pos_mul_le_sub_of_laplacian_add_fderiv_le_mul_of_gt_ball {u c : E → ℝ}
    {b : E → E} {y e : E} {R β γ : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hsuper : ∀ x ∈ ball y R, Δ u x + fderiv ℝ u x (b x) ≤ c x * u x)
    (hsign : (∀ x ∈ ball y R, c x = 0) ∨
      ((∀ x ∈ ball y R, 0 ≤ c x) ∧ u (y + R • e) ≤ 0) ∨ u (y + R • e) = 0)
    (hgt : ∀ x ∈ ball y R, u (y + R • e) < u x) :
    ∃ κ > 0, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, κ * t ≤ u (y + R • e - t • e) - u (y + R • e) := by
  simpa only [Pi.neg_apply, neg_sub_neg] using
    exists_pos_mul_le_sub_of_mul_le_laplacian_add_fderiv_of_lt_ball (u := -u) hR he
      hcont.neg (fun x hx ↦ (huinterior x hx).neg) hcγ hb
      (fun x hx ↦ by
        rw [congrFun laplacian_neg x, fderiv_neg]
        simp only [Pi.neg_apply, neg_apply, mul_neg]
        linarith [hsuper x hx])
      (hsign.imp_right (Or.imp (And.imp_right neg_nonneg.mpr) neg_eq_zero.mpr))
      (fun x hx ↦ neg_lt_neg (hgt x hx))

/-- **Hopf's boundary-point lemma for `-Δ - b·∇ + c`.** Let `B = ball y R` be a ball in a
finite-dimensional real inner product space, let `e` be a unit vector, and let `x₀ = y + R • e` be
the point where the outward ray in direction `e` meets the sphere `∂B`. Let the drift satisfy
`‖b‖ ≤ β` and the zeroth-order coefficient `c ≤ γ` on `B`. Let `u` be twice continuously
differentiable on `B` and differentiable at `x₀`, a subsolution `c u ≤ Δ u + ⟪b, ∇u⟫` on `B`, and
strictly below the value `u x₀` inside `B`. If `c = 0` on `B`, or `c ≥ 0` on `B` and `0 ≤ u x₀`, or
`u x₀ = 0`, then `u` leaves `x₀` in the direction `e` at a strictly positive rate:
`0 < fderiv ℝ u x₀ e`. -/
theorem fderiv_pos_of_mul_le_laplacian_add_fderiv_of_lt_ball {u c : E → ℝ}
    {b : E → E} {y e : E} {R β γ : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hsub : ∀ x ∈ ball y R, c x * u x ≤ Δ u x + fderiv ℝ u x (b x))
    (hsign : (∀ x ∈ ball y R, c x = 0) ∨
      ((∀ x ∈ ball y R, 0 ≤ c x) ∧ 0 ≤ u (y + R • e)) ∨ u (y + R • e) = 0)
    (hlt : ∀ x ∈ ball y R, u x < u (y + R • e)) :
    0 < fderiv ℝ u (y + R • e) e :=
  fderiv_pos_of_exists_pos_mul_le_sub hderiv
    (exists_pos_mul_le_sub_of_mul_le_laplacian_add_fderiv_of_lt_ball hR he
      hderiv.continuousAt.continuousWithinAt huinterior hcγ hb hsub hsign hlt)

/-- **Hopf's boundary-point lemma for `-Δ - b·∇ + c`, minimum form.** The mirror image of
`TauCeti.fderiv_pos_of_mul_le_laplacian_add_fderiv_of_lt_ball` for supersolutions
`Δ u + ⟪b, ∇u⟫ ≤ c u`. If `u` is strictly above `u x₀` in the ball, with `x₀ = y + R • e`, and
`c = 0` there, or `c ≥ 0` there and `u x₀ ≤ 0`, or `u x₀ = 0`, then the outward derivative at `x₀`
is negative. -/
theorem fderiv_neg_of_laplacian_add_fderiv_le_mul_of_gt_ball {u c : E → ℝ}
    {b : E → E} {y e : E} {R β γ : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hsuper : ∀ x ∈ ball y R, Δ u x + fderiv ℝ u x (b x) ≤ c x * u x)
    (hsign : (∀ x ∈ ball y R, c x = 0) ∨
      ((∀ x ∈ ball y R, 0 ≤ c x) ∧ u (y + R • e) ≤ 0) ∨ u (y + R • e) = 0)
    (hgt : ∀ x ∈ ball y R, u (y + R • e) < u x) :
    fderiv ℝ u (y + R • e) e < 0 := by
  have h := exists_pos_mul_le_sub_of_laplacian_add_fderiv_le_mul_of_gt_ball hR he
    hderiv.continuousAt.continuousWithinAt huinterior hcγ hb hsuper hsign hgt
  have hp := fderiv_pos_of_exists_pos_mul_le_sub (u := -u) (e := e) hderiv.neg
    (by simpa only [Pi.neg_apply, neg_sub_neg] using h)
  rw [fderiv_neg] at hp
  exact neg_pos.mp hp

/-- **Hopf's boundary-point lemma, difference-quotient form.** Let `B = ball y R` be a ball in a
finite-dimensional real inner product space, let `e` be a unit vector, and let `x₀ = y + R • e` be
the point where the outward ray in direction `e` meets the sphere `∂B`. If `u` is twice
continuously differentiable and subharmonic (`0 ≤ Δ u`) on `B`, continuous at `x₀` relative to
`B`, and stays strictly below the value `u x₀` inside `B`, then `u` leaves `x₀` along the inward
ray at a positive linear rate: there are `κ > 0` and `δ > 0` with `κ t ≤ u x₀ - u (x₀ - t • e)`
for `0 < t < δ`. Nothing is assumed about `u` on `∂B` away from `x₀`, nor differentiability at
`x₀`. -/
theorem exists_pos_mul_le_sub_of_laplacian_nonneg_of_lt_ball {u : E → ℝ} {y : E} {R : ℝ} {e : E}
    (hR : 0 < R) (he : ‖e‖ = 1) (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hlap : ∀ x ∈ ball y R, 0 ≤ Δ u x)
    (hlt : ∀ x ∈ ball y R, u x < u (y + R • e)) :
    ∃ κ > 0, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, κ * t ≤ u (y + R • e) - u (y + R • e - t • e) := by
  exact exists_pos_mul_le_sub_of_mul_le_laplacian_add_fderiv_of_lt_ball
    (c := 0) (b := 0) (β := 0) (γ := 0) hR he hcont huinterior (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp) (fun x hx ↦ by simpa using hlap x hx) (.inl fun _ _ ↦ rfl) hlt

/-- A superharmonic function increases at least linearly along the inward ray
from a strict boundary minimum where it is continuous relative to the ball. -/
theorem exists_pos_mul_le_sub_of_laplacian_nonpos_of_gt_ball {u : E → ℝ} {y : E} {R : ℝ} {e : E}
    (hR : 0 < R) (he : ‖e‖ = 1) (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hlap : ∀ x ∈ ball y R, Δ u x ≤ 0)
    (hgt : ∀ x ∈ ball y R, u (y + R • e) < u x) :
    ∃ κ > 0, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, κ * t ≤ u (y + R • e - t • e) - u (y + R • e) :=
  exists_pos_mul_le_sub_of_laplacian_add_fderiv_le_mul_of_gt_ball
    (c := 0) (b := 0) (β := 0) (γ := 0) hR he hcont huinterior (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp) (fun x hx ↦ by simpa using hlap x hx) (.inl fun _ _ ↦ rfl) hgt

/-- **Hopf's boundary-point lemma.** Let `B = ball y R` be a ball in a finite-dimensional real
inner product space, let `e` be a unit vector, and let `x₀ = y + R • e` be the point where the
outward ray in direction `e` meets the sphere `∂B`. If `u` is twice continuously differentiable
and subharmonic on `B`, differentiable at `x₀`, and strictly below `u x₀` inside `B`, its outward
derivative at `x₀` is positive. -/
theorem fderiv_pos_of_laplacian_nonneg_of_lt_ball {u : E → ℝ} {y : E} {R : ℝ}
    {e : E} (hR : 0 < R) (he : ‖e‖ = 1)
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hlap : ∀ x ∈ ball y R, 0 ≤ Δ u x)
    (hlt : ∀ x ∈ ball y R, u x < u (y + R • e)) :
    0 < fderiv ℝ u (y + R • e) e :=
  fderiv_pos_of_exists_pos_mul_le_sub hderiv
    (exists_pos_mul_le_sub_of_laplacian_nonneg_of_lt_ball hR he
      hderiv.continuousAt.continuousWithinAt huinterior hlap hlt)

-- Restrict the interior regularity in Hopf's lemma to the inward radius.
omit [FiniteDimensional ℝ E] in
private theorem pos_of_tendsto_fderiv_of_ball {u : E → ℝ} {y e : E} {R d : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1) (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (hu : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hd : Tendsto (fun t : ℝ ↦ fderiv ℝ u (y + R • e - t • e) e) (𝓝[>] 0) (𝓝 d))
    (h : ∃ κ > 0, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, κ * t ≤ u (y + R • e) - u (y + R • e - t • e)) :
    0 < d := by
  set x₀ := y + R • e with hx₀
  have hball : MapsTo (fun t : ℝ ↦ x₀ - t • e) (Ioo 0 R) (ball y R) := by
    intro t ht
    rw [mem_ball, dist_eq_norm, show x₀ - t • e - y = (R - t) • e by
      rw [sub_smul, hx₀]; abel]
    simp [norm_smul, he, abs_of_pos (sub_pos.mpr ht.2), ht.1]
  exact pos_of_tendsto_fderiv_of_exists_pos_mul_le_sub (Ioo_mem_nhdsGT hR)
    (hcont.comp_of_eq (by fun_prop) hball (by simp))
    (fun _ ht ↦ (hu _ (hball ht)).differentiableAt (by norm_num)) hd h

/-- **Hopf's boundary-point lemma for `-Δ - b·∇ + c`, normal-derivative form.** Under the
hypotheses of `TauCeti.exists_pos_mul_le_sub_of_mul_le_laplacian_add_fderiv_of_lt_ball`, any
limit of the outward derivatives along the inward ray is strictly positive. -/
theorem pos_of_tendsto_fderiv_of_mul_le_laplacian_add_fderiv_of_lt_ball {u c : E → ℝ}
    {b : E → E} {y e : E} {R d β γ : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hsub : ∀ x ∈ ball y R, c x * u x ≤ Δ u x + fderiv ℝ u x (b x))
    (hsign : (∀ x ∈ ball y R, c x = 0) ∨
      ((∀ x ∈ ball y R, 0 ≤ c x) ∧ 0 ≤ u (y + R • e)) ∨ u (y + R • e) = 0)
    (hlt : ∀ x ∈ ball y R, u x < u (y + R • e))
    (hd : Tendsto (fun t : ℝ ↦ fderiv ℝ u (y + R • e - t • e) e) (𝓝[>] 0) (𝓝 d)) :
    0 < d :=
  pos_of_tendsto_fderiv_of_ball hR he hcont huinterior hd
    (exists_pos_mul_le_sub_of_mul_le_laplacian_add_fderiv_of_lt_ball hR he hcont huinterior
      hcγ hb hsub hsign hlt)

/-- Under the hypotheses of
`TauCeti.exists_pos_mul_le_sub_of_laplacian_add_fderiv_le_mul_of_gt_ball`, any limit of
the outward derivatives along the inward ray is strictly negative. -/
theorem neg_of_tendsto_fderiv_of_laplacian_add_fderiv_le_mul_of_gt_ball {u c : E → ℝ}
    {b : E → E} {y e : E} {R d β γ : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hsuper : ∀ x ∈ ball y R, Δ u x + fderiv ℝ u x (b x) ≤ c x * u x)
    (hsign : (∀ x ∈ ball y R, c x = 0) ∨
      ((∀ x ∈ ball y R, 0 ≤ c x) ∧ u (y + R • e) ≤ 0) ∨ u (y + R • e) = 0)
    (hgt : ∀ x ∈ ball y R, u (y + R • e) < u x)
    (hd : Tendsto (fun t : ℝ ↦ fderiv ℝ u (y + R • e - t • e) e) (𝓝[>] 0) (𝓝 d)) :
    d < 0 := by
  have h := exists_pos_mul_le_sub_of_laplacian_add_fderiv_le_mul_of_gt_ball hR he
    hcont huinterior hcγ hb hsuper hsign hgt
  apply neg_pos.mp
  exact pos_of_tendsto_fderiv_of_ball (u := -u) hR he hcont.neg
    (fun x hx ↦ (huinterior x hx).neg)
    (by simpa only [fderiv_neg, neg_apply] using hd.neg)
    (by simpa only [Pi.neg_apply, neg_sub_neg] using h)

/-- **Hopf's boundary-point lemma, normal-derivative form.** Under the hypotheses of
`TauCeti.exists_pos_mul_le_sub_of_laplacian_nonneg_of_lt_ball`, if the derivatives
`fderiv ℝ u (x₀ - t • e) e` at the points of the inward ray from `x₀ = y + R • e` tend to a limit
`d` as `t → 0⁺`, then `0 < d`. No differentiability of `u` at `x₀` is needed: this is the form of
the lemma for a normal derivative defined as a limit along the normal. -/
theorem pos_of_tendsto_fderiv_of_laplacian_nonneg_of_lt_ball {u : E → ℝ} {y : E} {R d : ℝ}
    {e : E} (hR : 0 < R) (he : ‖e‖ = 1) (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hlap : ∀ x ∈ ball y R, 0 ≤ Δ u x)
    (hlt : ∀ x ∈ ball y R, u x < u (y + R • e))
    (hd : Tendsto (fun t : ℝ ↦ fderiv ℝ u (y + R • e - t • e) e) (𝓝[>] 0) (𝓝 d)) :
    0 < d :=
  pos_of_tendsto_fderiv_of_ball hR he hcont huinterior hd
    (exists_pos_mul_le_sub_of_laplacian_nonneg_of_lt_ball hR he hcont huinterior hlap hlt)

/-- At a strict boundary minimum of a superharmonic function continuous there
relative to the ball, any limit of the outward derivatives along the inward ray is strictly
negative. -/
theorem neg_of_tendsto_fderiv_of_laplacian_nonpos_of_gt_ball {u : E → ℝ} {y : E} {R d : ℝ}
    {e : E} (hR : 0 < R) (he : ‖e‖ = 1) (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hlap : ∀ x ∈ ball y R, Δ u x ≤ 0)
    (hgt : ∀ x ∈ ball y R, u (y + R • e) < u x)
    (hd : Tendsto (fun t : ℝ ↦ fderiv ℝ u (y + R • e - t • e) e) (𝓝[>] 0) (𝓝 d)) :
    d < 0 :=
  neg_of_tendsto_fderiv_of_laplacian_add_fderiv_le_mul_of_gt_ball
    (c := 0) (b := 0) (β := 0) (γ := 0) hR he hcont huinterior (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp) (fun x hx ↦ by simpa using hlap x hx) (.inl fun _ _ ↦ rfl) hgt hd

/-- **Hopf's boundary-point lemma, minimum form.** If `u` is twice continuously differentiable
and superharmonic on the ball, differentiable at `x₀`, and strictly above `u x₀` inside the ball,
its outward derivative at `x₀` is negative. -/
theorem fderiv_neg_of_laplacian_nonpos_of_gt_ball {u : E → ℝ} {y : E} {R : ℝ}
    {e : E} (hR : 0 < R) (he : ‖e‖ = 1)
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hlap : ∀ x ∈ ball y R, Δ u x ≤ 0)
    (hgt : ∀ x ∈ ball y R, u (y + R • e) < u x) :
    fderiv ℝ u (y + R • e) e < 0 :=
  fderiv_neg_of_laplacian_add_fderiv_le_mul_of_gt_ball
    (c := 0) (b := 0) (β := 0) (γ := 0) hR he huinterior hderiv (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp) (fun x hx ↦ by simpa using hlap x hx) (.inl fun _ _ ↦ rfl) hgt

/-- At a strict boundary maximum of a harmonic function continuous at the boundary point
relative to the ball, any limit of the outward derivatives along the inward ray is positive. -/
theorem pos_of_tendsto_fderiv_of_harmonicOnNhd_of_lt_ball {u : E → ℝ} {y e : E} {R d : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1) (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (hharm : HarmonicOnNhd u (ball y R))
    (hmax : ∀ x ∈ ball y R, u x < u (y + R • e))
    (hd : Tendsto (fun t : ℝ ↦ fderiv ℝ u (y + R • e - t • e) e) (𝓝[>] 0) (𝓝 d)) :
    0 < d :=
  pos_of_tendsto_fderiv_of_laplacian_nonneg_of_lt_ball hR he hcont
    (fun x hx ↦ (hharm x hx).1) (fun x hx ↦ (hharm x hx).2.self_of_nhds.ge) hmax hd

/-- At a strict boundary minimum of a harmonic function continuous at the boundary point
relative to the ball, any limit of the outward derivatives along the inward ray is negative. -/
theorem neg_of_tendsto_fderiv_of_harmonicOnNhd_of_gt_ball {u : E → ℝ} {y e : E} {R d : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1) (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (hharm : HarmonicOnNhd u (ball y R))
    (hmin : ∀ x ∈ ball y R, u (y + R • e) < u x)
    (hd : Tendsto (fun t : ℝ ↦ fderiv ℝ u (y + R • e - t • e) e) (𝓝[>] 0) (𝓝 d)) :
    d < 0 :=
  neg_of_tendsto_fderiv_of_laplacian_nonpos_of_gt_ball hR he hcont
    (fun x hx ↦ (hharm x hx).1) (fun x hx ↦ (hharm x hx).2.self_of_nhds.le) hmin hd

/-- **Hopf's boundary-point lemma for harmonic functions.** Suppose `u` is harmonic on the ball
and differentiable at `x₀ = y + R • e`. If `u x₀` strictly exceeds all values inside the ball,
the outgoing derivative there is strictly positive. -/
theorem fderiv_pos_of_harmonicOnNhd_of_lt_ball {u : E → ℝ} {y : E} {R : ℝ} {e : E}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hharm : HarmonicOnNhd u (ball y R))
    (hmax : ∀ x ∈ ball y R, u x < u (y + R • e)) :
    0 < fderiv ℝ u (y + R • e) e :=
  fderiv_pos_of_laplacian_nonneg_of_lt_ball hR he
    (fun x hx ↦ (hharm x hx).1) hderiv
    (fun x hx ↦ le_of_eq ((hharm x hx).2.eq_of_nhds).symm) hmax

/-- **Hopf's boundary-point lemma for harmonic functions, minimum form.** Suppose `u` is harmonic
on the ball and differentiable at `x₀ = y + R • e`. If `u x₀` is strictly below all values inside
the ball, the outgoing derivative there is strictly negative. -/
theorem fderiv_neg_of_harmonicOnNhd_of_gt_ball {u : E → ℝ} {y : E} {R : ℝ} {e : E}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hharm : HarmonicOnNhd u (ball y R))
    (hmin : ∀ x ∈ ball y R, u (y + R • e) < u x) :
    fderiv ℝ u (y + R • e) e < 0 :=
  fderiv_neg_of_laplacian_nonpos_of_gt_ball hR he
    (fun x hx ↦ (hharm x hx).1) hderiv
    (fun x hx ↦ le_of_eq (hharm x hx).2.eq_of_nhds) hmin

end TauCeti

end

end
