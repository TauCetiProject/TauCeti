/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.FDeriv.Extend
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Ellipticity.BilinearForm
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Hopf's boundary-point lemma

The weak maximum principles of `TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple`
and `TauCeti.Analysis.InnerProductSpace.Laplacian.LowerOrderMaximumPrinciple` bound a subsolution
on a compact set by its frontier values; with a zeroth-order term `c ≥ 0`, by a nonnegative upper
bound of its frontier values.  This file proves the complementary *local* statement at a
point where such a bound is attained: **Hopf's boundary-point lemma**, for the operator
`-Δ - b·∇ + c` with bounded drift `b` and bounded nonnegative zeroth-order coefficient `c`, and in
particular for the Laplacian.

Let `B = ball y R` be a ball, let `e` be a unit vector, and let `x₀ = y + R • e` be the point
where the outward ray in direction `e` meets the sphere `∂B`. If `u` is twice continuously
differentiable on `B` and differentiable at `x₀`, satisfies
`c u ≤ Δ u + ⟪b, ∇u⟫` on `B` with `‖b‖ ≤ β` and `0 ≤ c ≤ γ`, is nonnegative at `x₀`, and stays
strictly below the value `u x₀` inside `B`, then `u` leaves
`x₀` in the direction `e` at a strictly positive rate `0 < fderiv ℝ u x₀ e`.  The sign condition
`0 ≤ u x₀` is the usual one for a zeroth-order term; for the Laplacian (`b = 0`, `c = 0`) it is
removed by subtracting a constant, and the classical form of the lemma, in which `u x₀` is a strict
maximum over the whole closed ball, follows as a corollary.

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
* `TauCeti.fderiv_pos_of_laplacian_nonneg_of_lt_closedBall`: the classical form of the lemma, in
  which the value at the boundary point is a strict maximum over the closed ball.
* `TauCeti.fderiv_neg_of_laplacian_nonpos_of_gt_ball`: the minimum form.
* `TauCeti.fderiv_neg_of_laplacian_nonpos_of_gt_closedBall`: the superharmonic mirror image, for
  a strict minimum.
* `TauCeti.fderiv_pos_of_harmonicOnNhd_of_lt_closedBall`: the harmonic case of the lemma.
* `TauCeti.fderiv_neg_of_harmonicOnNhd_of_gt_closedBall`: the harmonic minimum form.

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
sphere `∂B`. Let the drift satisfy `‖b‖ ≤ β` and the zeroth-order coefficient `0 ≤ c ≤ γ` on `B`.
If `u` is twice continuously differentiable on `B` and continuous at `x₀` relative to `B`, is a
subsolution `c u ≤ Δ u + ⟪b, ∇u⟫` on `B`, is nonnegative at `x₀`, and stays strictly below the
value `u x₀` inside `B`, then `u` leaves `x₀` along the inward ray at a positive linear rate:
there are `κ > 0` and `δ > 0` with `κ t ≤ u x₀ - u (x₀ - t • e)` for `0 < t < δ`.

Nothing is assumed about `u` on the sphere `∂B` away from `x₀`, nor differentiability at `x₀`:
the barrier argument runs on the ball of radius `R / 2` about the midpoint of `y` and `x₀`, which
lies in `B` except for the point `x₀`. -/
theorem exists_pos_mul_le_sub_of_mul_le_laplacian_add_fderiv_of_lt_ball {u c : E → ℝ}
    {b : E → E} {y e : E} {R β γ : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hc : ∀ x ∈ ball y R, 0 ≤ c x) (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hsub : ∀ x ∈ ball y R, c x * u x ≤ Δ u x + fderiv ℝ u x (b x))
    (hnonneg : 0 ≤ u (y + R • e))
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
    ?_ (fun z hz ↦ by simpa using hlt _ (hball hz))
    (Or.inr (Or.inl ⟨fun z hz ↦ hc _ (hball hz), by simpa [x₀] using hnonneg⟩))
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

omit [FiniteDimensional ℝ E] in
private theorem fderiv_pos_of_exists_pos_mul_le_sub {u : E → ℝ} {x e : E}
    (hderiv : DifferentiableAt ℝ u x)
    (h : ∃ κ > 0, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, κ * t ≤ u x - u (x - t • e)) :
    0 < fderiv ℝ u x e := by
  obtain ⟨κ, hκ, δ, hδ, hray⟩ := h
  -- The linear rate `κ` bounds the outward derivative.
  have hg : HasDerivWithinAt (fun t : ℝ ↦ κ * t) κ (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul κ).hasDerivWithinAt
  exact hκ.trans_le (le_fderiv_of_le_sub (half_pos hδ) hderiv hg (mul_zero κ)
    fun t ht ↦ hray t ⟨ht.1, ht.2.trans_lt (half_lt_self hδ)⟩)

/-- **Hopf's boundary-point lemma for `-Δ - b·∇ + c`.** Let `B = ball y R` be a ball in a
finite-dimensional real inner product space, let `e` be a unit vector, and let `x₀ = y + R • e` be
the point where the outward ray in direction `e` meets the sphere `∂B`. Let the drift satisfy
`‖b‖ ≤ β` and the zeroth-order coefficient `0 ≤ c ≤ γ` on `B`. If `u` is twice continuously
differentiable on `B` and differentiable at `x₀`, is a subsolution `c u ≤ Δ u + ⟪b, ∇u⟫` on `B`,
is nonnegative at `x₀`, and stays strictly below the value `u x₀` inside `B`, then `u` leaves `x₀`
in the direction `e` at a strictly positive rate: `0 < fderiv ℝ u x₀ e`.

The sign condition `0 ≤ u x₀` is needed only because of `c`; for `c = 0` it can be arranged by
subtracting the constant `u x₀`, as in
`TauCeti.fderiv_pos_of_laplacian_nonneg_of_lt_ball`. -/
theorem fderiv_pos_of_mul_le_laplacian_add_fderiv_of_lt_ball {u c : E → ℝ}
    {b : E → E} {y e : E} {R β γ : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hc : ∀ x ∈ ball y R, 0 ≤ c x) (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hsub : ∀ x ∈ ball y R, c x * u x ≤ Δ u x + fderiv ℝ u x (b x))
    (hnonneg : 0 ≤ u (y + R • e))
    (hlt : ∀ x ∈ ball y R, u x < u (y + R • e)) :
    0 < fderiv ℝ u (y + R • e) e :=
  fderiv_pos_of_exists_pos_mul_le_sub hderiv
    (exists_pos_mul_le_sub_of_mul_le_laplacian_add_fderiv_of_lt_ball hR he
      hderiv.continuousAt.continuousWithinAt huinterior hc hcγ hb hsub hnonneg hlt)

/-- **Hopf's boundary-point lemma for `-Δ - b·∇ + c`, minimum form.** The mirror image of
`TauCeti.fderiv_pos_of_mul_le_laplacian_add_fderiv_of_lt_ball` for supersolutions
`Δ u + ⟪b, ∇u⟫ ≤ c u`. If `u` is nonpositive at `x₀ = y + R • e` and strictly above `u x₀`
in the ball, the outward derivative at `x₀` is negative. -/
theorem fderiv_neg_of_laplacian_add_fderiv_le_mul_of_gt_ball {u c : E → ℝ}
    {b : E → E} {y e : E} {R β γ : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hc : ∀ x ∈ ball y R, 0 ≤ c x) (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hsuper : ∀ x ∈ ball y R, Δ u x + fderiv ℝ u x (b x) ≤ c x * u x)
    (hnonpos : u (y + R • e) ≤ 0)
    (hgt : ∀ x ∈ ball y R, u (y + R • e) < u x) :
    fderiv ℝ u (y + R • e) e < 0 := by
  have h := fderiv_pos_of_mul_le_laplacian_add_fderiv_of_lt_ball (u := -u) hR he
    (fun x hx ↦ (huinterior x hx).neg) hderiv.neg hc hcγ hb
    (fun x hx ↦ by
      rw [congrFun laplacian_neg x, fderiv_neg]
      simp only [Pi.neg_apply, neg_apply, mul_neg]
      linarith [hsuper x hx])
    (neg_nonneg.mpr hnonpos) (fun x hx ↦ neg_lt_neg (hgt x hx))
  rw [fderiv_neg] at h
  exact neg_pos.mp h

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
  -- Apply the general lemma, with `b = 0` and `c = 0`, to `u - u x₀`, which vanishes at `x₀`.
  have h := exists_pos_mul_le_sub_of_mul_le_laplacian_add_fderiv_of_lt_ball
    (u := fun x ↦ u x - u (y + R • e)) (c := 0) (b := 0) (β := 0) (γ := 0) hR he
    (hcont.sub continuousWithinAt_const) (fun x hx ↦ (huinterior x hx).sub contDiffAt_const)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun x hx ↦ by
      have h1 : Δ (fun z ↦ u z - u (y + R • e)) x = Δ u x - Δ (fun _ : E ↦ u (y + R • e)) x :=
        (huinterior x hx).laplacian_sub contDiffAt_const
      simpa [h1] using hlap x hx)
    (by simp) (fun x hx ↦ sub_lt_sub_right (hlt x hx) _)
  simpa only [sub_sub_sub_cancel_right] using h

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

omit [FiniteDimensional ℝ E] in
private theorem pos_of_tendsto_fderiv_of_exists_pos_mul_le_sub {u : E → ℝ} {y e : E} {R d : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1) (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (hu : ∀ x ∈ ball y R, DifferentiableAt ℝ u x)
    (hd : Tendsto (fun t : ℝ ↦ fderiv ℝ u (y + R • e - t • e) e) (𝓝[>] 0) (𝓝 d))
    (h : ∃ κ > 0, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, κ * t ≤ u (y + R • e) - u (y + R • e - t • e)) :
    0 < d := by
  obtain ⟨κ, hκ, δ, hδ, hray⟩ := h
  set x₀ := y + R • e with hx₀
  let f := fun t : ℝ ↦ u (x₀ - t • e)
  have hball : MapsTo (fun t : ℝ ↦ x₀ - t • e) (Ioo 0 R) (ball y R) := by
    intro t ht
    rw [mem_ball, dist_eq_norm, show x₀ - t • e - y = (R - t) • e by
      rw [sub_smul, hx₀]; abel]
    simp [norm_smul, he, abs_of_pos (sub_pos.mpr ht.2), ht.1]
  have hf (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt f (-fderiv ℝ u (x₀ - t • e) e) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ - s • e) (-e) t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_sub x₀
    have h' := (hu _ (hball ht)).hasFDerivAt.comp_hasDerivAt t hline
    rwa [map_neg] at h'
  -- The limiting outward derivative gives the negative right derivative of the ray.
  have hf0 : HasDerivWithinAt f (-d) (Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt)
      (hcont.comp_of_eq (by fun_prop) hball (by simp)) (Ioo_mem_nhdsGT hR)
      (hd.neg.congr' (by filter_upwards [Ioo_mem_nhdsGT hR] with t ht using (hf t ht).deriv.symm))
  have hmin : IsLocalMinOn (fun t ↦ u x₀ - f t - κ * t) (Ici 0) 0 := by
    filter_upwards [Ico_mem_nhdsGE hδ] with t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact le_rfl
    · simpa [f, sub_nonneg] using hray t ⟨ht0, ht.2⟩
  have hg : HasDerivWithinAt (fun t : ℝ ↦ κ * t) κ (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul κ).hasDerivWithinAt
  have := hmin.hasDerivWithinAt_Ici_nonneg ((hf0.const_sub (u x₀)).sub hg)
  linarith

/-- **Hopf's boundary-point lemma for `-Δ - b·∇ + c`, normal-derivative form.** Under the
hypotheses of `TauCeti.exists_pos_mul_le_sub_of_mul_le_laplacian_add_fderiv_of_lt_ball`, any
limit of the outward derivatives along the inward ray is strictly positive. -/
theorem pos_of_tendsto_fderiv_of_mul_le_laplacian_add_fderiv_of_lt_ball {u c : E → ℝ}
    {b : E → E} {y e : E} {R d β γ : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hc : ∀ x ∈ ball y R, 0 ≤ c x) (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hsub : ∀ x ∈ ball y R, c x * u x ≤ Δ u x + fderiv ℝ u x (b x))
    (hnonneg : 0 ≤ u (y + R • e))
    (hlt : ∀ x ∈ ball y R, u x < u (y + R • e))
    (hd : Tendsto (fun t : ℝ ↦ fderiv ℝ u (y + R • e - t • e) e) (𝓝[>] 0) (𝓝 d)) :
    0 < d :=
  pos_of_tendsto_fderiv_of_exists_pos_mul_le_sub hR he hcont
    (fun x hx ↦ (huinterior x hx).differentiableAt (by norm_num)) hd
    (exists_pos_mul_le_sub_of_mul_le_laplacian_add_fderiv_of_lt_ball hR he hcont huinterior
      hc hcγ hb hsub hnonneg hlt)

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
  pos_of_tendsto_fderiv_of_exists_pos_mul_le_sub hR he hcont
    (fun x hx ↦ (huinterior x hx).differentiableAt (by norm_num)) hd
    (exists_pos_mul_le_sub_of_laplacian_nonneg_of_lt_ball hR he hcont huinterior hlap hlt)

/-- **Hopf's boundary-point lemma, classical form.** The statement usually quoted, in which `u`
stays strictly below `u x₀` at every other point of the closed ball. -/
theorem fderiv_pos_of_laplacian_nonneg_of_lt_closedBall {u : E → ℝ} {y : E} {R : ℝ} {e : E}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hlap : ∀ x ∈ ball y R, 0 ≤ Δ u x)
    (hmax : ∀ x ∈ closedBall y R, x ≠ y + R • e → u x < u (y + R • e)) :
    0 < fderiv ℝ u (y + R • e) e := by
  refine fderiv_pos_of_laplacian_nonneg_of_lt_ball hR he huinterior hderiv hlap
    (fun x hx ↦ hmax x (ball_subset_closedBall hx) ?_)
  rintro rfl
  simp [mem_ball, dist_eq_norm, norm_smul, he, abs_of_pos hR] at hx

/-- **Hopf's boundary-point lemma, minimum form.** If `u` is twice continuously differentiable
and superharmonic on the ball, differentiable at `x₀`, and strictly above `u x₀` inside the ball,
its outward derivative at `x₀` is negative. -/
theorem fderiv_neg_of_laplacian_nonpos_of_gt_ball {u : E → ℝ} {y : E} {R : ℝ}
    {e : E} (hR : 0 < R) (he : ‖e‖ = 1)
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hlap : ∀ x ∈ ball y R, Δ u x ≤ 0)
    (hgt : ∀ x ∈ ball y R, u (y + R • e) < u x) :
    fderiv ℝ u (y + R • e) e < 0 := by
  have h := fderiv_pos_of_laplacian_nonneg_of_lt_ball (u := -u) hR he
    (fun x hx ↦ (huinterior x hx).neg) hderiv.neg
    (fun x hx ↦ by
      rw [congrFun laplacian_neg x, Pi.neg_apply]
      exact neg_nonneg.mpr (hlap x hx))
    (fun x hx ↦ neg_lt_neg (hgt x hx))
  rw [fderiv_neg] at h
  exact neg_pos.mp h

/-- **Hopf's boundary-point lemma, minimum form.** The mirror image of
`TauCeti.fderiv_pos_of_laplacian_nonneg_of_lt_closedBall` for superharmonic functions, with a
strict minimum at `x₀ = y + R • e` over the closed ball. -/
theorem fderiv_neg_of_laplacian_nonpos_of_gt_closedBall {u : E → ℝ} {y : E} {R : ℝ} {e : E}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hlap : ∀ x ∈ ball y R, Δ u x ≤ 0)
    (hmin : ∀ x ∈ closedBall y R, x ≠ y + R • e → u (y + R • e) < u x) :
    fderiv ℝ u (y + R • e) e < 0 := by
  refine fderiv_neg_of_laplacian_nonpos_of_gt_ball hR he huinterior hderiv hlap
    (fun x hx ↦ hmin x (ball_subset_closedBall hx) ?_)
  rintro rfl
  simp [mem_ball, dist_eq_norm, norm_smul, he, abs_of_pos hR] at hx

/-- **Hopf's boundary-point lemma for harmonic functions.** A harmonic function on the ball whose
value at the boundary point `x₀ = y + R • e` is a strict maximum over `closedBall y R` has
strictly positive outgoing derivative there. This is the form of the lemma used to prove the
strong maximum principle and boundary-point regularity. -/
theorem fderiv_pos_of_harmonicOnNhd_of_lt_closedBall {u : E → ℝ} {y : E} {R : ℝ} {e : E}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hharm : HarmonicOnNhd u (ball y R))
    (hmax : ∀ x ∈ closedBall y R, x ≠ y + R • e → u x < u (y + R • e)) :
    0 < fderiv ℝ u (y + R • e) e :=
  fderiv_pos_of_laplacian_nonneg_of_lt_closedBall hR he
    (fun x hx ↦ (hharm x hx).1) hderiv
    (fun x hx ↦ le_of_eq ((hharm x hx).2.eq_of_nhds).symm) hmax

/-- **Hopf's boundary-point lemma for harmonic functions, minimum form.** A harmonic function on
the ball whose value at the boundary point `x₀ = y + R • e` is a strict minimum on `closedBall y R`
has a strictly negative outgoing derivative there. -/
theorem fderiv_neg_of_harmonicOnNhd_of_gt_closedBall {u : E → ℝ} {y : E} {R : ℝ} {e : E}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hharm : HarmonicOnNhd u (ball y R))
    (hmin : ∀ x ∈ closedBall y R, x ≠ y + R • e → u (y + R • e) < u x) :
    fderiv ℝ u (y + R • e) e < 0 :=
  fderiv_neg_of_laplacian_nonpos_of_gt_closedBall hR he
    (fun x hx ↦ (hharm x hx).1) hderiv
    (fun x hx ↦ le_of_eq (hharm x hx).2.eq_of_nhds) hmin

end TauCeti

end

end
