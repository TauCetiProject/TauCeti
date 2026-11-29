/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.Linearization

/-!
# Tangential Cauchy–Riemann linearization

In a holomorphic source coordinate, the half-normalized linearization on an
infinitesimal reparametrization is the differential applied to the conjugate
Wirtinger derivative of the source field. The identity and the commutation
with the complex structures hold at critical points as well.

See Wendl, *Automatic transversality and orbifolds of punctured holomorphic
curves in dimension four*, Lemma 3.8, for the unhalved convention.
-/

public noncomputable section

open ContinuousLinearMap Filter
open scoped ContDiff Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Linearizing on the direction `du · a` gives `du` applied to the conjugate Wirtinger
derivative of `a` in a holomorphic source coordinate. The differential is allowed to vanish. -/
theorem normalizedCauchyRiemannLinearization_fderiv_apply
    {J : V → V →L[ℝ] V} {u : ℂ → V} {x : ℂ} {a : ℂ → ℂ}
    (hu : ContDiffAt ℝ 2 u x) (ha : DifferentiableAt ℝ a x)
    (hJ : DifferentiableAt ℝ J (u x))
    (hhol : ∀ᶠ y in 𝓝 x, cauchyRiemannOperator (lsmul ℝ ℂ Complex.I) J u y = 0)
    (v : ℂ) :
    normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) J u
      (fun y ↦ fderiv ℝ u y (a y)) x v =
      fderiv ℝ u x (conjWirtingerDeriv a x v) := by
  have h_intertwine := fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hhol.self_of_nhds
  rw [normalizedCauchyRiemannLinearization_apply,
    cauchyRiemannLinearization_fderiv_apply _ _ _ _ _ _ hu ha hJ hhol, ← h_intertwine,
    ← map_smul, conjWirtingerDeriv_apply]
  apply congrArg (fderiv ℝ u x)
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.coe_smul]
  simp only [map_sub, lsmul_apply, ← mul_smul, Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add]
  rw [add_comm]

/-- The normalized linearization commutes with the complex structures on a
direction of the form `du · a`, including when `du` vanishes at the point. -/
theorem normalizedCauchyRiemannLinearization_fderiv_apply_complex
    {J : V → V →L[ℝ] V} {u : ℂ → V} {x : ℂ} {a : ℂ → ℂ}
    (hu : ContDiffAt ℝ 2 u x) (ha : DifferentiableAt ℝ a x)
    (hJ : DifferentiableAt ℝ J (u x))
    (hhol : ∀ᶠ y in 𝓝 x, cauchyRiemannOperator (lsmul ℝ ℂ Complex.I) J u y = 0)
    (v : ℂ) :
    normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) J u
        (fun y ↦ J (u y) (fderiv ℝ u y (a y))) x v =
      J (u x) (normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) J u
        (fun y ↦ fderiv ℝ u y (a y)) x v) := by
  have h_eq : (fun y ↦ J (u y) (fderiv ℝ u y (a y))) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ u y ((Complex.I • a) y)) := by
    filter_upwards [hhol] with y hy
    exact (fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hy (a y)).symm
  have h_Ia : DifferentiableAt ℝ (Complex.I • a) x :=
    (lsmul ℝ ℂ Complex.I).differentiableAt.comp x ha
  rw [h_eq.normalizedCauchyRiemannLinearization_eq,
    normalizedCauchyRiemannLinearization_fderiv_apply hu h_Ia hJ hhol,
    normalizedCauchyRiemannLinearization_fderiv_apply hu ha hJ hhol,
    conjWirtingerDeriv_const_smul, smul_apply]
  exact fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hhol.self_of_nhds _

/-- Given the commutator formula for a zeroth-order complex-antilinear term,
that term annihilates the image of the differential. Testing the commutator
on a constant source vector field suffices. -/
theorem zeroOrder_eq_zero_on_fderiv_of_normalizedCauchyRiemannLinearization
    {J : V → V →L[ℝ] V} {u : ℂ → V} {x : ℂ}
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J (u x))
    (hhol : ∀ᶠ y in 𝓝 x, cauchyRiemannOperator (lsmul ℝ ℂ Complex.I) J u y = 0)
    (hJ_sq : ∀ w, J (u x) (J (u x) w) = -w)
    (A : V → ℂ → V)
    (hA : ∀ ξ : ℂ → V, DifferentiableAt ℝ ξ x → ∀ v : ℂ,
      normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) J u
          (fun y ↦ J (u y) (ξ y)) x v -
        J (u x) (normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) J u ξ x v) =
          (-2 : ℝ) • J (u x) (A (ξ x) v))
    (a v : ℂ) : A (fderiv ℝ u x a) v = 0 := by
  have hdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_test := hA (fun y ↦ fderiv ℝ u y a) (hdu.clm_apply (differentiableAt_const a)) v
  rw [normalizedCauchyRiemannLinearization_fderiv_apply_complex (a := fun _ ↦ a)
    hu (differentiableAt_const a) hJ hhol v, sub_self] at h_test
  have h_apply := congrArg (J (u x)) h_test
  rw [map_zero, map_smul, hJ_sq, smul_neg, ← neg_smul, neg_neg] at h_apply
  exact (smul_eq_zero.mp h_apply.symm).resolve_left (by norm_num)

end TauCeti
