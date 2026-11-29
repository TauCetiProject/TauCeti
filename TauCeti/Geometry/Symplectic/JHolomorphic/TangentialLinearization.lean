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

/-- The half-normalized Cauchy–Riemann linearization in coordinates, obtained
by applying the target complex structure and dividing the defect linearization
by two at a pseudoholomorphic map. -/
def normalizedCauchyRiemannLinearization {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V) (x : U) : U →L[ℝ] V :=
  (2⁻¹ : ℝ) • (J (u x)).comp (cauchyRiemannLinearization j J u ξ x)

/-- Pointwise evaluation of the half-normalized linearization. -/
theorem normalizedCauchyRiemannLinearization_apply
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V) (x v : U) :
    normalizedCauchyRiemannLinearization j J u ξ x v =
      (2⁻¹ : ℝ) • J (u x) (cauchyRiemannLinearization j J u ξ x v) := by
  rfl

/-- The half-normalized linearization differentiates the half-normalized
Cauchy–Riemann expression along a map family at a zero of the defect. -/
theorem fderiv_normalizedCauchyRiemannOperator_apply
    {P U : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u : P → U → V)
    (p : P) (x : U) (hu : ContDiffAt ℝ 2 (Function.uncurry u) (p, x))
    (hJ : DifferentiableAt ℝ J (u p x))
    (hJ_sq : ∀ᶠ y in 𝓝 (u p x), ∀ w, J y (J y w) = -w)
    (hhol : cauchyRiemannOperator j J (u p) x = 0) (h : P) (v : U) :
    fderiv ℝ (fun q ↦ (2⁻¹ : ℝ) •
      (fderiv ℝ (u q) x v + J (u q x) (fderiv ℝ (u q) x (j v)))) p h =
      normalizedCauchyRiemannLinearization j J (u p) (fun y ↦ fderiv ℝ (u · y) p h) x v := by
  have hu_p : DifferentiableAt ℝ (u · x) p := by
    exact (hu.differentiableAt (by norm_num)).comp p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p x).differentiableAt
  have hJ_p : DifferentiableAt ℝ (Function.uncurry fun _ : P ↦ J) (p, u p x) :=
    hJ.comp (p, u p x) differentiableAt_snd
  have h_defect := differentiableAt_cauchyRiemannOperator j (fun _ : P ↦ J) u p x hu hJ_p
  have h_defect_eval : DifferentiableAt ℝ (fun q ↦ cauchyRiemannOperator j J (u q) x v) p :=
    h_defect.clm_apply (differentiableAt_const v)
  have h_eq : (fun q ↦ (2⁻¹ : ℝ) •
      (fderiv ℝ (u q) x v + J (u q x) (fderiv ℝ (u q) x (j v)))) =ᶠ[𝓝 p]
      (fun q ↦ (2⁻¹ : ℝ) • J (u q x) (cauchyRiemannOperator j J (u q) x v)) := by
    filter_upwards [hu_p.continuousAt.eventually hJ_sq] with q hq
    simp only [cauchyRiemannOperator_apply, map_sub, hq, sub_neg_eq_add, add_comm]
  have h_eval :
      fderiv ℝ (fun q ↦ cauchyRiemannOperator j J (u q) x v) p h =
        fderiv ℝ (fun q ↦ cauchyRiemannOperator j J (u q) x) p h v := by
    rw [fderiv_clm_apply h_defect (differentiableAt_const v)]
    simp
  rw [h_eq.fderiv_eq, normalizedCauchyRiemannLinearization_apply]
  have h_Ju : DifferentiableAt ℝ (fun q ↦ J (u q x)) p := hJ.comp p hu_p
  have h_prod := (h_Ju.hasFDerivAt.clm_apply h_defect_eval.hasFDerivAt
    |>.const_smul (2⁻¹ : ℝ)).fderiv
  rw [Pi.smul_def] at h_prod
  rw [h_prod]
  simp only [smul_apply, comp_apply, hhol, zero_apply, map_zero, add_zero]
  rw [h_eval, fderiv_cauchyRiemannOperator_apply j (fun _ : P ↦ J) u p x hu hJ_p]
  simp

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
  rw [normalizedCauchyRiemannLinearization_apply,
    h_eq.cauchyRiemannLinearization_eq, ← normalizedCauchyRiemannLinearization_apply,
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
