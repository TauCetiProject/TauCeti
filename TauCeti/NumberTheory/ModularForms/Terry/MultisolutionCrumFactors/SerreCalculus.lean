/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/

module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Analysis.ODE.Complex.LinearSystem

/-!
# Serre calculus and local lifting

The changing-weight Serre calculus, finite operator API, companion system, local lift, and
covariance foundations for multisolution Crum factorization.

Roadmap: `TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in PR #5007.
Accepted-files packet SHA256:
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.
-/


open Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

namespace TauCeti

@[expose] public noncomputable section

namespace MultisolutionCrum
/-- The iterated Serre derivative, with the weight raised by two at each step. -/
def serreIterate (k : ℤ) : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, f => f
  | j + 1, f => Derivative.serreDerivative ((k : ℂ) + 2 * j) (serreIterate k j f)

@[simp]
theorem serreIterate_zero (k : ℤ) (f : ℍ → ℂ) : serreIterate k 0 f = f := rfl

@[simp]
theorem serreIterate_succ (k : ℤ) (j : ℕ) (f : ℍ → ℂ) :
    serreIterate k (j + 1) f =
      Derivative.serreDerivative ((k : ℂ) + 2 * j) (serreIterate k j f) := rfl

/-- Every changing-weight Serre iterate of a holomorphic function is holomorphic. -/
theorem serreIterate_mdifferentiable (k : ℤ) {f : ℍ → ℂ} (hf : MDiff f) :
    ∀ j, MDiff (serreIterate k j f) := by
  intro j
  induction j with
  | zero => simpa using hf
  | succ j ih =>
      simpa only [serreIterate_succ] using
        Derivative.serreDerivative_mdifferentiable ((k : ℂ) + 2 * j) ih

/-- Changing-weight Serre iteration is equivariant for the modular slash action, with the
weight increasing by two at every step. -/
theorem serreIterate_slash_equivariant (k : ℤ) {f : ℍ → ℂ} (hf : MDiff f)
    (γ : SL(2, ℤ)) :
    ∀ j : ℕ, serreIterate k j f ∣[k + 2 * (j : ℤ)] γ =
      serreIterate k j (f ∣[k] γ) := by
  intro j
  induction j with
  | zero => simp only [serreIterate_zero, Nat.cast_zero, mul_zero, add_zero]
  | succ j ih =>
      rw [serreIterate_succ, serreIterate_succ]
      have h := Derivative.serreDerivative_slash_equivariant
        (k := k + 2 * (j : ℤ)) (serreIterate_mdifferentiable k hf j) (γ := γ)
      have hk : ((k + 2 * (j : ℤ) : ℤ) : ℂ) = (k : ℂ) + 2 * (j : ℂ) := by
        push_cast
        rfl
      rw [hk] at h
      rw [show k + 2 * ((j + 1 : ℕ) : ℤ) = (k + 2 * (j : ℤ)) + 2 by push_cast; ring]
      exact h.trans (congrArg (Derivative.serreDerivative ((k : ℂ) + 2 * (j : ℂ))) ih)

/-- Pointwise normalized-derivative covariance only needs holomorphy at the transformed
point. -/
private theorem normalizedDerivOfComplex_slash_at {k : ℤ} {F : ℍ → ℂ}
    {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) {z : ℍ} (hF : MDiffAt F (g • z)) :
    Derivative.normalizedDerivOfComplex (F ∣[k] g) z =
      (g.val.det : ℂ)⁻¹ *
        (Derivative.normalizedDerivOfComplex F ∣[k + 2] g) z -
      (k : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
        (g 1 0 / denom g z) * (F ∣[k] g) z := by
  have hdet : g.det.val = g.val.det := Matrix.GeneralLinearGroup.val_det_apply g
  have hdetℂ : (g.val.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hσ (x) : σ g x = x := by grind [σ, ContinuousAlgEquiv.refl_apply]
  have hz := denom_ne_zero g z
  have h_smul : HasDerivAt (fun w ↦ ↑(g • ofComplex w) : ℂ → ℂ)
      ((g.val.det : ℂ) / denom g z ^ 2) ↑z :=
    (hasStrictDerivAt_smul hg z).hasDerivAt
  have h_F : HasDerivAt (F ∘ ofComplex)
      (deriv (F ∘ ofComplex) ↑(g • ofComplex (z : ℂ)))
      ↑(g • ofComplex (z : ℂ)) :=
    (ofComplex_apply z).symm ▸ (UpperHalfPlane.mdifferentiableAt_iff.mp hF).hasDerivAt
  have h_denom : HasDerivAt (fun w ↦ (denom g w) ^ (-k))
      (-k * (g 1 0 : ℂ) * (denom g z) ^ (-k - 1)) ↑z := by
    simpa using hasDerivAt_denom_zpow g (-k) z
  have hcomp : ((F ∣[k] g) ∘ ofComplex) =ᶠ[𝓝 ↑z]
      fun w ↦ (g.val.det : ℂ) ^ (k - 1) *
        ((F ∘ ofComplex) ↑(g • ofComplex w) * (denom g w) ^ (-k)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    grind [ofComplex_apply_of_im_pos, ofComplex_apply, ModularForm.slash_apply]
  simp only [Derivative.normalizedDerivOfComplex, ModularForm.slash_apply]
  rw [((((h_F.comp (z : ℂ) h_smul).mul h_denom).const_mul _).congr_of_eventuallyEq
    hcomp).deriv]
  simp only [hσ, hdet, abs_of_pos hg, ofComplex_apply, Function.comp_apply]
  rw [show k + 2 - 1 = (k - 1) + 2 by ring, show -(k + 2) = -k + -2 by ring,
    zpow_add₀ hdetℂ, zpow_add₀ hz, zpow_sub_one₀ hz]
  field

/-- Pointwise Serre covariance only needs holomorphy at the transformed point.  This is the
local form used on invariant regular domains. -/
theorem serreDerivative_slash_equivariant_at {k : ℤ} {F : ℍ → ℂ}
    {γ : SL(2, ℤ)} {z : ℍ} (hF : MDiffAt F (γ • z)) :
    (Derivative.serreDerivative k F ∣[k + 2] γ) z =
      Derivative.serreDerivative k (F ∣[k] γ) z := by
  have hdet : (γ : GL (Fin 2) ℝ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    simp
  have hD := normalizedDerivOfComplex_slash_at (k := k) (F := F)
    (g := (γ : GL (Fin 2) ℝ)) (by rw [hdet]; norm_num) hF
  rw [hdet] at hD
  have hD' : Derivative.normalizedDerivOfComplex (F ∣[k] γ) z =
      (Derivative.normalizedDerivOfComplex F ∣[k + 2] γ) z -
        (k : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
          (γ 1 0 / denom γ z) * (F ∣[k] γ) z := by
    simpa [ModularForm.SL_slash] using hD
  have hE2 := EisensteinSeries.E2_slash_action γ
  simp only [Derivative.serreDerivative_apply, ModularForm.SL_slash_apply]
  have hE2z := congrFun hE2 z
  simp only [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hE2z
  have hz := denom_ne_zero γ z
  have hEterm :
      (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 (γ • z) * F (γ • z) *
          (denom γ z ^ (-k) * denom γ z ^ (-2 : ℤ)) =
        (k : ℂ) * 12⁻¹ *
          (EisensteinSeries.E2 z -
            1 / (2 * riemannZeta 2) * EisensteinSeries.D2 γ z) *
          (F (γ • z) * denom γ z ^ (-k)) := by
    calc
      _ = (k : ℂ) * 12⁻¹ *
          (EisensteinSeries.E2 (γ • z) * denom γ z ^ (-2 : ℤ)) *
          (F (γ • z) * denom γ z ^ (-k)) := by ring
      _ = _ := by rw [hE2z]
  simp only [ModularForm.SL_slash_apply] at hD'
  have hDterm :
      Derivative.normalizedDerivOfComplex F (γ • z) *
          (denom γ z ^ (-k) * denom γ z ^ (-2 : ℤ)) =
        Derivative.normalizedDerivOfComplex (F ∣[k] γ) z +
          (k : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
            (γ 1 0 / denom γ z) * (F (γ • z) * denom γ z ^ (-k)) := by
    rw [← zpow_add₀ hz, show -k + -2 = -(k + 2) by ring]
    rw [hD']
    ring
  rw [show -(k + 2) = -k + -2 by ring, zpow_add₀ hz]
  rw [show (Derivative.normalizedDerivOfComplex F (γ • z) -
      (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 (γ • z) * F (γ • z)) *
        (denom γ z ^ (-k) * denom γ z ^ (-2 : ℤ)) =
      Derivative.normalizedDerivOfComplex F (γ • z) *
          (denom γ z ^ (-k) * denom γ z ^ (-2 : ℤ)) -
        ((k : ℂ) * 12⁻¹ * EisensteinSeries.E2 (γ • z) * F (γ • z) *
          (denom γ z ^ (-k) * denom γ z ^ (-2 : ℤ))) by ring,
    hDterm, hEterm]
  simp [EisensteinSeries.D2, riemannZeta_two]
  field

/-- Changing-weight iteration concatenates without a correction term. -/
theorem serreIterate_iterate (k : ℤ) (j l : ℕ) (f : ℍ → ℂ) :
    serreIterate (k + 2 * j) l (serreIterate k j f) = serreIterate k (j + l) f := by
  induction l with
  | zero => rfl
  | succ l ih =>
      rw [serreIterate_succ, ih, show j + (l + 1) = (j + l) + 1 by omega,
        serreIterate_succ]
      have hw : (((k + 2 * (j : ℤ) : ℤ) : ℂ) + 2 * (l : ℂ)) =
          (k : ℂ) + 2 * ((j + l : ℕ) : ℂ) := by
        push_cast
        ring
      rw [hw]

/-- The first changing-weight iterate obeys the graded Leibniz rule. -/
theorem serreIterate_one_mul (ka kb : ℤ) {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    serreIterate (ka + kb) 1 (f * g) =
      serreIterate ka 1 f * g + f * serreIterate kb 1 g := by
  simpa only [serreIterate_succ, serreIterate_zero, Nat.cast_zero, mul_zero, add_zero,
    Int.cast_add] using
    Derivative.serreDerivative_mul (ka : ℂ) (kb : ℂ) hf hg

@[simp]
theorem serreIterate_zero_fun (k : ℤ) : ∀ j, serreIterate k j (0 : ℍ → ℂ) = 0 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [serreIterate_succ, ih]
      ext z
      simp only [Derivative.serreDerivative_apply, Pi.zero_apply, mul_zero, sub_zero]
      have hzfun : (0 : ℍ → ℂ) = fun _ ↦ (0 : ℂ) := by ext; rfl
      rw [hzfun]
      exact congrFun (Derivative.normalizedDerivOfComplex_const (0 : ℂ)) z

/-- The normalized derivative only depends on the germ of a function at the evaluation point. -/
theorem normalizedDerivOfComplex_eq_of_eventuallyEq {F G : ℍ → ℂ} {z : ℍ}
    (hFG : F =ᶠ[𝓝 z] G) :
    Derivative.normalizedDerivOfComplex F z = Derivative.normalizedDerivOfComplex G z := by
  rw [Derivative.normalizedDerivOfComplex, Derivative.normalizedDerivOfComplex]
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  have hof : Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
    have hof' := (UpperHalfPlane.mdifferentiableAt_ofComplex z.im_pos).continuousAt
    have hof'' : Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ))
        (𝓝 (UpperHalfPlane.ofComplex (z : ℂ))) := hof'
    rw [UpperHalfPlane.ofComplex_apply] at hof''
    exact hof''
  exact hFG.comp_tendsto hof

/-- Restricting a complex-differentiable function to the upper half-plane converts its ordinary
derivative to the normalized derivative by the factor `(2πi)⁻¹`. -/
theorem normalizedDerivOfComplex_restrict_of_hasDerivAt {g : ℂ → ℂ} {g' : ℂ} (z : ℍ)
    (hg : HasDerivAt g g' (z : ℂ)) :
    Derivative.normalizedDerivOfComplex (fun w : ℍ ↦ g w) z =
      (2 * Real.pi * Complex.I)⁻¹ * g' := by
  rw [Derivative.normalizedDerivOfComplex]
  have heq : ((fun w : ℍ ↦ g w) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)] g := by
    simpa [Function.comp_def] using
      (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.im_pos).fun_comp g
  rw [Filter.EventuallyEq.deriv_eq heq, hg.deriv]

/-- The complex derivative of the local upper-half-plane representative is `2πi` times the
normalized derivative. -/
theorem hasDerivAt_comp_ofComplex_normalizedDeriv {F : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) :
    HasDerivAt (F ∘ UpperHalfPlane.ofComplex)
      ((2 * Real.pi * Complex.I) * Derivative.normalizedDerivOfComplex F z) (z : ℂ) := by
  have hd := UpperHalfPlane.mdifferentiableAt_iff.mp hF
  rw [Derivative.normalizedDerivOfComplex]
  convert hd.hasDerivAt using 1
  have hC : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp [hC]

/-- Holomorphy on an open subset of the upper half-plane becomes ordinary complex
differentiability after precomposition with `UpperHalfPlane.ofComplex` on its complex image. -/
theorem differentiableOn_comp_ofComplex_image {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) :
    DifferentiableOn ℂ (F ∘ UpperHalfPlane.ofComplex) (((↑) : ℍ → ℂ) '' U) := by
  intro w hw
  obtain ⟨u, hu, rfl⟩ := hw
  exact (UpperHalfPlane.mdifferentiableAt_iff.mp
    (hF.mdifferentiableAt (hU.mem_nhds hu))).differentiableWithinAt

/-- Restricting a holomorphic complex function to the upper half-plane preserves holomorphy on
the inverse image of its open domain. -/
theorem mdifferentiableOn_restrict_of_differentiableOn {g : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hg : DifferentiableOn ℂ g S) :
    MDiff[((↑) : ℍ → ℂ) ⁻¹' S] (fun z : ℍ ↦ g z) := by
  intro z hz
  apply MDifferentiableAt.mdifferentiableWithinAt
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  apply (hg.differentiableAt (hS.mem_nhds hz)).congr_of_eventuallyEq
  simpa [Function.comp_def] using
    (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.im_pos).fun_comp g

/-- The normalized derivative preserves holomorphy on an open subdomain. -/
theorem normalizedDerivOfComplex_mdifferentiableOn {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) :
    MDiff[U] (Derivative.normalizedDerivOfComplex F) := by
  let V : Set ℂ := ((↑) : ℍ → ℂ) '' U
  have hV : IsOpen V := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hFc : DifferentiableOn ℂ (F ∘ UpperHalfPlane.ofComplex) V :=
    differentiableOn_comp_ofComplex_image hU hF
  have hDc : DifferentiableOn ℂ
      (fun w ↦ (2 * Real.pi * Complex.I)⁻¹ *
        deriv (F ∘ UpperHalfPlane.ofComplex) w) V :=
    (hFc.deriv hV).const_mul _
  intro z hz
  apply MDifferentiableAt.mdifferentiableWithinAt
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have hzV : (z : ℂ) ∈ V := ⟨z, hz, rfl⟩
  apply (hDc.differentiableAt (hV.mem_nhds hzV)).congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hzV] with w hw
  obtain ⟨u, _hu, rfl⟩ := hw
  simp [Derivative.normalizedDerivOfComplex, Function.comp_apply,
    UpperHalfPlane.ofComplex_apply]

/-- A Serre derivative only depends on the germ of its input at the evaluation point. -/
theorem serreDerivative_eq_of_eventuallyEq (k : ℂ) {F G : ℍ → ℂ} {z : ℍ}
    (hFG : F =ᶠ[𝓝 z] G) :
    Derivative.serreDerivative k F z = Derivative.serreDerivative k G z := by
  rw [Derivative.serreDerivative_apply, Derivative.serreDerivative_apply,
    normalizedDerivOfComplex_eq_of_eventuallyEq hFG, hFG.self_of_nhds]

/-- The Serre derivative preserves holomorphy on an open subdomain. -/
theorem serreDerivative_mdifferentiableOn (k : ℂ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) :
    MDiff[U] (Derivative.serreDerivative k F) := by
  refine (normalizedDerivOfComplex_mdifferentiableOn hU hF).sub ?_
  convert (mdifferentiable_const.mdifferentiableOn.mul
    (E2_mdifferentiable.mdifferentiableOn.mul hF) :
      MDiff[U] (fun z ↦ (k * 12⁻¹) * (EisensteinSeries.E2 z * F z)))
  simp [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm]

/-- The normalized product rule at one point only requires differentiability at that point. -/
theorem normalizedDerivOfComplex_mul_at {F G : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) (hG : MDiffAt G z) :
    Derivative.normalizedDerivOfComplex (F * G) z =
      Derivative.normalizedDerivOfComplex F z * G z +
        F z * Derivative.normalizedDerivOfComplex G z := by
  have hFz := UpperHalfPlane.mdifferentiableAt_iff.mp hF
  have hGz := UpperHalfPlane.mdifferentiableAt_iff.mp hG
  simp only [Derivative.normalizedDerivOfComplex]
  rw [show (F * G) ∘ UpperHalfPlane.ofComplex =
      (F ∘ UpperHalfPlane.ofComplex) * (G ∘ UpperHalfPlane.ofComplex) from rfl,
    deriv_mul hFz hGz]
  simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply]
  ring

/-- The normalized derivative is additive at a point where both summands are differentiable. -/
theorem normalizedDerivOfComplex_add_at {F G : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) (hG : MDiffAt G z) :
    Derivative.normalizedDerivOfComplex (F + G) z =
      Derivative.normalizedDerivOfComplex F z +
        Derivative.normalizedDerivOfComplex G z := by
  have hFz := UpperHalfPlane.mdifferentiableAt_iff.mp hF
  have hGz := UpperHalfPlane.mdifferentiableAt_iff.mp hG
  simp only [Derivative.normalizedDerivOfComplex]
  rw [show (F + G) ∘ UpperHalfPlane.ofComplex =
      (F ∘ UpperHalfPlane.ofComplex) + (G ∘ UpperHalfPlane.ofComplex) from rfl,
    deriv_add hFz hGz]
  ring

/-- The normalized derivative commutes with constant scalar multiplication at a differentiable
point. -/
theorem normalizedDerivOfComplex_smul_at (c : ℂ) {F : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) :
    Derivative.normalizedDerivOfComplex (c • F) z =
      c * Derivative.normalizedDerivOfComplex F z := by
  have hFz := UpperHalfPlane.mdifferentiableAt_iff.mp hF
  simp only [Derivative.normalizedDerivOfComplex]
  rw [show (c • F) ∘ UpperHalfPlane.ofComplex =
      c • (F ∘ UpperHalfPlane.ofComplex) from rfl,
    deriv_const_smul c hFz, smul_eq_mul]
  ring

/-- The graded Serre product rule localized at one point. -/
theorem serreDerivative_mul_at (k₁ k₂ : ℂ) {F G : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) (hG : MDiffAt G z) :
    Derivative.serreDerivative (k₁ + k₂) (F * G) z =
      Derivative.serreDerivative k₁ F z * G z +
        F z * Derivative.serreDerivative k₂ G z := by
  simp [Derivative.serreDerivative_apply, normalizedDerivOfComplex_mul_at hF hG]
  ring

/-- The Serre derivative is additive at a point where both summands are differentiable. -/
theorem serreDerivative_add_at (k : ℂ) {F G : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) (hG : MDiffAt G z) :
    Derivative.serreDerivative k (F + G) z =
      Derivative.serreDerivative k F z + Derivative.serreDerivative k G z := by
  simp [Derivative.serreDerivative_apply, normalizedDerivOfComplex_add_at hF hG]
  ring

/-- The Serre derivative commutes with constant scalar multiplication at a differentiable
point. -/
theorem serreDerivative_smul_at (k c : ℂ) {F : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) :
    Derivative.serreDerivative k (c • F) z =
      c * Derivative.serreDerivative k F z := by
  simp [Derivative.serreDerivative_apply, normalizedDerivOfComplex_smul_at c hF,
    smul_eq_mul]
  ring

/-- On an open set, equality of two functions is preserved by every changing-weight Serre
iterate.  This supplies the local, rather than globally strengthened, congruence needed in finite
right division. -/
theorem serreIterate_eqOn_of_eqOn_open (k : ℤ) {F G : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hFG : Set.EqOn F G U) :
    ∀ j, Set.EqOn (serreIterate k j F) (serreIterate k j G) U := by
  intro j
  induction j with
  | zero => simpa only [serreIterate_zero] using hFG
  | succ j ih =>
      intro z hz
      rw [serreIterate_succ, serreIterate_succ]
      apply serreDerivative_eq_of_eventuallyEq
      exact Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hw

/-- Every changing-weight Serre iterate of a function vanishing on an open set vanishes there. -/
theorem serreIterate_eq_zero_on_open (k : ℤ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : ∀ z ∈ U, F z = 0) :
    ∀ j z, z ∈ U → serreIterate k j F z = 0 := by
  intro j z hz
  have h := serreIterate_eqOn_of_eqOn_open k (G := (0 : ℍ → ℂ)) hU hF j hz
  rw [serreIterate_zero_fun] at h
  exact h

/-- Every changing-weight Serre iterate remains holomorphic on an open subdomain. -/
theorem serreIterate_mdifferentiableOn (k : ℤ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) :
    ∀ j, MDiff[U] (serreIterate k j F) := by
  intro j
  induction j with
  | zero => simpa using hF
  | succ j ih =>
      simpa only [serreIterate_succ] using
        serreDerivative_mdifferentiableOn ((k : ℂ) + 2 * j) hU ih

/-- Changing-weight Serre iteration is slash-equivariant on an invariant open domain. -/
theorem serreIterate_slash_equivariantOn (k : ℤ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) (γ : SL(2, ℤ))
    (hγU : Set.MapsTo (fun z : ℍ ↦ γ • z) U U) :
    ∀ j : ℕ, Set.EqOn (serreIterate k j F ∣[k + 2 * (j : ℤ)] γ)
      (serreIterate k j (F ∣[k] γ)) U := by
  intro j
  induction j with
  | zero =>
      intro z _hz
      simp only [serreIterate_zero, Nat.cast_zero, mul_zero, add_zero]
  | succ j ih =>
      intro z hz
      rw [show k + 2 * ((j + 1 : ℕ) : ℤ) = (k + 2 * (j : ℤ)) + 2 by
        push_cast
        ring]
      rw [serreIterate_succ, serreIterate_succ]
      have hlocal := serreDerivative_slash_equivariant_at
        (k := k + 2 * (j : ℤ)) (γ := γ) (z := z)
        ((serreIterate_mdifferentiableOn k hU hF j).mdifferentiableAt
          (hU.mem_nhds (hγU hz)))
      have hk : (((k + 2 * (j : ℤ) : ℤ) : ℂ)) = (k : ℂ) + 2 * (j : ℂ) := by
        push_cast
        rfl
      rw [hk] at hlocal
      exact hlocal.trans (serreDerivative_eq_of_eventuallyEq _
        (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hw))

/-- The graded Leibniz rule for the first changing-weight iterate, localized at one point. -/
theorem serreIterate_one_mul_at (ka kb : ℤ) {F G : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) (hG : MDiff[U] G) {z : ℍ} (hz : z ∈ U) :
    serreIterate (ka + kb) 1 (F * G) z =
      serreIterate ka 1 F z * G z + F z * serreIterate kb 1 G z := by
  simpa only [serreIterate_succ, serreIterate_zero, Nat.cast_zero, mul_zero, add_zero,
    Int.cast_add] using serreDerivative_mul_at (ka : ℂ) (kb : ℂ)
      (hF.mdifferentiableAt (hU.mem_nhds hz)) (hG.mdifferentiableAt (hU.mem_nhds hz))

/-- Changing-weight iteration is additive on an open subdomain. -/
theorem serreIterate_add_on_open (k : ℤ) {F G : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) (hG : MDiff[U] G) :
    ∀ j, Set.EqOn (serreIterate k j (F + G))
      (serreIterate k j F + serreIterate k j G) U := by
  intro j
  induction j with
  | zero => intro z _hz; rfl
  | succ j ih =>
      intro z hz
      rw [serreIterate_succ, serreIterate_succ, serreIterate_succ]
      calc
        Derivative.serreDerivative ((k : ℂ) + 2 * j) (serreIterate k j (F + G)) z =
            Derivative.serreDerivative ((k : ℂ) + 2 * j)
              (serreIterate k j F + serreIterate k j G) z := by
          apply serreDerivative_eq_of_eventuallyEq
          exact Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hw
        _ = Derivative.serreDerivative ((k : ℂ) + 2 * j) (serreIterate k j F) z +
            Derivative.serreDerivative ((k : ℂ) + 2 * j) (serreIterate k j G) z := by
          apply serreDerivative_add_at
          · exact (serreIterate_mdifferentiableOn k hU hF j).mdifferentiableAt
              (hU.mem_nhds hz)
          · exact (serreIterate_mdifferentiableOn k hU hG j).mdifferentiableAt
              (hU.mem_nhds hz)

/-- Changing-weight iteration commutes with constant scalar multiplication on an open
subdomain. -/
theorem serreIterate_smul_on_open (k : ℤ) (c : ℂ) {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) :
    ∀ j, Set.EqOn (serreIterate k j (c • F)) (c • serreIterate k j F) U := by
  intro j
  induction j with
  | zero => intro z _hz; rfl
  | succ j ih =>
      intro z hz
      rw [serreIterate_succ, serreIterate_succ]
      calc
        Derivative.serreDerivative ((k : ℂ) + 2 * j) (serreIterate k j (c • F)) z =
            Derivative.serreDerivative ((k : ℂ) + 2 * j)
              (c • serreIterate k j F) z := by
          apply serreDerivative_eq_of_eventuallyEq
          exact Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hw
        _ = c * Derivative.serreDerivative ((k : ℂ) + 2 * j)
            (serreIterate k j F) z := by
          apply serreDerivative_smul_at
          exact (serreIterate_mdifferentiableOn k hU hF j).mdifferentiableAt
            (hU.mem_nhds hz)
        _ = (c • serreIterate k (j + 1) F) z := by
          simp only [serreIterate_succ, Pi.smul_apply, smul_eq_mul]

/-- Changing-weight iteration commutes with a finite sum on an open subdomain. -/
theorem serreIterate_sum_on_open {ι : Type*} (s : Finset ι) (k : ℤ)
    (F : ι → ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hF : ∀ i ∈ s, MDiff[U] (F i)) (j : ℕ) :
    Set.EqOn (serreIterate k j (∑ i ∈ s, F i))
      (∑ i ∈ s, serreIterate k j (F i)) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro z _hz
      simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      intro z hz
      rw [serreIterate_add_on_open k hU (hF a (Finset.mem_insert_self a s))
        (MDifferentiableOn.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) j hz]
      simp only [Pi.add_apply]
      rw [ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) hz]

/-- Changing-weight Serre iteration is additive on holomorphic functions. -/
theorem serreIterate_add (k : ℤ) {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    ∀ j, serreIterate k j (f + g) = serreIterate k j f + serreIterate k j g := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [serreIterate_succ, ih, Derivative.serreDerivative_add]
      · rfl
      · exact serreIterate_mdifferentiable k hf j
      · exact serreIterate_mdifferentiable k hg j

/-- Changing-weight Serre iteration commutes with constant scalar multiplication. -/
theorem serreIterate_smul (k : ℤ) (c : ℂ) {f : ℍ → ℂ} (hf : MDiff f) :
    ∀ j, serreIterate k j (c • f) = c • serreIterate k j f := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      change Derivative.serreDerivative ((k : ℂ) + 2 * j) (serreIterate k j (c • f)) =
        c • Derivative.serreDerivative ((k : ℂ) + 2 * j) (serreIterate k j f)
      rw [ih]
      exact Derivative.serreDerivative_smul _ _ (serreIterate_mdifferentiable k hf j)

/-- Changing-weight Serre iteration commutes with finite sums of holomorphic functions. -/
theorem serreIterate_sum {ι : Type*} (s : Finset ι) (k : ℤ) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, MDiff (f i)) (j : ℕ) :
    serreIterate k j (∑ i ∈ s, f i) = ∑ i ∈ s, serreIterate k j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        serreIterate_add k (hf a (Finset.mem_insert_self a s))]
      · rw [ih]
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      · exact MDifferentiable.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- A finite Serre differential operator in the changing-weight basis. -/
structure SerreOperator (order : ℕ) where
  /-- The coefficient of `∂ₖ^[j]`; entries above `order` are definitionally absent. -/
  coeff : Fin (order + 1) → ℍ → ℂ

namespace SerreOperator

/-- Splits adjacent coefficient contributions into the two boundary terms and the shifted
interior sum.  This is the single canonical reindexing identity used by operator composition. -/
theorem sum_add_shift {r : ℕ} (a b : Fin (r + 1) → ℂ) :
    ∑ j, (a j + b j) =
      a 0 + ∑ j : Fin r, (b j.castSucc + a j.succ) + b (Fin.last r) := by
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
    Finset.sum_add_distrib]
  abel

/-- Evaluation of a finite Serre differential operator. -/
def apply {order : ℕ} (L : SerreOperator order) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ j, L.coeff j z * serreIterate k j f z

/-- Applying an operator with holomorphic coefficients to a holomorphic function remains
holomorphic. -/
theorem apply_mdifferentiable {order : ℕ} (L : SerreOperator order) (k : ℤ)
    (f : ℍ → ℂ) (hL : ∀ j, MDiff (L.coeff j)) (hf : MDiff f) :
    MDiff (fun z ↦ L.apply k f z) := by
  have happ : (fun z ↦ L.apply k f z) =
      ∑ j, L.coeff j * serreIterate k j f := by
    funext z
    simp [apply]
  rw [happ]
  exact MDifferentiable.sum fun j _ ↦ (hL j).mul (serreIterate_mdifferentiable k hf j)

/-- The corresponding local statement on an open subdomain. -/
theorem apply_mdifferentiableOn {order : ℕ} (L : SerreOperator order) (k : ℤ)
    (f : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hL : ∀ j, MDiff[U] (L.coeff j)) (hf : MDiff[U] f) :
    MDiff[U] (fun z ↦ L.apply k f z) := by
  have happ : (fun z ↦ L.apply k f z) =
      ∑ j, L.coeff j * serreIterate k j f := by
    funext z
    simp [apply]
  rw [happ]
  exact MDifferentiableOn.sum fun j _ ↦
    (hL j).mul (serreIterate_mdifferentiableOn k hU hf j)

/-- A Serre operator is monic when its top coefficient is identically one. -/
def IsMonic {order : ℕ} (L : SerreOperator order) : Prop := L.coeff (Fin.last order) = 1

/-- The changing-weight Serre jet of length `r`.  This is the initial datum used by the
first-order system attached to a monic order-`r` Serre equation. -/
def jet (r : ℕ) (k : ℤ) (y : ℍ → ℂ) (z : ℍ) : Fin r → ℂ :=
  fun j ↦ serreIterate k j y z

/-- The companion matrix for a monic Serre equation of positive order.  The state has entries
`y, ∂ₖy, ..., ∂ₖ^[r]y`; the last row eliminates `∂ₖ^[r+1]y` using the equation, while every
other row records the relation between ordinary and Serre derivatives.  It is defined on `ℂ`
so that it can be fed directly to the native complex linear-system existence theorem. -/
def companionMatrix {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ) (z : ℂ) :
    (Fin (r + 1) → ℂ) →L[ℂ] (Fin (r + 1) → ℂ) :=
  let C : ℂ := 2 * Real.pi * Complex.I
  let w : ℍ := UpperHalfPlane.ofComplex z
  ContinuousLinearMap.pi <| Fin.lastCases
    ((∑ j : Fin (r + 1),
        (-C * R.coeff j.castSucc w) •
          (ContinuousLinearMap.proj j : (Fin (r + 1) → ℂ) →L[ℂ] ℂ)) +
      (C * (((k : ℂ) + 2 * r) * 12⁻¹) * EisensteinSeries.E2 w) •
        (ContinuousLinearMap.proj (Fin.last r) : (Fin (r + 1) → ℂ) →L[ℂ] ℂ))
    (fun j ↦
      C • (ContinuousLinearMap.proj j.succ : (Fin (r + 1) → ℂ) →L[ℂ] ℂ) +
        (C * (((k : ℂ) + 2 * (j : ℕ)) * 12⁻¹) * EisensteinSeries.E2 w) •
          (ContinuousLinearMap.proj j.castSucc : (Fin (r + 1) → ℂ) →L[ℂ] ℂ))

/-- The forcing vector for `R y = q` in the companion system: only the last coordinate is
nonzero, and the factor `2πi` converts normalized differentiation to ordinary differentiation. -/
def companionForcing {r : ℕ} (q : ℍ → ℂ) (z : ℂ) : Fin (r + 1) → ℂ :=
  Fin.lastCases ((2 * Real.pi * Complex.I) * q (UpperHalfPlane.ofComplex z)) (fun _ ↦ 0)

@[simp]
theorem companionForcing_castSucc {r : ℕ} (q : ℍ → ℂ) (z : ℂ) (j : Fin r) :
    companionForcing q z j.castSucc = 0 := by
  simp [companionForcing]

@[simp]
theorem companionForcing_last {r : ℕ} (q : ℍ → ℂ) (z : ℂ) :
    companionForcing (r := r) q z (Fin.last r) =
      (2 * Real.pi * Complex.I) * q (UpperHalfPlane.ofComplex z) := by
  simp [companionForcing]

@[simp]
theorem companionMatrix_castSucc {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (z : ℂ) (v : Fin (r + 1) → ℂ) (j : Fin r) :
    companionMatrix R k z v j.castSucc =
      (2 * Real.pi * Complex.I) * v j.succ +
        ((2 * Real.pi * Complex.I) *
          (((k : ℂ) + 2 * (j : ℕ)) * 12⁻¹) *
            EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)) * v j.castSucc := by
  simp [companionMatrix]

@[simp]
theorem companionMatrix_last {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (z : ℂ) (v : Fin (r + 1) → ℂ) :
    companionMatrix R k z v (Fin.last r) =
      (∑ j : Fin (r + 1),
        (-(2 * Real.pi * Complex.I) *
          R.coeff j.castSucc (UpperHalfPlane.ofComplex z)) * v j) +
        ((2 * Real.pi * Complex.I) *
          (((k : ℂ) + 2 * r) * 12⁻¹) *
            EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)) * v (Fin.last r) := by
  simp [companionMatrix]

/-- Holomorphic scalar coefficients make the finite companion matrix holomorphic. -/
theorem companionMatrix_differentiableOn {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    {V : Set ℂ}
    (hR : ∀ j, DifferentiableOn ℂ (R.coeff j ∘ UpperHalfPlane.ofComplex) V)
    (hE : DifferentiableOn ℂ (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) V) :
    DifferentiableOn ℂ (companionMatrix R k) V := by
  let C : ℂ := 2 * Real.pi * Complex.I
  let rows : ℂ → Fin (r + 1) → ((Fin (r + 1) → ℂ) →L[ℂ] ℂ) := fun z ↦
    Fin.lastCases
      ((∑ j : Fin (r + 1),
          (-C * R.coeff j.castSucc (UpperHalfPlane.ofComplex z)) •
            (ContinuousLinearMap.proj j : (Fin (r + 1) → ℂ) →L[ℂ] ℂ)) +
        (C * (((k : ℂ) + 2 * r) * 12⁻¹) *
          EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)) •
            (ContinuousLinearMap.proj (Fin.last r) :
              (Fin (r + 1) → ℂ) →L[ℂ] ℂ))
      (fun j ↦
        C • (ContinuousLinearMap.proj j.succ : (Fin (r + 1) → ℂ) →L[ℂ] ℂ) +
          (C * (((k : ℂ) + 2 * (j : ℕ)) * 12⁻¹) *
            EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)) •
              (ContinuousLinearMap.proj j.castSucc :
                (Fin (r + 1) → ℂ) →L[ℂ] ℂ))
  have hrows : DifferentiableOn ℂ rows V := by
    rw [differentiableOn_pi]
    intro i
    apply Fin.lastCases (motive := fun i ↦ DifferentiableOn ℂ (fun z ↦ rows z i) V)
    · simp only [rows, Fin.lastCases_last]
      dsimp [C]
      fun_prop
    · intro j
      simp only [rows, Fin.lastCases_castSucc]
      dsimp [C]
      fun_prop
  let P : (Fin (r + 1) → ((Fin (r + 1) → ℂ) →L[ℂ] ℂ)) →ₗ[ℂ]
      ((Fin (r + 1) → ℂ) →L[ℂ] (Fin (r + 1) → ℂ)) := {
    toFun := ContinuousLinearMap.pi
    map_add' a b := by ext x i; rfl
    map_smul' c a := by ext x i; rfl
  }
  have hP := P.toContinuousLinearMap.differentiable.comp_differentiableOn hrows
  change DifferentiableOn ℂ (fun z ↦ ContinuousLinearMap.pi (rows z)) V
  simpa [Function.comp_def, P] using hP

/-- A holomorphic forcing term gives a holomorphic companion forcing vector. -/
theorem companionForcing_differentiableOn {r : ℕ} (q : ℍ → ℂ) {V : Set ℂ}
    (hq : DifferentiableOn ℂ (q ∘ UpperHalfPlane.ofComplex) V) :
    DifferentiableOn ℂ (companionForcing (r := r) q) V := by
  rw [differentiableOn_pi]
  intro i
  apply Fin.lastCases
    (motive := fun i ↦ DifferentiableOn ℂ (fun z ↦ companionForcing q z i) V)
  · simp only [companionForcing, Fin.lastCases_last]
    simpa [Function.comp_def] using hq.const_mul (2 * Real.pi * Complex.I)
  · intro j
    simp only [companionForcing, Fin.lastCases_castSucc]
    exact differentiableOn_const (c := (0 : ℂ))

/-- Native analytic existence and uniqueness for the explicit Serre companion system, with every
entry of the prescribed vector `v₀` serving as an initial Serre jet value. -/
theorem exists_companionSolution {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (q : ℍ → ℂ) {z₀ : ℂ} {ρ : ENNReal} (hρ : 0 < ρ)
    (hA : DifferentiableOn ℂ (companionMatrix R k) (Metric.eball z₀ ρ))
    (hb : DifferentiableOn ℂ (companionForcing (r := r) q) (Metric.eball z₀ ρ))
    (v₀ : Fin (r + 1) → ℂ) :
    ∃ v : ℂ → (Fin (r + 1) → ℂ),
      DifferentiableOn ℂ v (Metric.eball z₀ ρ) ∧
      v z₀ = v₀ ∧
      (∀ z ∈ Metric.eball z₀ ρ,
        HasDerivAt v (companionMatrix R k z (v z) + companionForcing q z) z) ∧
      ∀ u : ℂ → (Fin (r + 1) → ℂ),
        (∀ z ∈ Metric.eball z₀ ρ,
          HasDerivAt u (companionMatrix R k z (u z) + companionForcing q z) z) →
        u z₀ = v₀ → Set.EqOn u v (Metric.eball z₀ ρ) := by
  obtain ⟨v, hvps, hv₀, hv, huniq⟩ :=
    TauCeti.exists_hasFPowerSeriesOnBall_hasDerivAt_clm_apply_add hρ hA hb v₀
  exact ⟨v, hvps.differentiableOn, hv₀, hv, huniq⟩

/-- One nonfinal row of the companion system says exactly that the next state coordinate is the
next changing-weight Serre derivative of the preceding coordinate. -/
theorem companionSolution_serre_succ {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (q : ℍ → ℂ) {S : Set ℂ} (hS : IsOpen S) (v : ℂ → (Fin (r + 1) → ℂ))
    (hv : ∀ z ∈ S,
      HasDerivAt v (companionMatrix R k z (v z) + companionForcing q z) z)
    (j : Fin r) {F : ℍ → ℂ}
    (hF : Set.EqOn F (fun w : ℍ ↦ v w j.castSucc) (((↑) : ℍ → ℂ) ⁻¹' S)) :
    Set.EqOn (Derivative.serreDerivative ((k : ℂ) + 2 * (j : ℕ)) F)
      (fun w : ℍ ↦ v w j.succ) (((↑) : ℍ → ℂ) ⁻¹' S) := by
  intro w hw
  have hcoord : HasDerivAt (fun z : ℂ ↦ v z j.castSucc)
      (companionMatrix R k (w : ℂ) (v w) j.castSucc +
        companionForcing q w j.castSucc) (w : ℂ) := by
    simpa [Pi.add_apply] using
      ((hasDerivAt_const (x := (w : ℂ))
        (ContinuousLinearMap.proj j.castSucc :
          (Fin (r + 1) → ℂ) →L[ℂ] ℂ)).clm_apply (hv w hw))
  have heq : F =ᶠ[𝓝 w] (fun u : ℍ ↦ v u j.castSucc) :=
    hF.eventuallyEq_of_mem
      ((hS.preimage UpperHalfPlane.continuous_coe).mem_nhds hw)
  rw [Derivative.serreDerivative_apply,
    normalizedDerivOfComplex_eq_of_eventuallyEq heq, heq.self_of_nhds,
    normalizedDerivOfComplex_restrict_of_hasDerivAt w hcoord]
  simp only [companionMatrix_castSucc, companionForcing_castSucc, add_zero]
  rw [UpperHalfPlane.ofComplex_apply]
  have hC : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp [hC]
  ring

/-- All coordinates of a companion-system solution are the changing-weight Serre jet of its
zeroth coordinate on the upper-half-plane part of the system domain. -/
theorem companionSolution_jet_eq {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (q : ℍ → ℂ) {S : Set ℂ} (hS : IsOpen S) (v : ℂ → (Fin (r + 1) → ℂ))
    (hv : ∀ z ∈ S,
      HasDerivAt v (companionMatrix R k z (v z) + companionForcing q z) z) :
    Set.EqOn (fun w : ℍ ↦ jet (r + 1) k (fun u : ℍ ↦ v u 0) w)
      (fun w : ℍ ↦ v w) (((↑) : ℍ → ℂ) ⁻¹' S) := by
  have hcoord : ∀ j : Fin (r + 1),
      Set.EqOn (serreIterate k j (fun u : ℍ ↦ v u 0)) (fun w : ℍ ↦ v w j)
        (((↑) : ℍ → ℂ) ⁻¹' S) := by
    refine Fin.induction ?_ (fun j ih ↦ ?_)
    · intro w _hw
      rfl
    · have ih' : Set.EqOn (serreIterate k (j : ℕ) (fun u : ℍ ↦ v u 0))
          (fun w : ℍ ↦ v w j.castSucc) (((↑) : ℍ → ℂ) ⁻¹' S) := by
        simpa only [Fin.val_castSucc] using ih
      change Set.EqOn (serreIterate k ((j : ℕ) + 1) (fun u : ℍ ↦ v u 0))
          (fun w : ℍ ↦ v w j.succ) (((↑) : ℍ → ℂ) ⁻¹' S)
      simpa only [serreIterate_succ] using
        companionSolution_serre_succ R k q hS v hv j ih'
  intro w hw
  funext j
  exact hcoord j hw

/-- The zeroth coordinate of a companion-system solution is a genuine solution of the forced
monic Serre equation. -/
theorem companionSolution_apply_eq_on {r : ℕ} (R : SerreOperator (r + 1))
    (k : ℤ) (q : ℍ → ℂ) {S : Set ℂ} (hS : IsOpen S)
    (hR : ∀ w, w ∈ ((↑) : ℍ → ℂ) ⁻¹' S → R.coeff (Fin.last (r + 1)) w = 1)
    (v : ℂ → (Fin (r + 1) → ℂ))
    (hv : ∀ z ∈ S,
      HasDerivAt v (companionMatrix R k z (v z) + companionForcing q z) z) :
    Set.EqOn (fun w : ℍ ↦ R.apply k (fun u : ℍ ↦ v u 0) w) q
      (((↑) : ℍ → ℂ) ⁻¹' S) := by
  let y : ℍ → ℂ := fun u ↦ v u 0
  have hjet := companionSolution_jet_eq R k q hS v hv
  intro w hw
  have hlast : HasDerivAt (fun z : ℂ ↦ v z (Fin.last r))
      (companionMatrix R k (w : ℂ) (v w) (Fin.last r) +
        companionForcing q w (Fin.last r)) (w : ℂ) := by
    simpa [Pi.add_apply] using
      ((hasDerivAt_const (x := (w : ℂ))
        (ContinuousLinearMap.proj (Fin.last r) :
          (Fin (r + 1) → ℂ) →L[ℂ] ℂ)).clm_apply (hv w hw))
  have heq : serreIterate k r y =ᶠ[𝓝 w] (fun u : ℍ ↦ v u (Fin.last r)) := by
    have heqOn : Set.EqOn (serreIterate k r y) (fun u : ℍ ↦ v u (Fin.last r))
        (((↑) : ℍ → ℂ) ⁻¹' S) := by
      intro u hu
      exact congrFun (hjet hu) (Fin.last r)
    exact heqOn.eventuallyEq_of_mem
      ((hS.preimage UpperHalfPlane.continuous_coe).mem_nhds hw)
  have htop : serreIterate k (r + 1) y w =
      q w - ∑ j : Fin (r + 1), R.coeff j.castSucc w * v w j := by
    rw [serreIterate_succ, Derivative.serreDerivative_apply,
      normalizedDerivOfComplex_eq_of_eventuallyEq heq, heq.self_of_nhds,
      normalizedDerivOfComplex_restrict_of_hasDerivAt w hlast]
    simp only [companionMatrix_last, companionForcing_last]
    rw [UpperHalfPlane.ofComplex_apply]
    rw [show (∑ j : Fin (r + 1),
        (-(2 * Real.pi * Complex.I) * R.coeff j.castSucc w) * v w j) =
        -(2 * Real.pi * Complex.I) *
          ∑ j : Fin (r + 1), R.coeff j.castSucc w * v w j by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _hj
      ring]
    have hC : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    field_simp [hC]
    ring
  change (∑ j : Fin (r + 2), R.coeff j w * serreIterate k j y w) = q w
  rw [Fin.sum_univ_castSucc, hR w hw, one_mul]
  change (∑ j : Fin (r + 1), R.coeff j.castSucc w * serreIterate k j y w) +
      serreIterate k (r + 1) y w = q w
  rw [htop]
  have hsum : (∑ j : Fin (r + 1), R.coeff j.castSucc w * serreIterate k j y w) =
      ∑ j : Fin (r + 1), R.coeff j.castSucc w * v w j := by
    apply Finset.sum_congr rfl
    intro j _hj
    have hjv : serreIterate k j y w = v w j := by
      change jet (r + 1) k (fun u : ℍ ↦ v u 0) w j = v w j
      exact congrFun (hjet hw) j
    rw [hjv]
  rw [hsum]
  ring

/-- Global monicity specializes the localized companion-system equation. -/
theorem companionSolution_apply_eq {r : ℕ} (R : SerreOperator (r + 1)) (hR : R.IsMonic)
    (k : ℤ) (q : ℍ → ℂ) {S : Set ℂ} (hS : IsOpen S)
    (v : ℂ → (Fin (r + 1) → ℂ))
    (hv : ∀ z ∈ S,
      HasDerivAt v (companionMatrix R k z (v z) + companionForcing q z) z) :
    Set.EqOn (fun w : ℍ ↦ R.apply k (fun u : ℍ ↦ v u 0) w) q
      (((↑) : ℍ → ℂ) ⁻¹' S) := by
  exact companionSolution_apply_eq_on R k q hS
    (fun w _ ↦ congrFun hR w) v hv

/-- Local monicity is sufficient for the local lifting theorem; no behavior of the leading
coefficient outside the regular domain is needed. -/
theorem exists_local_monic_lift_on {r : ℕ} (R : SerreOperator (r + 1))
    (k : ℤ) (q : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hmonic : ∀ z, z ∈ U → R.coeff (Fin.last (r + 1)) z = 1)
    (hR : ∀ j, MDiff[U] (R.coeff j)) (hq : MDiff[U] q)
    {z₀ : ℍ} (hz₀ : z₀ ∈ U) (v₀ : Fin (r + 1) → ℂ) :
    ∃ ρ : ENNReal, 0 < ρ ∧
      Metric.eball (z₀ : ℂ) ρ ⊆ ((↑) : ℍ → ℂ) '' U ∧
      ∃ y : ℍ → ℂ,
        MDiff[((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ] y ∧
        SerreOperator.jet (r + 1) k y z₀ = v₀ ∧
        Set.EqOn (fun z ↦ R.apply k y z) q
          (((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ) := by
  let V : Set ℂ := ((↑) : ℍ → ℂ) '' U
  have hV : IsOpen V := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hzV : (z₀ : ℂ) ∈ V := ⟨z₀, hz₀, rfl⟩
  obtain ⟨ρ, hρ, hball⟩ := EMetric.isOpen_iff.mp hV (z₀ : ℂ) hzV
  have hA : DifferentiableOn ℂ (companionMatrix R k) (Metric.eball (z₀ : ℂ) ρ) := by
    apply companionMatrix_differentiableOn
    · intro j
      exact (differentiableOn_comp_ofComplex_image hU (hR j)).mono hball
    · exact (differentiableOn_comp_ofComplex_image hU
        E2_mdifferentiable.mdifferentiableOn).mono hball
  have hb : DifferentiableOn ℂ (companionForcing (r := r) q)
      (Metric.eball (z₀ : ℂ) ρ) :=
    companionForcing_differentiableOn q
      ((differentiableOn_comp_ofComplex_image hU hq).mono hball)
  obtain ⟨v, hvdiff, hv₀, hv, _⟩ := exists_companionSolution R k q hρ hA hb v₀
  let y : ℍ → ℂ := fun z ↦ v z 0
  have hy : MDiff[((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ] y := by
    have hcoord : DifferentiableOn ℂ (fun z ↦ v z 0) (Metric.eball (z₀ : ℂ) ρ) := by
      have hcoord' := (ContinuousLinearMap.proj (0 : Fin (r + 1))).differentiable
        |>.comp_differentiableOn hvdiff
      simpa [Function.comp_def] using hcoord'
    simpa [y] using
      mdifferentiableOn_restrict_of_differentiableOn Metric.isOpen_eball hcoord
  have hjet := companionSolution_jet_eq R k q Metric.isOpen_eball v hv
  have hzball : z₀ ∈ ((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ :=
    Metric.mem_eball_self hρ
  have hjet₀ : jet (r + 1) k y z₀ = v₀ := (hjet hzball).trans hv₀
  refine ⟨ρ, hρ, hball, y, hy, hjet₀, ?_⟩
  apply companionSolution_apply_eq_on R k q Metric.isOpen_eball
  · intro w hw
    obtain ⟨u, hu, huw⟩ := hball hw
    have huw' : u = w := UpperHalfPlane.coe_injective huw
    subst u
    exact hmonic w hu
  · exact hv

/-- A monic positive-order Serre operator is locally surjective on holomorphic functions, with
an arbitrary prescribed initial Serre jet at the center. -/
theorem exists_local_monic_lift {r : ℕ} (R : SerreOperator (r + 1)) (hmonic : R.IsMonic)
    (k : ℤ) (q : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hR : ∀ j, MDiff[U] (R.coeff j)) (hq : MDiff[U] q)
    {z₀ : ℍ} (hz₀ : z₀ ∈ U) (v₀ : Fin (r + 1) → ℂ) :
    ∃ ρ : ENNReal, 0 < ρ ∧
      Metric.eball (z₀ : ℂ) ρ ⊆ ((↑) : ℍ → ℂ) '' U ∧
      ∃ y : ℍ → ℂ,
        MDiff[((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ] y ∧
        SerreOperator.jet (r + 1) k y z₀ = v₀ ∧
        Set.EqOn (fun z ↦ R.apply k y z) q
          (((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ) := by
  exact exists_local_monic_lift_on R k q hU (fun z _ ↦ congrFun hmonic z) hR hq hz₀ v₀

/-- The Serre jet of a holomorphic solution of a locally monic homogeneous equation satisfies
the associated first-order companion system. -/
theorem jet_hasDerivAt_companion {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (y : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U) (hy : MDiff[U] y)
    (hmonic : ∀ z, z ∈ U → R.coeff (Fin.last (r + 1)) z = 1)
    (hsol : ∀ z, z ∈ U → R.apply k y z = 0) {w : ℍ} (hw : w ∈ U) :
    HasDerivAt (fun z : ℂ ↦ jet (r + 1) k y (UpperHalfPlane.ofComplex z))
      (companionMatrix R k (w : ℂ) (jet (r + 1) k y w)) (w : ℂ) := by
  rw [hasDerivAt_pi]
  intro i
  apply Fin.lastCases (motive := fun i ↦
    HasDerivAt (fun z : ℂ ↦ jet (r + 1) k y (UpperHalfPlane.ofComplex z) i)
      (companionMatrix R k (w : ℂ) (jet (r + 1) k y w) i) (w : ℂ))
  · have hdiff := hasDerivAt_comp_ofComplex_normalizedDeriv
      ((serreIterate_mdifferentiableOn k hU hy r).mdifferentiableAt (hU.mem_nhds hw))
    rw [show (fun z : ℂ ↦ jet (r + 1) k y (UpperHalfPlane.ofComplex z) (Fin.last r)) =
        serreIterate k r y ∘ UpperHalfPlane.ofComplex by rfl]
    rw [companionMatrix_last, UpperHalfPlane.ofComplex_apply]
    convert hdiff using 1
    have happ := hsol w hw
    rw [apply, Fin.sum_univ_castSucc, hmonic w hw, one_mul] at happ
    simp only [Fin.val_castSucc, Fin.val_last] at happ
    simp only [jet, Fin.val_last]
    have htop : serreIterate k (r + 1) y w =
        -(∑ j : Fin (r + 1), R.coeff j.castSucc w * serreIterate k j y w) := by
      exact eq_neg_of_add_eq_zero_right happ
    have hrec := congrFun (serreIterate_succ k r y) w
    rw [Derivative.serreDerivative_apply] at hrec
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    linear_combination
      (2 * Real.pi * Complex.I) * hrec - (2 * Real.pi * Complex.I) * htop
  · intro j
    have hdiff := hasDerivAt_comp_ofComplex_normalizedDeriv
      ((serreIterate_mdifferentiableOn k hU hy j).mdifferentiableAt (hU.mem_nhds hw))
    rw [show (fun z : ℂ ↦ jet (r + 1) k y (UpperHalfPlane.ofComplex z) j.castSucc) =
        serreIterate k j y ∘ UpperHalfPlane.ofComplex by rfl]
    rw [companionMatrix_castSucc, UpperHalfPlane.ofComplex_apply]
    convert hdiff using 1
    simp only [jet, Fin.val_succ, Fin.val_castSucc]
    rw [serreIterate_succ, Derivative.serreDerivative_apply]
    ring

/-- Two holomorphic solutions of a locally monic Serre equation on an open preconnected domain
are equal when their full initial Serre jets agree. -/
theorem eqOn_of_solution_eq_jet {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    {U : Set ℍ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    (hR : ∀ j, MDiff[U] (R.coeff j))
    (hmonic : ∀ z, z ∈ U → R.coeff (Fin.last (r + 1)) z = 1)
    {y₁ y₂ : ℍ → ℂ} (hy₁ : MDiff[U] y₁) (hy₂ : MDiff[U] y₂)
    (hsol₁ : ∀ z, z ∈ U → R.apply k y₁ z = 0)
    (hsol₂ : ∀ z, z ∈ U → R.apply k y₂ z = 0)
    {z₀ : ℍ} (hz₀ : z₀ ∈ U) (hjet : jet (r + 1) k y₁ z₀ = jet (r + 1) k y₂ z₀) :
    Set.EqOn y₁ y₂ U := by
  let V : Set ℂ := ((↑) : ℍ → ℂ) '' U
  let v₁ : ℂ → Fin (r + 1) → ℂ := fun z ↦ jet (r + 1) k y₁ (UpperHalfPlane.ofComplex z)
  let v₂ : ℂ → Fin (r + 1) → ℂ := fun z ↦ jet (r + 1) k y₂ (UpperHalfPlane.ofComplex z)
  have hV : IsOpen V := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hVconn : IsPreconnected V :=
    hUconn.image _ UpperHalfPlane.continuous_coe.continuousOn
  have hv₁diff : DifferentiableOn ℂ v₁ V := by
    rw [differentiableOn_pi]
    intro j
    exact differentiableOn_comp_ofComplex_image hU
      (serreIterate_mdifferentiableOn k hU hy₁ j)
  have hv₂diff : DifferentiableOn ℂ v₂ V := by
    rw [differentiableOn_pi]
    intro j
    exact differentiableOn_comp_ofComplex_image hU
      (serreIterate_mdifferentiableOn k hU hy₂ j)
  have hA : DifferentiableOn ℂ (companionMatrix R k) V := by
    apply companionMatrix_differentiableOn
    · intro j
      exact differentiableOn_comp_ofComplex_image hU (hR j)
    · exact differentiableOn_comp_ofComplex_image hU E2_mdifferentiable.mdifferentiableOn
  have hv₁ode : ∀ z ∈ V, HasDerivAt v₁ (companionMatrix R k z (v₁ z)) z := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    simpa [v₁, UpperHalfPlane.ofComplex_apply] using
      jet_hasDerivAt_companion R k y₁ hU hy₁ hmonic hsol₁ hw
  have hv₂ode : ∀ z ∈ V, HasDerivAt v₂ (companionMatrix R k z (v₂ z)) z := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    simpa [v₂, UpperHalfPlane.ofComplex_apply] using
      jet_hasDerivAt_companion R k y₂ hU hy₂ hmonic hsol₂ hw
  have hzV : (z₀ : ℂ) ∈ V := ⟨z₀, hz₀, rfl⟩
  have hvEq : Set.EqOn v₁ v₂ V := by
    apply TauCeti.eqOn_of_hasDerivAt_clm_apply_add
      (A := companionMatrix R k) (b := fun _ ↦ 0)
      hV hVconn hzV (hA.analyticOnNhd hV (z₀ : ℂ) hzV) hv₁diff hv₂diff
    · filter_upwards [hV.mem_nhds hzV] with z hz
      simpa only [Pi.zero_apply, add_zero] using (hv₁ode z hz)
    · filter_upwards [hV.mem_nhds hzV] with z hz
      simpa only [Pi.zero_apply, add_zero] using (hv₂ode z hz)
    · simpa [v₁, v₂, UpperHalfPlane.ofComplex_apply] using hjet
  intro z hz
  have hzEq := congrFun (hvEq ⟨z, hz, rfl⟩) (0 : Fin (r + 1))
  simpa [v₁, v₂, jet, UpperHalfPlane.ofComplex_apply] using hzEq

/-- Coefficientwise covariance with a declared output order.  Usually `t` is the formal order,
but keeping it separate is essential for zero-padded composition monomials. -/
def CoeffCovariantAt {order : ℕ} (L : SerreOperator order) (t : ℤ)
    (γ : SL(2, ℤ)) : Prop :=
  ∀ j : Fin (order + 1), L.coeff j ∣[2 * (t - (j : ℤ))] γ = L.coeff j

/-- Coefficientwise covariance restricted to an invariant regular domain. -/
def CoeffCovariantOn {order : ℕ} (L : SerreOperator order) (U : Set ℍ) (t : ℤ)
    (γ : SL(2, ℤ)) : Prop :=
  ∀ j : Fin (order + 1), Set.EqOn (L.coeff j ∣[2 * (t - (j : ℤ))] γ) (L.coeff j) U

/-- Products of scalar-covariant functions have the sum of their weights. -/
theorem mul_slash_eq_of_slash_eq {u v : ℤ} {F G : ℍ → ℂ} {γ : SL(2, ℤ)}
    (hF : F ∣[u] γ = F) (hG : G ∣[v] γ = G) :
    (F * G) ∣[u + v] γ = F * G := by
  rw [ModularForm.mul_slash_SL2, hF, hG]

/-- Sums of scalar-covariant functions of the same weight retain that weight. -/
theorem add_slash_eq_of_slash_eq {u : ℤ} {F G : ℍ → ℂ} {γ : SL(2, ℤ)}
    (hF : F ∣[u] γ = F) (hG : G ∣[u] γ = G) :
    (F + G) ∣[u] γ = F + G := by
  rw [SlashAction.add_slash, hF, hG]

/-- Differences of scalar-covariant functions of the same weight retain that weight. -/
theorem sub_slash_eq_of_slash_eq {u : ℤ} {F G : ℍ → ℂ} {γ : SL(2, ℤ)}
    (hF : F ∣[u] γ = F) (hG : G ∣[u] γ = G) :
    (F - G) ∣[u] γ = F - G := by
  rw [SlashAction.sub_slash, hF, hG]

/-- A finite sum of scalar-covariant functions of one weight retains that weight. -/
theorem sum_slash_eq_of_slash_eq {ι : Type*} [Fintype ι] {u : ℤ}
    (F : ι → ℍ → ℂ) {γ : SL(2, ℤ)} (hF : ∀ i, F i ∣[u] γ = F i) :
    (∑ i, F i) ∣[u] γ = ∑ i, F i := by
  classical
  rw [SlashAction.sum_slash]
  apply Finset.sum_congr rfl
  intro i _hi
  exact hF i

/-- Pointwise products preserve local scalar covariance on a common domain. -/
theorem mul_slash_eqOn_of_slash_eqOn {u v : ℤ} {F G : ℍ → ℂ} {γ : SL(2, ℤ)}
    {U : Set ℍ} (hF : Set.EqOn (F ∣[u] γ) F U)
    (hG : Set.EqOn (G ∣[v] γ) G U) :
    Set.EqOn ((F * G) ∣[u + v] γ) (F * G) U := by
  intro z hz
  rw [ModularForm.mul_slash_SL2]
  simp only [Pi.mul_apply]
  rw [hF hz, hG hz]

/-- Pointwise sums preserve local scalar covariance of a common weight. -/
theorem add_slash_eqOn_of_slash_eqOn {u : ℤ} {F G : ℍ → ℂ} {γ : SL(2, ℤ)}
    {U : Set ℍ} (hF : Set.EqOn (F ∣[u] γ) F U)
    (hG : Set.EqOn (G ∣[u] γ) G U) :
    Set.EqOn ((F + G) ∣[u] γ) (F + G) U := by
  intro z hz
  rw [SlashAction.add_slash]
  simp only [Pi.add_apply]
  rw [hF hz, hG hz]

/-- Pointwise differences preserve local scalar covariance on a common domain. -/
theorem sub_slash_eqOn_of_slash_eqOn {u : ℤ} {F G : ℍ → ℂ} {γ : SL(2, ℤ)}
    {U : Set ℍ} (hF : Set.EqOn (F ∣[u] γ) F U)
    (hG : Set.EqOn (G ∣[u] γ) G U) :
    Set.EqOn ((F - G) ∣[u] γ) (F - G) U := by
  intro z hz
  rw [SlashAction.sub_slash]
  simp only [Pi.sub_apply]
  rw [hF hz, hG hz]

/-- A finite sum of locally covariant functions of one weight remains locally covariant. -/
theorem sum_slash_eqOn_of_slash_eqOn {ι : Type*} [Fintype ι] {u : ℤ}
    (F : ι → ℍ → ℂ) {γ : SL(2, ℤ)} {U : Set ℍ}
    (hF : ∀ i, Set.EqOn (F i ∣[u] γ) (F i) U) :
    Set.EqOn ((∑ i, F i) ∣[u] γ) (∑ i, F i) U := by
  intro z hz
  rw [SlashAction.sum_slash]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hF i hz

/-- One changing-weight Serre derivative raises the scalar covariance weight by two. -/
theorem serreIterate_one_slash_eq_of_slash_eq (u : ℤ) {F : ℍ → ℂ}
    (hFholo : MDiff F) (γ : SL(2, ℤ)) (hF : F ∣[u] γ = F) :
    serreIterate u 1 F ∣[u + 2] γ = serreIterate u 1 F := by
  have hs := serreIterate_slash_equivariant u hFholo γ 1
  have hw : u + 2 * ((1 : ℕ) : ℤ) = u + 2 := by norm_num
  rw [hw] at hs
  rw [hs, hF]

/-- A coefficient-covariant Serre operator intertwines the slash actions on its input and
output weights. -/
theorem apply_slash_equivariant {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (γ : SL(2, ℤ)) (hL : L.CoeffCovariantAt (r : ℤ) γ)
    (y : ℍ → ℂ) (hy : MDiff y) :
    (fun z ↦ L.apply k y z) ∣[k + 2 * (r : ℤ)] γ =
      fun z ↦ L.apply k (y ∣[k] γ) z := by
  have happ : (fun z ↦ L.apply k y z) =
      ∑ j, L.coeff j * serreIterate k j y := by
    funext z
    simp [apply]
  have happ' : (fun z ↦ L.apply k (y ∣[k] γ) z) =
      ∑ j, L.coeff j * serreIterate k j (y ∣[k] γ) := by
    funext z
    simp [apply]
  rw [happ, happ', SlashAction.sum_slash]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [show k + 2 * (r : ℤ) =
      2 * ((r : ℤ) - (j : ℤ)) + (k + 2 * (j : ℤ)) by ring,
    ModularForm.mul_slash_SL2, hL j,
    serreIterate_slash_equivariant k hy γ j]

/-- A coefficient-covariant Serre operator intertwines slash actions on an invariant open
regular domain, without requiring its coefficients or input to be globally holomorphic. -/
theorem apply_slash_equivariantOn {r : ℕ} (L : SerreOperator r) (k : ℤ)
    {U : Set ℍ} (hU : IsOpen U) (γ : SL(2, ℤ))
    (hγU : Set.MapsTo (fun z : ℍ ↦ γ • z) U U)
    (hL : L.CoeffCovariantOn U (r : ℤ) γ) (y : ℍ → ℂ) (hy : MDiff[U] y) :
    Set.EqOn ((fun z ↦ L.apply k y z) ∣[k + 2 * (r : ℤ)] γ)
      (fun z ↦ L.apply k (y ∣[k] γ) z) U := by
  have happ : (fun z ↦ L.apply k y z) = ∑ j, L.coeff j * serreIterate k j y := by
    funext z
    simp [apply]
  have happ' : (fun z ↦ L.apply k (y ∣[k] γ) z) =
      ∑ j, L.coeff j * serreIterate k j (y ∣[k] γ) := by
    funext z
    simp [apply]
  intro z hz
  rw [happ, happ', SlashAction.sum_slash]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [show k + 2 * (r : ℤ) =
      2 * ((r : ℤ) - (j : ℤ)) + (k + 2 * (j : ℤ)) by ring,
    ModularForm.mul_slash_SL2]
  simp only [Pi.mul_apply]
  rw [hL j hz, serreIterate_slash_equivariantOn k hU hy γ hγU j hz]


end SerreOperator

end MultisolutionCrum

end

end TauCeti
