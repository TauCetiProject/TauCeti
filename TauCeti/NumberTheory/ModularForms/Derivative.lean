/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/

module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Local changing-weight Serre calculus

Pointwise derivative rules, local holomorphy and slash covariance for the normalized
derivative and changing-weight Serre iterates. The localized slash proofs adapt
Seewoo Lee's proofs in `Mathlib.NumberTheory.ModularForms.Derivative`.
-/

open Matrix UpperHalfPlane TauCeti.UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

public noncomputable section

namespace Derivative

/-- The iterated Serre derivative, with the weight raised by two at each step. -/
@[expose] def serreIterate (k : ℤ) : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, f => f
  | j + 1, f => Derivative.serreDerivative ((k : ℂ) + 2 * j) (serreIterate k j f)

@[simp]
theorem serreIterate_zero (k : ℤ) (f : ℍ → ℂ) : serreIterate k 0 f = f := by
  simp only [serreIterate]

@[simp]
theorem serreIterate_succ (k : ℤ) (j : ℕ) (f : ℍ → ℂ) :
    serreIterate k (j + 1) f =
      Derivative.serreDerivative ((k : ℂ) + 2 * j) (serreIterate k j f) := by
  simp only [serreIterate]

/-- Pointwise normalized-derivative covariance only needs holomorphy at the transformed
point. -/
theorem normalizedDerivOfComplex_slash_at {k : ℤ} {F : ℍ → ℂ}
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
  have hC : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    Complex.two_pi_I_ne_zero
  field_simp [hC]

/-- The normalized derivative preserves holomorphy on an open subdomain. -/
theorem normalizedDerivOfComplex_mdifferentiableOn {F : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hF : MDiff[U] F) :
    MDiff[U] (Derivative.normalizedDerivOfComplex F) := by
  let V : Set ℂ := ((↑) : ℍ → ℂ) '' U
  have hV : IsOpen V := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hFc : DifferentiableOn ℂ (F ∘ UpperHalfPlane.ofComplex) V :=
    differentiableOn_comp_ofComplex_image hF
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

/-- The normalized derivative commutes with constant scalar multiplication
for arbitrary functions. -/
theorem normalizedDerivOfComplex_smul_at (c : ℂ) {F : ℍ → ℂ} {z : ℍ} :
    Derivative.normalizedDerivOfComplex (c • F) z =
      c * Derivative.normalizedDerivOfComplex F z := by
  simp only [Derivative.normalizedDerivOfComplex]
  rw [show (c • F) ∘ UpperHalfPlane.ofComplex =
      c • (F ∘ UpperHalfPlane.ofComplex) from rfl,
    deriv_const_smul_field, smul_eq_mul]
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

/-- The Serre derivative commutes with constant scalar multiplication for arbitrary functions. -/
theorem serreDerivative_smul_at (k c : ℂ) {F : ℍ → ℂ} {z : ℍ} :
    Derivative.serreDerivative k (c • F) z =
      c * Derivative.serreDerivative k F z := by
  simp [Derivative.serreDerivative_apply, normalizedDerivOfComplex_smul_at c,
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

/-- Every changing-weight Serre iterate of a holomorphic function is holomorphic. -/
theorem serreIterate_mdifferentiable (k : ℤ) {f : ℍ → ℂ} (hf : MDiff f)
    (j : ℕ) : MDiff (serreIterate k j f) := by
  rw [← mdifferentiableOn_univ]
  exact serreIterate_mdifferentiableOn k isOpen_univ
    (mdifferentiableOn_univ.mpr hf) j

/-- Changing-weight Serre iteration is equivariant for the modular slash action, with the
weight increasing by two at every step. -/
theorem serreIterate_slash_equivariant (k : ℤ) {f : ℍ → ℂ} (hf : MDiff f)
    (γ : SL(2, ℤ)) (j : ℕ) :
    serreIterate k j f ∣[k + 2 * (j : ℤ)] γ = serreIterate k j (f ∣[k] γ) := by
  rw [← Set.eqOn_univ]
  exact serreIterate_slash_equivariantOn k isOpen_univ
    (mdifferentiableOn_univ.mpr hf) γ (Set.mapsTo_univ _ Set.univ) j

/-- The graded Leibniz rule for the first changing-weight iterate, localized at one point. -/
theorem serreIterate_one_mul_at (ka kb : ℤ) {F G : ℍ → ℂ} {z : ℍ}
    (hF : MDiffAt F z) (hG : MDiffAt G z) :
    serreIterate (ka + kb) 1 (F * G) z =
      serreIterate ka 1 F z * G z + F z * serreIterate kb 1 G z := by
  simpa only [serreIterate_succ, serreIterate_zero, Nat.cast_zero, mul_zero, add_zero,
    Int.cast_add] using serreDerivative_mul_at (ka : ℂ) (kb : ℂ) hF hG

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

/-- Changing-weight Serre iteration commutes with constant scalars without holomorphy. -/
theorem serreIterate_smul (k : ℤ) (c : ℂ) (f : ℍ → ℂ) :
    ∀ j, serreIterate k j (c • f) = c • serreIterate k j f := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [serreIterate_succ, serreIterate_succ, ih]
      funext z
      exact serreDerivative_smul_at ((k : ℂ) + 2 * j) c

/-- The unrestricted scalar identity restricts to any subset. -/
theorem serreIterate_smul_on_open (k : ℤ) (c : ℂ) (F : ℍ → ℂ) (U : Set ℍ) :
    ∀ j, Set.EqOn (serreIterate k j (c • F)) (c • serreIterate k j F) U := by
  intro j z _hz
  exact congrFun (serreIterate_smul k c F j) z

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
  rw [← Set.eqOn_univ]
  exact serreIterate_add_on_open k isOpen_univ
    (mdifferentiableOn_univ.mpr hf) (mdifferentiableOn_univ.mpr hg) j

/-- Changing-weight Serre iteration commutes with finite sums of holomorphic functions. -/
theorem serreIterate_sum {ι : Type*} (s : Finset ι) (k : ℤ) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, MDiff (f i)) (j : ℕ) :
    serreIterate k j (∑ i ∈ s, f i) = ∑ i ∈ s, serreIterate k j (f i) := by
  rw [← Set.eqOn_univ]
  exact serreIterate_sum_on_open s k f isOpen_univ
    (fun i hi ↦ mdifferentiableOn_univ.mpr (hf i hi)) j

/-- One changing-weight Serre derivative raises the scalar covariance weight by two. -/
theorem serreIterate_one_slash_eq_of_slash_eq (u : ℤ) {F : ℍ → ℂ}
    (hFholo : MDiff F) (γ : SL(2, ℤ)) (hF : F ∣[u] γ = F) :
    serreIterate u 1 F ∣[u + 2] γ = serreIterate u 1 F := by
  have hs := serreIterate_slash_equivariant u hFholo γ 1
  have hw : u + 2 * ((1 : ℕ) : ℤ) = u + 2 := by norm_num
  rw [hw] at hs
  rw [hs, hF]

end Derivative

end
