/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from `Physlib/Cosmology/FLRW/MatterContent.lean`
(original copyright (c) 2026 Jinzheng Li).
Authors: Philippe Kevorkian, Jinzheng Li, Eduardo Nava Hernandez
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.FLRW.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!

# Matter content of FLRW cosmology

The continuity equation `∂ₜ ρ + 3 H (ρ + p / c²) = 0` and its relation to the two
Friedmann equations; the barotropic density scaling laws (dust, radiation, vacuum);
and the cosmological constant as a `w = -1` fluid.

-/

@[expose] public section

namespace Cosmology.FLRW.FriedmannEquation

open Real Time
open scoped Topology

/-- The continuity equation of the cosmic fluid at the instant `t`:
  `∂ₜ ρ + 3 H (ρ + p / c²) = 0`, with `H = hubbleConstant a`. -/
def ContinuityEquation (a ρ p : Time → ℝ) (c : SpeedOfLight) (t : Time) : Prop :=
  ∂ₜ ρ t + 3 * hubbleConstant a t * (ρ t + p t / (c : ℝ) ^ 2) = 0

/-- Differentiating the first-order Friedmann equation, assumed at all times near `t`, at `t`:
  `2 H (a''/a - H²) = (8 π G / 3) ρ' + 2 k c² H / a²`. -/
lemma deriv_firstOrderFriedmann {a ρ : Time → ℝ} {k Λ G : ℝ} {c : SpeedOfLight} {t : Time}
    (ha : a t ≠ 0) (hd1 : DifferentiableAt ℝ a t) (hd2 : DifferentiableAt ℝ (∂ₜ a) t)
    (hdρ : DifferentiableAt ℝ ρ t) (hF1 : ∀ᶠ s in 𝓝 t, FirstOrderFriedmann a ρ k Λ G c s) :
    2 * (∂ₜ a t / a t) * (∂ₜ (∂ₜ a) t / a t - (∂ₜ a t / a t) ^ 2)
      = 8 * π * G / 3 * ∂ₜ ρ t + 2 * k * (c : ℝ) ^ 2 * (∂ₜ a t / a t) / (a t) ^ 2 := by
  obtain ⟨τ⟩ := t
  have hA := hasDerivAt_mk_of_differentiableAt hd1
  have hA' := hasDerivAt_mk_of_differentiableAt hd2
  have hR := hasDerivAt_mk_of_differentiableAt hdρ
  have hL := (hA'.div hA ha).pow 2
  have hRd := ((hR.const_mul (8 * π * G / 3)).sub
    ((hasDerivAt_const τ (k * (c : ℝ) ^ 2)).div (hA.pow 2) (pow_ne_zero 2 ha))).add_const
    (Λ * (c : ℝ) ^ 2 / 3)
  have hF1' : ∀ᶠ σ in 𝓝 τ, FirstOrderFriedmann a ρ k Λ G c ⟨σ⟩ :=
    (toRealCLE.symm.continuous.tendsto τ).eventually hF1
  have hu := hL.unique (hRd.congr_of_eventuallyEq hF1')
  simp only [Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_mul,
    zero_sub] at hu
  field_simp at hu ⊢
  linear_combination hu

/-- The continuity equation follows from the first-order Friedmann equation, assumed at all
  times near `t`, and the second-order Friedmann equation at `t`. -/
lemma continuityEquation_of_friedmann {a ρ p : Time → ℝ} {k Λ G : ℝ} {c : SpeedOfLight}
    {t : Time} (hG : G ≠ 0) (ha : a t ≠ 0) (hd1 : DifferentiableAt ℝ a t)
    (hd2 : DifferentiableAt ℝ (∂ₜ a) t)
    (hdρ : DifferentiableAt ℝ ρ t) (hF1 : ∀ᶠ s in 𝓝 t, FirstOrderFriedmann a ρ k Λ G c s)
    (hF2 : SecondOrderFriedmann a ρ p Λ G c t) :
    ContinuityEquation a ρ p c t := by
  have hd := deriv_firstOrderFriedmann ha hd1 hd2 hdρ hF1
  have h1 := hF1.self_of_nhds
  unfold FirstOrderFriedmann at h1
  unfold SecondOrderFriedmann at hF2
  unfold ContinuityEquation hubbleConstant
  have hG3 : 8 * π * G / 3 ≠ 0 := by positivity
  apply mul_left_cancel₀ hG3
  linear_combination -hd + 2 * (∂ₜ a t / a t) * hF2 - 2 * (∂ₜ a t / a t) * h1

/-- The second-order Friedmann equation at `t` follows from the first-order Friedmann
  equation, assumed at all times near `t`, and the continuity equation at `t`, provided
  `∂ₜ a t ≠ 0`. -/
lemma secondOrderFriedmann_of_continuityEquation {a ρ p : Time → ℝ} {k Λ G : ℝ}
    {c : SpeedOfLight} {t : Time} (ha : a t ≠ 0) (ha' : ∂ₜ a t ≠ 0) (hd1 : DifferentiableAt ℝ a t)
    (hd2 : DifferentiableAt ℝ (∂ₜ a) t) (hdρ : DifferentiableAt ℝ ρ t)
    (hF1 : ∀ᶠ s in 𝓝 t, FirstOrderFriedmann a ρ k Λ G c s)
    (hC : ContinuityEquation a ρ p c t) :
    SecondOrderFriedmann a ρ p Λ G c t := by
  have hd := deriv_firstOrderFriedmann ha hd1 hd2 hdρ hF1
  have h1 := hF1.self_of_nhds
  unfold FirstOrderFriedmann at h1
  unfold ContinuityEquation hubbleConstant at hC
  unfold SecondOrderFriedmann
  have hH : 2 * (∂ₜ a t / a t) ≠ 0 := by
    have : ∂ₜ a t / a t ≠ 0 := div_ne_zero ha' ha
    positivity
  apply mul_left_cancel₀ hH
  linear_combination hd + 8 * π * G / 3 * hC + 2 * (∂ₜ a t / a t) * h1

/-- If the FLRW model `U` filled with the cosmic fluid `F` solves the Friedmann equations, the
  continuity equation holds at every time of the interval `U.I` at which the energy density is
  differentiable. -/
lemma _root_.Cosmology.FLRW.FriedmannSolution.continuityEquation {U : FLRW} {F : CosmicFluid}
    {Λ G : ℝ} {c : SpeedOfLight} (h : U.FriedmannSolution F Λ G c) (hG : G ≠ 0) {t : Time}
    (ht : t ∈ U.I) (hdρ : DifferentiableAt ℝ F.ρ t) :
    ContinuityEquation U.a F.ρ F.p c t :=
  continuityEquation_of_friedmann hG (U.a_ne_zero ht) (U.differentiableAt_a ht)
    (U.differentiableAt_deriv_a ht) hdρ
    (Filter.eventually_of_mem (U.isOpen_I.mem_nhds ht) h.firstOrder) (h.secondOrder t ht)

/-- The barotropic pressure `p = w ρ c²` with constant equation-of-state parameter `w`. -/
noncomputable def barotropicPressure (w : ℝ) (ρ : Time → ℝ) (c : SpeedOfLight) : Time → ℝ :=
  fun t => w * ρ t * (c : ℝ) ^ 2

/-- Under the barotropic continuity equation, `∂ₜ ρ = -3 (1 + w) H ρ`. -/
lemma deriv_of_continuityEquation_barotropic {a ρ : Time → ℝ} {w : ℝ} {c : SpeedOfLight}
    {t : Time} (hC : ContinuityEquation a ρ (barotropicPressure w ρ c) c t) :
    ∂ₜ ρ t = -3 * (1 + w) * hubbleConstant a t * ρ t := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  unfold ContinuityEquation barotropicPressure at hC
  have h : w * ρ t * (c : ℝ) ^ 2 / (c : ℝ) ^ 2 = w * ρ t := by
    field_simp
  rw [h] at hC
  linear_combination hC

/-- The density scaling law: `ρ t = ρ t₀ (a t / a t₀)^(-3(1+w))`. -/
lemma density_scaling {a ρ : Time → ℝ} {w : ℝ} {c : SpeedOfLight} (hd1 : Differentiable ℝ a)
    (hdρ : Differentiable ℝ ρ) (hapos : ∀ s, 0 < a s)
    (hC : ∀ s, ContinuityEquation a ρ (barotropicPressure w ρ c) c s) (t t₀ : Time) :
    ρ t = ρ t₀ * (a t / a t₀) ^ (-(3 * (1 + w))) := by
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun σ : ℝ => ρ ⟨σ⟩ * a ⟨σ⟩ ^ (3 * (1 + w))) 0 τ := by
    intro τ
    have hA := hasDerivAt_mk_of_differentiableAt (hd1 ⟨τ⟩)
    have hR := hasDerivAt_mk_of_differentiableAt (hdρ ⟨τ⟩)
    have hP := hA.rpow_const (p := 3 * (1 + w)) (Or.inl (hapos ⟨τ⟩).ne')
    refine (hR.mul hP).congr_deriv ?_
    rw [deriv_of_continuityEquation_barotropic (hC ⟨τ⟩), Real.rpow_sub_one (hapos ⟨τ⟩).ne']
    unfold hubbleConstant
    field_simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun τ => (hderiv τ).differentiableAt)
    (fun τ => (hderiv τ).deriv)
  obtain ⟨τ⟩ := t
  obtain ⟨τ₀⟩ := t₀
  have h := hconst τ τ₀
  beta_reduce at h
  have h1 := Real.rpow_pos_of_pos (hapos ⟨τ⟩) (3 * (1 + w))
  have _h0 := Real.rpow_pos_of_pos (hapos ⟨τ₀⟩) (3 * (1 + w))
  rw [Real.rpow_neg (div_pos (hapos ⟨τ⟩) (hapos ⟨τ₀⟩)).le,
    Real.div_rpow (hapos ⟨τ⟩).le (hapos ⟨τ₀⟩).le]
  field_simp
  linear_combination h

/-- Conversely, `ρ = ρ₀ (a / a₀)^(-3(1+w))` satisfies the barotropic continuity equation. -/
lemma continuityEquation_of_scaling {a : Time → ℝ} {w : ℝ} {c : SpeedOfLight} {ρ₀ a₀ : ℝ}
    (ha₀ : a₀ ≠ 0) (hd1 : Differentiable ℝ a) (hapos : ∀ s, 0 < a s) (t : Time) :
    ContinuityEquation a (fun s => ρ₀ * (a s / a₀) ^ (-(3 * (1 + w))))
      (barotropicPressure w (fun s => ρ₀ * (a s / a₀) ^ (-(3 * (1 + w)))) c) c t := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  obtain ⟨τ⟩ := t
  have hA := hasDerivAt_mk_of_differentiableAt (hd1 ⟨τ⟩)
  have hx : a ⟨τ⟩ / a₀ ≠ 0 := div_ne_zero (hapos ⟨τ⟩).ne' ha₀
  have hP := ((hA.div_const a₀).rpow_const (p := -(3 * (1 + w))) (Or.inl hx)).const_mul ρ₀
  have hd : ∂ₜ (fun s : Time => ρ₀ * (a s / a₀) ^ (-(3 * (1 + w)))) ⟨τ⟩
      = ρ₀ * (∂ₜ a ⟨τ⟩ / a₀ * -(3 * (1 + w)) * (a ⟨τ⟩ / a₀) ^ (-(3 * (1 + w)) - 1)) :=
    deriv_comp_toRealCLE_of_hasDerivAt (fun σ => ρ₀ * (a ⟨σ⟩ / a₀) ^ (-(3 * (1 + w)))) ⟨τ⟩ _ hP
  unfold ContinuityEquation barotropicPressure hubbleConstant
  rw [hd, Real.rpow_sub_one hx]
  have ha := (hapos ⟨τ⟩).ne'
  field_simp
  ring

/-- Dust, `w = 0`: `ρ ∝ a⁻³`. -/
lemma density_scaling_dust {a ρ : Time → ℝ} {c : SpeedOfLight} (hd1 : Differentiable ℝ a)
    (hdρ : Differentiable ℝ ρ) (hapos : ∀ s, 0 < a s)
    (hC : ∀ s, ContinuityEquation a ρ (barotropicPressure 0 ρ c) c s) (t t₀ : Time) :
    ρ t = ρ t₀ * (a t₀ / a t) ^ 3 := by
  rw [density_scaling hd1 hdρ hapos hC t t₀]
  have hx : 0 < a t / a t₀ := div_pos (hapos t) (hapos t₀)
  rw [show -(3 * (1 + (0 : ℝ))) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_natCast, ← inv_pow, inv_div]

/-- Radiation, `w = 1/3`: `ρ ∝ a⁻⁴`. -/
lemma density_scaling_radiation {a ρ : Time → ℝ} {c : SpeedOfLight} (hd1 : Differentiable ℝ a)
    (hdρ : Differentiable ℝ ρ) (hapos : ∀ s, 0 < a s)
    (hC : ∀ s, ContinuityEquation a ρ (barotropicPressure (1 / 3) ρ c) c s) (t t₀ : Time) :
    ρ t = ρ t₀ * (a t₀ / a t) ^ 4 := by
  rw [density_scaling hd1 hdρ hapos hC t t₀]
  have hx : 0 < a t / a t₀ := div_pos (hapos t) (hapos t₀)
  rw [show -(3 * (1 + (1 / 3 : ℝ))) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_natCast, ← inv_pow, inv_div]

/-- Vacuum energy, `w = -1`: `ρ` is constant. -/
lemma density_scaling_vacuum {a ρ : Time → ℝ} {c : SpeedOfLight} (hd1 : Differentiable ℝ a)
    (hdρ : Differentiable ℝ ρ) (hapos : ∀ s, 0 < a s)
    (hC : ∀ s, ContinuityEquation a ρ (barotropicPressure (-1) ρ c) c s) (t t₀ : Time) :
    ρ t = ρ t₀ := by
  rw [density_scaling hd1 hdρ hapos hC t t₀,
    show -(3 * (1 + (-1 : ℝ))) = 0 by norm_num, Real.rpow_zero, mul_one]

/-- The first-order Friedmann equation with `Λ` is the one without `Λ` for `ρ + ρ_Λ`. -/
lemma firstOrderFriedmann_iff_lambdaFluid {a ρ : Time → ℝ} {k Λ G : ℝ} {c : SpeedOfLight}
    {t : Time} (hG : G ≠ 0) :
    FirstOrderFriedmann a ρ k Λ G c t ↔
      FirstOrderFriedmann a (fun s => ρ s + cosmologicalConstantDensity Λ G c) k 0 G c t := by
  unfold FirstOrderFriedmann cosmologicalConstantDensity
  have hπ := Real.pi_ne_zero
  have key : 8 * π * G / 3 * ρ t - k * (c : ℝ) ^ 2 / a t ^ 2 + Λ * (c : ℝ) ^ 2 / 3
      = 8 * π * G / 3 * (ρ t + Λ * (c : ℝ) ^ 2 / (8 * π * G)) - k * (c : ℝ) ^ 2 / a t ^ 2
        + 0 * (c : ℝ) ^ 2 / 3 := by
    field_simp
    ring
  rw [key]

/-- The second-order Friedmann equation with `Λ` is the one without `Λ` for
  `ρ + ρ_Λ`, `p + p_Λ`. -/
lemma secondOrderFriedmann_iff_lambdaFluid {a ρ p : Time → ℝ} {Λ G : ℝ} {c : SpeedOfLight}
    {t : Time} (hG : G ≠ 0) :
    SecondOrderFriedmann a ρ p Λ G c t ↔
      SecondOrderFriedmann a (fun s => ρ s + cosmologicalConstantDensity Λ G c)
        (fun s => p s + cosmologicalConstantPressure Λ G c) 0 G c t := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  unfold SecondOrderFriedmann cosmologicalConstantPressure cosmologicalConstantDensity
  have hπ := Real.pi_ne_zero
  have key : -(4 * π * G / 3) * (ρ t + 3 * p t / (c : ℝ) ^ 2) + Λ * (c : ℝ) ^ 2 / 3
      = -(4 * π * G / 3) * (ρ t + Λ * (c : ℝ) ^ 2 / (8 * π * G)
        + 3 * (p t + -(Λ * (c : ℝ) ^ 2 / (8 * π * G)) * (c : ℝ) ^ 2) / (c : ℝ) ^ 2)
        + 0 * (c : ℝ) ^ 2 / 3 := by
    field_simp
    ring
  rw [key]

/-- `p_Λ` is the barotropic pressure of `ρ_Λ` with `w = -1`. -/
lemma cosmologicalConstantPressure_eq_barotropic (Λ G : ℝ) (c : SpeedOfLight) (t : Time) :
    cosmologicalConstantPressure Λ G c
      = barotropicPressure (-1) (fun _ => cosmologicalConstantDensity Λ G c) c t := by
  unfold cosmologicalConstantPressure barotropicPressure
  ring

end Cosmology.FLRW.FriedmannEquation
