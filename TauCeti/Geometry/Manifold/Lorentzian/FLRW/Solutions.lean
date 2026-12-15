/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from `Physlib/Cosmology/FLRW/Solutions.lean`
(original copyright (c) 2026 Jinzheng Li).
Authors: Philippe Kevorkian, Jinzheng Li, Eduardo Nava Hernandez
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.FLRW.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!

# Exact solutions of the Friedmann equations

The standard closed-form solutions: the spatially flat power-law solutions
(radiation-dominated and Einstein-de Sitter), the Milne model, and the equilibrium
relations of the Einstein static universe. The de Sitter solution is in
`TauCeti.Geometry.Manifold.Lorentzian.FLRW.DeSitter`.

-/

@[expose] public section

namespace Cosmology.FLRW.FriedmannEquation

open Real Time

/-- `∂ₜ (t / t₀) ^ n = n / t₀ (t / t₀) ^ (n - 1)` away from `t.val = 0`. -/
lemma deriv_powerLaw {t₀ : Time} (ht₀ : t₀.val ≠ 0) (n : ℝ) {t : Time} (ht : t.val ≠ 0) :
    ∂ₜ (fun s : Time => (s.val / t₀.val) ^ n) t = n / t₀.val * (t.val / t₀.val) ^ (n - 1) := by
  have h : HasDerivAt (fun y : ℝ => (y / t₀.val) ^ n)
      (n / t₀.val * (t.val / t₀.val) ^ (n - 1)) t.val := by
    have h := ((hasDerivAt_id t.val).div_const t₀.val).rpow_const (p := n)
      (Or.inl (div_ne_zero ht ht₀))
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  exact deriv_eq_of_hasDerivAt h

/-- `∂ₜ ∂ₜ (t / t₀) ^ n = n (n - 1) / t₀² (t / t₀) ^ (n - 2)` for `0 < t.val`. -/
lemma deriv_deriv_powerLaw {t₀ : Time} (ht₀ : t₀.val ≠ 0) (n : ℝ) {t : Time}
    (ht : 0 < t.val) :
    ∂ₜ (∂ₜ (fun s : Time => (s.val / t₀.val) ^ n)) t =
      n / t₀.val * ((n - 1) / t₀.val * (t.val / t₀.val) ^ (n - 1 - 1)) := by
  apply deriv_eq_of_hasDerivAt
  have h₁ : HasDerivAt (fun y : ℝ => (y / t₀.val) ^ (n - 1))
      ((n - 1) / t₀.val * (t.val / t₀.val) ^ (n - 1 - 1)) t.val := by
    have h := ((hasDerivAt_id t.val).div_const t₀.val).rpow_const (p := n - 1)
      (Or.inl (div_ne_zero ht.ne' ht₀))
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  have h := h₁.const_mul (n / t₀.val)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds ht.ne'] with τ hτ
  exact deriv_powerLaw ht₀ n (t := ⟨τ⟩) hτ

/-- The Hubble parameter of the power-law solution is `n / t` for `0 < t.val`. -/
lemma hubbleConstant_powerLaw {t₀ : Time} (ht₀ : 0 < t₀.val) (n : ℝ) {t : Time}
    (ht : 0 < t.val) :
    hubbleConstant (fun s : Time => (s.val / t₀.val) ^ n) t = n / t.val := by
  unfold hubbleConstant
  rw [deriv_powerLaw ht₀.ne' n ht.ne', Real.rpow_sub_one (div_pos ht ht₀).ne']
  have hx : (t.val / t₀.val) ^ n ≠ 0 := (Real.rpow_pos_of_pos (div_pos ht ht₀) n).ne'
  field_simp

/-- The deceleration parameter of the power-law solution is `(1 - n) / n`. -/
lemma decelerationParameter_powerLaw {t₀ : Time} {n : ℝ} (ht₀ : 0 < t₀.val) (hn : n ≠ 0)
    {t : Time} (ht : 0 < t.val) :
    decelerationParameter (fun s : Time => (s.val / t₀.val) ^ n) t = (1 - n) / n := by
  unfold decelerationParameter
  rw [deriv_deriv_powerLaw ht₀.ne' n ht, deriv_powerLaw ht₀.ne' n ht.ne',
    Real.rpow_sub_one (div_pos ht ht₀).ne', Real.rpow_sub_one (div_pos ht ht₀).ne']
  have hx : (t.val / t₀.val) ^ n ≠ 0 := (Real.rpow_pos_of_pos (div_pos ht ht₀) n).ne'
  field_simp
  ring

/-- The flat power-law solution solves the first-order Friedmann equation with `k = 0`,
  `Λ = 0` and the density `ρ = 3 n² / (8 π G t²)` that it imposes, for `0 < t.val`. -/
lemma powerLaw_firstOrderFriedmann {t₀ : Time} {G : ℝ} {c : SpeedOfLight} (ht₀ : 0 < t₀.val)
    (hG : 0 < G) (n : ℝ) {t : Time} (ht : 0 < t.val) :
    FirstOrderFriedmann (fun s : Time => (s.val / t₀.val) ^ n)
      (fun s => 3 * n ^ 2 / (8 * π * G * s.val ^ 2)) 0 0 G c t := by
  unfold FirstOrderFriedmann
  have hH := hubbleConstant_powerLaw ht₀ n ht
  unfold hubbleConstant at hH
  rw [hH]
  have _hπ := Real.pi_pos
  field_simp
  ring

/-- The second-order Friedmann equation for the flat power-law solution with the pressure
  `p = w ρ c²`, where `1 + 3 w = 2 (1 - n) / n`, for `0 < t.val`. -/
lemma powerLaw_secondOrderFriedmann {t₀ : Time} {G : ℝ} {c : SpeedOfLight} {n w : ℝ}
    (ht₀ : 0 < t₀.val) (hG : 0 < G) (hn : n ≠ 0) (hw : 1 + 3 * w = 2 * (1 - n) / n) {t : Time}
    (ht : 0 < t.val) :
    SecondOrderFriedmann (fun s : Time => (s.val / t₀.val) ^ n)
      (fun s => 3 * n ^ 2 / (8 * π * G * s.val ^ 2))
      (fun s => w * (3 * n ^ 2 / (8 * π * G * s.val ^ 2)) * (c : ℝ) ^ 2) 0 G c t := by
  have hc : 0 < (c : ℝ) := c.val_pos
  unfold SecondOrderFriedmann
  rw [deriv_deriv_powerLaw ht₀.ne' n ht, Real.rpow_sub_one (div_pos ht ht₀).ne',
    Real.rpow_sub_one (div_pos ht ht₀).ne']
  have hx : (t.val / t₀.val) ^ n ≠ 0 := (Real.rpow_pos_of_pos (div_pos ht ht₀) n).ne'
  have _hπ := Real.pi_pos
  rw [show w = (2 * (1 - n) / n - 1) / 3 by linarith]
  field_simp
  ring

/-- The radiation-dominated scale factor `a(t) = (t / t₀) ^ (1/2)`. -/
noncomputable def radiationScaleFactor (t₀ : Time) : Time → ℝ :=
  fun t => (t.val / t₀.val) ^ (1 / 2 : ℝ)

/-- The radiation-dominated solution solves the first-order Friedmann equation with `k = 0`,
  `Λ = 0` and the density `ρ = 3 / (32 π G t²)`, for `0 < t.val`. -/
lemma radiationScaleFactor_firstOrderFriedmann {t₀ : Time} {G : ℝ} {c : SpeedOfLight}
    (ht₀ : 0 < t₀.val) (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    FirstOrderFriedmann (radiationScaleFactor t₀) (fun s => 3 / (32 * π * G * s.val ^ 2))
      0 0 G c t := by
  unfold FirstOrderFriedmann radiationScaleFactor
  have hH := hubbleConstant_powerLaw ht₀ (1 / 2) ht
  unfold hubbleConstant at hH
  rw [hH]
  have _hπ := Real.pi_pos
  field_simp
  ring

/-- The radiation-dominated solution solves the second-order Friedmann equation with the
  density `ρ = 3 / (32 π G t²)`, the pressure `p = ρ c² / 3` and `Λ = 0`, for `0 < t.val`. -/
lemma radiationScaleFactor_secondOrderFriedmann {t₀ : Time} {G : ℝ} {c : SpeedOfLight}
    (ht₀ : 0 < t₀.val) (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    SecondOrderFriedmann (radiationScaleFactor t₀) (fun s => 3 / (32 * π * G * s.val ^ 2))
      (fun s => 3 / (32 * π * G * s.val ^ 2) * (c : ℝ) ^ 2 / 3) 0 G c t := by
  have hc : 0 < (c : ℝ) := c.val_pos
  unfold SecondOrderFriedmann radiationScaleFactor
  rw [deriv_deriv_powerLaw ht₀.ne' (1 / 2) ht, Real.rpow_sub_one (div_pos ht ht₀).ne',
    Real.rpow_sub_one (div_pos ht ht₀).ne']
  have hx : (t.val / t₀.val) ^ (1 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos ht ht₀) _).ne'
  have _hπ := Real.pi_pos
  field_simp
  ring

/-- The deceleration parameter of the radiation-dominated solution is `q = 1`. -/
lemma decelerationParameter_radiationScaleFactor {t₀ : Time} (ht₀ : 0 < t₀.val) {t : Time}
    (ht : 0 < t.val) :
    decelerationParameter (radiationScaleFactor t₀) t = 1 := by
  unfold radiationScaleFactor
  rw [decelerationParameter_powerLaw ht₀ (by norm_num) ht]
  norm_num

/-- `H(t₀) = 1 / (2 t₀)` for the radiation-dominated solution. -/
lemma hubbleConstant_radiationScaleFactor_t₀ {t₀ : Time} (ht₀ : 0 < t₀.val) :
    hubbleConstant (radiationScaleFactor t₀) t₀ = 1 / (2 * t₀.val) := by
  unfold radiationScaleFactor
  rw [hubbleConstant_powerLaw ht₀ _ ht₀]
  ring

/-- The Einstein-de Sitter (flat, dust) scale factor `a(t) = (t / t₀) ^ (2/3)`. -/
noncomputable def einsteinDeSitterScaleFactor (t₀ : Time) : Time → ℝ :=
  fun t => (t.val / t₀.val) ^ (2 / 3 : ℝ)

/-- The Einstein-de Sitter solution solves the first-order Friedmann equation with `k = 0`,
  `Λ = 0` and the dust density `ρ = 1 / (6 π G t²)`, for `0 < t.val`. -/
lemma einsteinDeSitterScaleFactor_firstOrderFriedmann {t₀ : Time} {G : ℝ} {c : SpeedOfLight}
    (ht₀ : 0 < t₀.val) (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    FirstOrderFriedmann (einsteinDeSitterScaleFactor t₀) (fun s => 1 / (6 * π * G * s.val ^ 2))
      0 0 G c t := by
  unfold FirstOrderFriedmann einsteinDeSitterScaleFactor
  have hH := hubbleConstant_powerLaw ht₀ (2 / 3) ht
  unfold hubbleConstant at hH
  rw [hH]
  have _hπ := Real.pi_pos
  field_simp
  ring

/-- The Einstein-de Sitter solution solves the second-order Friedmann equation with the dust
  density `ρ = 1 / (6 π G t²)`, `p = 0` and `Λ = 0`, for `0 < t.val`. -/
lemma einsteinDeSitterScaleFactor_secondOrderFriedmann {t₀ : Time} {G : ℝ} {c : SpeedOfLight}
    (ht₀ : 0 < t₀.val) (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    SecondOrderFriedmann (einsteinDeSitterScaleFactor t₀) (fun s => 1 / (6 * π * G * s.val ^ 2))
      (fun _ => 0) 0 G c t := by
  have hc : 0 < (c : ℝ) := c.val_pos
  unfold SecondOrderFriedmann einsteinDeSitterScaleFactor
  rw [deriv_deriv_powerLaw ht₀.ne' (2 / 3) ht, Real.rpow_sub_one (div_pos ht ht₀).ne',
    Real.rpow_sub_one (div_pos ht ht₀).ne']
  have hx : (t.val / t₀.val) ^ (2 / 3 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos ht ht₀) _).ne'
  have _hπ := Real.pi_pos
  field_simp
  ring

/-- The deceleration parameter of the Einstein-de Sitter solution is `q = 1 / 2`. -/
lemma decelerationParameter_einsteinDeSitterScaleFactor {t₀ : Time} (ht₀ : 0 < t₀.val)
    {t : Time} (ht : 0 < t.val) :
    decelerationParameter (einsteinDeSitterScaleFactor t₀) t = 1 / 2 := by
  unfold einsteinDeSitterScaleFactor
  rw [decelerationParameter_powerLaw ht₀ (by norm_num) ht]
  norm_num

/-- `H(t₀) = 2 / (3 t₀)` for the Einstein-de Sitter solution. -/
lemma hubbleConstant_einsteinDeSitterScaleFactor_t₀ {t₀ : Time} (ht₀ : 0 < t₀.val) :
    hubbleConstant (einsteinDeSitterScaleFactor t₀) t₀ = 2 / (3 * t₀.val) := by
  unfold einsteinDeSitterScaleFactor
  rw [hubbleConstant_powerLaw ht₀ _ ht₀]
  ring

/-- The Milne scale factor `a(t) = c t`. -/
noncomputable def milneScaleFactor (c : SpeedOfLight) : Time → ℝ :=
  fun t => (c : ℝ) * t.val

lemma deriv_milneScaleFactor (c : SpeedOfLight) : ∂ₜ (milneScaleFactor c) = fun _ => (c : ℝ) := by
  funext t
  exact deriv_eq_of_hasDerivAt
    (((hasDerivAt_id t.val).const_mul (c : ℝ)).congr_deriv (mul_one (c : ℝ)))

lemma deriv_deriv_milneScaleFactor (c : SpeedOfLight) :
    ∂ₜ (∂ₜ (milneScaleFactor c)) = fun _ => 0 := by
  rw [deriv_milneScaleFactor]
  funext t
  exact deriv_eq_of_hasDerivAt (f := fun _ => (c : ℝ)) (hasDerivAt_const t.val (c : ℝ))

/-- The Milne solution solves the first-order Friedmann equation with `ρ = 0`, `k = -1` and
  `Λ = 0`, for `t > 0`. -/
lemma milneScaleFactor_firstOrderFriedmann {G : ℝ} {c : SpeedOfLight} {t : Time} (ht : 0 < t.val) :
    FirstOrderFriedmann (milneScaleFactor c) (fun _ => 0) (-1) 0 G c t := by
  have hc : 0 < (c : ℝ) := c.val_pos
  unfold FirstOrderFriedmann
  rw [deriv_milneScaleFactor]
  simp only [milneScaleFactor]
  field_simp
  ring

/-- The Milne solution solves the second-order Friedmann equation with `ρ = 0`, `p = 0` and
  `Λ = 0`. -/
lemma milneScaleFactor_secondOrderFriedmann {G : ℝ} {c : SpeedOfLight} (t : Time) :
    SecondOrderFriedmann (milneScaleFactor c) (fun _ => 0) (fun _ => 0) 0 G c t := by
  unfold SecondOrderFriedmann
  rw [deriv_deriv_milneScaleFactor]
  simp

/-- The deceleration parameter of the Milne solution is `q = 0`. -/
lemma decelerationParameter_milneScaleFactor (c : SpeedOfLight) (t : Time) :
    decelerationParameter (milneScaleFactor c) t = 0 := by
  unfold decelerationParameter
  rw [deriv_deriv_milneScaleFactor, deriv_milneScaleFactor]
  simp

/-- The Milne model on the interval `I = {t | 0 < t.val}`: scale factor `milneScaleFactor c`
  and saddle geometry `Saddle 1` of curvature parameter `-1`. -/
noncomputable def _root_.Cosmology.FLRW.milne (c : SpeedOfLight) : FLRW where
  I := {t | 0 < t.val}
  isOpen_I := isOpen_lt continuous_const Time.val_differentiable.continuous
  ordConnected_I := ⟨fun x hx _ _ z hz =>
    lt_of_lt_of_le (show 0 < x.val from hx) ((Time.le_def x z).mp hz.1)⟩
  a := milneScaleFactor c
  a_pos _ ht := mul_pos c.val_pos ht
  differentiableOn_a := by
    unfold milneScaleFactor
    fun_prop
  differentiableOn_deriv_a := by
    rw [deriv_milneScaleFactor]
    fun_prop
  geometry := .Saddle 1 one_pos

/-- The Milne model filled with the empty cosmic fluid solves the Friedmann equations with
  `Λ = 0` on its interval `t > 0`. -/
lemma _root_.Cosmology.FLRW.friedmannSolution_milne (G : ℝ) (c : SpeedOfLight) :
    (FLRW.milne c).FriedmannSolution CosmicFluid.empty 0 G c := by
  have h : (SpatialGeometry.Saddle 1 one_pos).curvature = -1 := by
    simp [SpatialGeometry.curvature]
  refine ⟨fun t ht => ?_, fun t _ => milneScaleFactor_secondOrderFriedmann t⟩
  change FirstOrderFriedmann (milneScaleFactor c) (fun _ => 0)
    (SpatialGeometry.Saddle 1 one_pos).curvature 0 G c t
  rw [h]
  exact milneScaleFactor_firstOrderFriedmann ht

/-- In the Einstein static universe the dust density is `ρ = Λ c² / (4 π G)`. -/
lemma einsteinStatic_density {a ρ : Time → ℝ} {Λ G : ℝ} {c : SpeedOfLight} {t : Time}
    (hG : 0 < G) (h2 : ∂ₜ (∂ₜ a) t = 0) (hF2 : SecondOrderFriedmann a ρ (fun _ => 0) Λ G c t) :
    ρ t = Λ * (c : ℝ) ^ 2 / (4 * π * G) := by
  unfold SecondOrderFriedmann at hF2
  rw [h2, zero_div] at hF2
  simp only [mul_zero, zero_div, add_zero] at hF2
  have _hπ := Real.pi_pos
  field_simp
  linarith

/-- In the Einstein static universe `k c² / a² = 4 π G ρ`. -/
lemma einsteinStatic_curvature {a ρ : Time → ℝ} {k Λ G : ℝ} {c : SpeedOfLight} {t : Time}
    (h1 : ∂ₜ a t = 0) (h2 : ∂ₜ (∂ₜ a) t = 0) (hF1 : FirstOrderFriedmann a ρ k Λ G c t)
    (hF2 : SecondOrderFriedmann a ρ (fun _ => 0) Λ G c t) :
    k * (c : ℝ) ^ 2 / (a t) ^ 2 = 4 * π * G * ρ t := by
  unfold FirstOrderFriedmann at hF1
  unfold SecondOrderFriedmann at hF2
  rw [h1, zero_div] at hF1
  rw [h2, zero_div] at hF2
  simp only [mul_zero, zero_div, add_zero] at hF1 hF2
  linarith

/-- In the Einstein static universe with positive density, the curvature parameter is
  positive. -/
lemma einsteinStatic_curvature_pos {a ρ : Time → ℝ} {k Λ G : ℝ} {c : SpeedOfLight} {t : Time}
    (hG : 0 < G) (ha : a t ≠ 0) (hρ : 0 < ρ t) (h1 : ∂ₜ a t = 0) (h2 : ∂ₜ (∂ₜ a) t = 0)
    (hF1 : FirstOrderFriedmann a ρ k Λ G c t)
    (hF2 : SecondOrderFriedmann a ρ (fun _ => 0) Λ G c t) :
    0 < k := by
  have hc : 0 < (c : ℝ) := c.val_pos
  have h := einsteinStatic_curvature h1 h2 hF1 hF2
  have hpos : 0 < k * (c : ℝ) ^ 2 / (a t) ^ 2 := by
    rw [h]
    positivity
  have ha2 : 0 < (a t) ^ 2 := by positivity
  have hc2 : 0 < (c : ℝ) ^ 2 := by positivity
  rw [div_pos_iff_of_pos_right ha2] at hpos
  exact (mul_pos_iff_of_pos_right hc2).mp hpos

end Cosmology.FLRW.FriedmannEquation
