/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Complex.Liouville

public import TauCeti.NumberTheory.ModularForms.Terry.RankinCohenTensorBrackets.Algebra

/-!
# Cauchy estimates on cusp strips

Fixed-radius circles enlarge the real interval by a fixed amount. These estimates permit
parabolic monodromy without imposing uniformity on an entire horoball.
-/

@[expose] public noncomputable section

open Asymptotics Complex Filter Function UpperHalfPlane
open scoped Manifold Topology

namespace TauCeti.RankinCohen

private theorem eventually_strip_iff (a b : ℝ) (P : ℍ → Prop) :
    (∀ᶠ τ in atImInftyOnStrip a b, P τ) ↔
      ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → a ≤ τ.re → τ.re ≤ b → P τ := by
  simp only [atImInftyOnStrip, eventually_inf_principal, Set.mem_ofPred_eq]
  change {τ : ℍ | a ≤ τ.re ∧ τ.re ≤ b → P τ} ∈ atImInfty ↔ _
  rw [atImInfty_mem]
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨A, fun τ hτ ha hb ↦ hA τ hτ ⟨ha, hb⟩⟩
  · rintro ⟨A, hA⟩
    exact ⟨A, fun τ hτ hab ↦ hA τ hτ hab.1 hab.2⟩

private theorem norm_deriv_le_on_strip {F : ℍ → ℂ}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    {a b A M : ℝ} (τ : ℍ)
    (hM : ∀ u : ℍ, A ≤ u.im → a - 1 ≤ u.re → u.re ≤ b + 1 →
      u.im ≤ τ.im + 1 → ‖F u‖ ≤ M) (ha : a ≤ τ.re) (hb : τ.re ≤ b)
    (hτA : A + 1 ≤ τ.im) (hτtwo : 2 ≤ τ.im) :
    ‖normalizedDeriv F τ‖ ≤ ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * M := by
  have hball : Metric.closedBall (τ : ℂ) 1 ⊆ upperHalfPlaneSet := by
    intro z hz
    have hn : ‖z - (τ : ℂ)‖ ≤ 1 := by simpa [Complex.dist_eq, dist_comm] using hz
    have hi : |z.im - τ.im| ≤ 1 :=
      (Complex.abs_im_le_norm (z - (τ : ℂ))).trans hn
    change 0 < z.im
    linarith [(abs_le.mp hi).1]
  have hboundary : ∀ z ∈ Metric.sphere (τ : ℂ) 1, ‖(F ∘ ofComplex) z‖ ≤ M := by
    intro z hz
    have hn : ‖z - (τ : ℂ)‖ ≤ 1 := le_of_eq (by simpa using hz)
    have hi : |z.im - τ.im| ≤ 1 :=
      (Complex.abs_im_le_norm (z - (τ : ℂ))).trans hn
    have hr : |z.re - τ.re| ≤ 1 :=
      (Complex.abs_re_le_norm (z - (τ : ℂ))).trans hn
    have hp : 0 < z.im := by linarith [(abs_le.mp hi).1]
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hp]
    apply hM
    · change A ≤ z.im; linarith [(abs_le.mp hi).1]
    · change a - 1 ≤ z.re; linarith [(abs_le.mp hr).1]
    · change z.re ≤ b + 1; linarith [(abs_le.mp hr).2]
    · change z.im ≤ τ.im + 1; linarith [(abs_le.mp hi).2]
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    (hF.diffContOnCl_ball hball) hboundary
  simpa only [normalizedDeriv, fderiv_apply_one_eq_deriv, norm_smul, div_one] using
    mul_le_mul_of_nonneg_left hd (norm_nonneg ((2 * (Real.pi : ℂ) * I)⁻¹))

/-- Boundedness on every fixed real strip is preserved by ordinary normalized differentiation. -/
theorem normalizedDeriv_bounded_on_strips {F : ℍ → ℂ}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hB : ∀ a b : ℝ, F =O[atImInftyOnStrip a b] (1 : ℍ → ℝ)) :
    ∀ a b : ℝ, normalizedDeriv F =O[atImInftyOnStrip a b] (1 : ℍ → ℝ) := by
  intro a b
  obtain ⟨M, hM⟩ := (hB (a - 1) (b + 1)).bound
  obtain ⟨A, hA⟩ := (eventually_strip_iff _ _ _).mp hM
  apply IsBigO.of_bound (‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * M)
  apply (eventually_strip_iff _ _ _).mpr
  refine ⟨max (A + 1) 2, fun τ ht ha hb ↦ ?_⟩
  simp only [Pi.one_apply, norm_one, mul_one] at hA ⊢
  exact norm_deriv_le_on_strip hF τ (fun u hu hua hub _ ↦ hA u hu hua hub) ha hb
    ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht)

/-- Uniform vanishing on every fixed real strip is preserved by normalized differentiation. -/
theorem normalizedDeriv_zero_on_strips {F : ℍ → ℂ}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hZ : ∀ a b : ℝ, F =o[atImInftyOnStrip a b] (1 : ℍ → ℝ)) :
    ∀ a b : ℝ, normalizedDeriv F =o[atImInftyOnStrip a b] (1 : ℍ → ℝ) := by
  intro a b
  apply IsLittleO.of_bound
  intro ε hε
  let K := ‖(2 * (Real.pi : ℂ) * I)⁻¹‖
  obtain ⟨A, hA⟩ := (eventually_strip_iff _ _ _).mp
    ((hZ (a - 1) (b + 1)).bound (show 0 < ε / (K + 1) by positivity))
  apply (eventually_strip_iff _ _ _).mpr
  refine ⟨max (A + 1) 2, fun τ ht ha hb ↦ ?_⟩
  simp only [Pi.one_apply, norm_one, mul_one] at hA ⊢
  have hd := norm_deriv_le_on_strip hF τ (fun u hu hua hub _ ↦ hA u hu hua hub) ha hb
    ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht)
  refine hd.trans ?_
  change K * (ε / (K + 1)) ≤ ε
  have hK : 0 ≤ K := norm_nonneg _
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [hK]

/-- Exponential growth on every bounded real strip is preserved by normalized differentiation. -/
theorem normalizedDeriv_exp_on_strips {F : ℍ → ℂ}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hE : ∀ a b : ℝ, ∃ C : ℝ,
      F =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im)) :
    ∀ a b : ℝ, ∃ C : ℝ,
      normalizedDeriv F =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  intro a b
  obtain ⟨C, hC⟩ := hE (a - 1) (b + 1)
  let C' := max C 0
  have hC' : F =O[atImInftyOnStrip (a - 1) (b + 1)]
      fun τ ↦ Real.exp (C' * τ.im) := hC.trans (IsBigO.of_bound 1
        (Eventually.of_forall fun τ ↦ by
          simp only [Real.norm_eq_abs, Real.abs_exp, one_mul]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (le_max_left C 0) τ.im_pos.le)))
  obtain ⟨c, hc0, hc⟩ := isBigO_iff'.mp hC'
  obtain ⟨A, hA⟩ := (eventually_strip_iff _ _ _).mp hc
  refine ⟨C', IsBigO.of_bound (‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * c * Real.exp C') ?_⟩
  apply (eventually_strip_iff _ _ _).mpr
  refine ⟨max (A + 1) 2, fun τ ht ha hb ↦ ?_⟩
  have hd := norm_deriv_le_on_strip hF (M := c * Real.exp (C' * τ.im + C'))
    τ (fun u hu hua hub hui ↦ by
    have h := hA u hu hua hub
    simp only [Real.norm_eq_abs, Real.abs_exp] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc0.le)
    nlinarith [le_max_right C 0]) ha hb
    ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht)
  simp only [Real.norm_eq_abs, Real.abs_exp]
  refine hd.trans_eq ?_
  rw [Real.exp_add]
  ring

/-- Every scalar jet retains exponential growth on fixed real strips. -/
theorem jet_exp_on_strips {F : ℍ → ℂ}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hE : ∀ a b : ℝ, ∃ C : ℝ,
      F =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im)) (r : ℕ) :
    ∀ a b : ℝ, ∃ C : ℝ,
      jet r F =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  induction r with
  | zero => simpa only [jet_zero] using hE
  | succ r ih =>
    simpa only [jet_succ] using normalizedDeriv_exp_on_strips (jet_differentiableOn hF r) ih

/-- Every scalar jet of strip-bounded input remains strip-bounded. -/
theorem jet_bounded_on_strips {F : ℍ → ℂ}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hB : ∀ a b : ℝ, F =O[atImInftyOnStrip a b] (1 : ℍ → ℝ)) (r : ℕ) :
    ∀ a b : ℝ, jet r F =O[atImInftyOnStrip a b] (1 : ℍ → ℝ) := by
  induction r with
  | zero => simpa only [jet_zero] using hB
  | succ r ih =>
    simpa only [jet_succ] using normalizedDeriv_bounded_on_strips (jet_differentiableOn hF r) ih

/-- Every scalar jet of strip-vanishing input remains strip-vanishing. -/
theorem jet_zero_on_strips {F : ℍ → ℂ}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hZ : ∀ a b : ℝ, F =o[atImInftyOnStrip a b] (1 : ℍ → ℝ)) (r : ℕ) :
    ∀ a b : ℝ, jet r F =o[atImInftyOnStrip a b] (1 : ℍ → ℝ) := by
  induction r with
  | zero => simpa only [jet_zero] using hZ
  | succ r ih =>
    simpa only [jet_succ] using normalizedDeriv_zero_on_strips (jet_differentiableOn hF r) ih

/-- The all-order scalar bracket inherits cusp-strip exponential growth. -/
theorem scalarBracket_exp_on_strips (k l n : ℕ) {F G : ℍ → ℂ}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet)
    (hEF : ∀ a b : ℝ, ∃ C : ℝ,
      F =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im))
    (hEG : ∀ a b : ℝ, ∃ C : ℝ,
      G =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im)) :
    ∀ a b : ℝ, ∃ C : ℝ, scalarBracket k l n F G =O[atImInftyOnStrip a b]
      fun τ ↦ Real.exp (C * τ.im) := by
  intro a b
  choose A hA using fun r ↦ jet_exp_on_strips hF hEF r a b
  choose B hB using fun r ↦ jet_exp_on_strips hG hEG r a b
  let C := ∑ r ∈ Finset.range (n + 1), max (A r + B (n - r)) 0
  refine ⟨C, scalarBracket_eq_sum k l n F G ▸ IsBigO.sum fun r hr ↦ ?_⟩
  have hrC : A r + B (n - r) ≤ C := by
    apply (le_max_left (A r + B (n - r)) 0).trans
    exact Finset.single_le_sum (fun q _ ↦ le_max_right (A q + B (n - q)) 0) hr
  have hp := (hA r).mul (hB (n - r))
  have hp' : (jet r F * jet (n - r) G) =O[atImInftyOnStrip a b]
      fun τ ↦ Real.exp ((A r + B (n - r)) * τ.im) :=
    hp.congr_right fun τ ↦ by rw [← Real.exp_add, add_mul]
  exact (hp'.trans (IsBigO.of_bound 1 (Eventually.of_forall fun τ ↦ by
    simp only [Real.norm_eq_abs, Real.abs_exp, one_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrC τ.im_pos.le)))).const_smul_left
      (coefficient k l n r)

/-- The all-order scalar bracket of strip-bounded inputs is strip-bounded. -/
theorem scalarBracket_bounded_on_strips (k l n : ℕ) {F G : ℍ → ℂ}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet)
    (hBF : ∀ a b : ℝ, F =O[atImInftyOnStrip a b] (1 : ℍ → ℝ))
    (hBG : ∀ a b : ℝ, G =O[atImInftyOnStrip a b] (1 : ℍ → ℝ)) :
    ∀ a b : ℝ, scalarBracket k l n F G =O[atImInftyOnStrip a b] (1 : ℍ → ℝ) := by
  intro a b
  rw [scalarBracket_eq_sum]
  apply IsBigO.sum
  intro r _
  simpa only [Pi.one_apply, one_mul, Pi.mul_def, Pi.one_def] using
    ((jet_bounded_on_strips hF hBF r a b).mul
    (jet_bounded_on_strips hG hBG (n - r) a b)).const_smul_left (coefficient k l n r)

/-- If one strip-bounded input vanishes on strips, so does every order of its scalar bracket. -/
theorem scalarBracket_zero_on_strips (k l n : ℕ) {F G : ℍ → ℂ}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet)
    (hBF : ∀ a b : ℝ, F =O[atImInftyOnStrip a b] (1 : ℍ → ℝ))
    (hBG : ∀ a b : ℝ, G =O[atImInftyOnStrip a b] (1 : ℍ → ℝ))
    (hZ : (∀ a b : ℝ, F =o[atImInftyOnStrip a b] (1 : ℍ → ℝ)) ∨
      (∀ a b : ℝ, G =o[atImInftyOnStrip a b] (1 : ℍ → ℝ))) :
    ∀ a b : ℝ, scalarBracket k l n F G =o[atImInftyOnStrip a b] (1 : ℍ → ℝ) := by
  intro a b
  rw [scalarBracket_eq_sum]
  apply IsLittleO.sum
  intro r _
  rcases hZ with hZ | hZ
  · simpa only [Pi.one_apply, one_mul, Pi.mul_def, Pi.one_def] using
    ((jet_zero_on_strips hF hZ r a b).mul_isBigO
      (jet_bounded_on_strips hG hBG (n - r) a b)).const_smul_left (coefficient k l n r)
  · have hp := (jet_zero_on_strips hG hZ (n - r) a b).mul_isBigO
      (jet_bounded_on_strips hF hBF r a b)
    simpa only [Pi.one_apply, one_mul, Pi.mul_def, Pi.one_def, mul_comm] using
      hp.const_smul_left (coefficient k l n r)

end TauCeti.RankinCohen
