/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Nat.Choose.Sum

/-!
# Local changing-weight Serre calculus

With the upper half-plane viewed in the complex coordinate, Serre derivatives act on analytic
germs. The local Leibniz formula uses the weights of the two factors and their successive shifts.
-/

public section

open Complex UpperHalfPlane Derivative Filter
open scoped Topology UpperHalfPlane

namespace ModularForm

noncomputable section

local notation:max "𝒟" => (fun (k : ℂ) (r : ℕ) (f : ℍ → ℂ) =>
  Nat.rec (motive := fun _ => ℍ → ℂ) f
    (fun n g => serreDerivative (k + 2 * (n : ℂ)) g) r)

/-- In an ordinary complex neighborhood, the Serre derivative is the ordinary derivative
with its normalization and the Eisenstein correction. -/
theorem serreDerivative_comp_eventually (a : ℂ) (f : ℍ → ℂ) (x : ℍ) :
    (serreDerivative a f ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)]
      fun w ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * deriv (f ∘ ofComplex) w -
        a * 12⁻¹ * EisensteinSeries.E2 (ofComplex w) * f (ofComplex w) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds x.im_pos] with w hw
  simp only [Function.comp_apply, serreDerivative_apply, normalizedDerivOfComplex,
    ofComplex_apply_of_im_pos hw]

/-- The Serre derivative of a local analytic representative is analytic at the base point. -/
theorem serreDerivative_analyticAt_local (a : ℂ) {f : ℍ → ℂ} {x : ℍ}
    (hf : AnalyticAt ℂ (f ∘ ofComplex) (x : ℂ)) :
    AnalyticAt ℂ (serreDerivative a f ∘ ofComplex) (x : ℂ) := by
  have hE : AnalyticAt ℂ (EisensteinSeries.E2 ∘ ofComplex) (x : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds x.im_pos)
  have h := ((analyticAt_const (v := ((2 * (Real.pi : ℂ) * I)⁻¹))).mul hf.deriv).sub
    (((analyticAt_const (v := a * 12⁻¹)).mul hE).mul hf)
  exact h.congr (serreDerivative_comp_eventually a f x).symm

/-- Iterated changing-weight Serre derivatives preserve local analyticity. -/
theorem serreJet_analyticAt_local (a : ℂ) (r : ℕ) {f : ℍ → ℂ} {x : ℍ}
    (hf : AnalyticAt ℂ (f ∘ ofComplex) (x : ℂ)) :
    AnalyticAt ℂ (𝒟 a r f ∘ ofComplex) (x : ℂ) := by
  induction r with
  | zero => exact hf
  | succ r ih => exact serreDerivative_analyticAt_local (a + 2 * r) ih

/-- The Serre derivative depends only on the germ of its input. -/
theorem serreDerivative_congr_germ (a : ℂ) {f g : ℍ → ℂ} {x : ℍ}
    (h : (f ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] (g ∘ ofComplex)) :
    (serreDerivative a f ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)]
      (serreDerivative a g ∘ ofComplex) := by
  filter_upwards [serreDerivative_comp_eventually a f x,
    serreDerivative_comp_eventually a g x, h.deriv, h] with w hf hg hd hfg
  rw [hf, hg, hd]
  simp only [Function.comp_apply] at hfg
  rw [hfg]

/-- An iterated changing-weight Serre derivative depends only on the germ of its input. -/
theorem serreJet_congr_germ (a : ℂ) (r : ℕ) {f g : ℍ → ℂ} {x : ℍ}
    (h : (f ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] (g ∘ ofComplex)) :
    (𝒟 a r f ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)] (𝒟 a r g ∘ ofComplex) := by
  induction r with
  | zero => exact h
  | succ r ih => exact serreDerivative_congr_germ (a + 2 * r) ih

/-- The weighted product rule when both factors are analytic at the base point. -/
theorem serreDerivative_mul_local (a b : ℂ) {f g : ℍ → ℂ} {x : ℍ}
    (hf : AnalyticAt ℂ (f ∘ ofComplex) (x : ℂ))
    (hg : AnalyticAt ℂ (g ∘ ofComplex) (x : ℂ)) :
    serreDerivative (a + b) (f * g) x =
      serreDerivative a f x * g x + f x * serreDerivative b g x := by
  have hd : deriv ((f * g) ∘ ofComplex) (x : ℂ) =
      deriv (f ∘ ofComplex) (x : ℂ) * g x +
        f x * deriv (g ∘ ofComplex) (x : ℂ) := by
    change deriv ((f ∘ ofComplex) * (g ∘ ofComplex)) (x : ℂ) = _
    rw [deriv_mul hf.differentiableAt hg.differentiableAt]
    simp only [Function.comp_apply]
    have hx : ofComplex (x : ℂ) = x := by
      apply UpperHalfPlane.ext
      simp [ofComplex_apply_of_im_pos x.im_pos]
    rw [hx]
  simp only [serreDerivative_apply, normalizedDerivOfComplex, Pi.mul_apply]
  rw [hd]
  ring

/-- The Serre derivative commutes with natural scalar multiplication at a point. -/
theorem serreDerivative_nsmul_local (a : ℂ) (n : ℕ) (f : ℍ → ℂ) (x : ℍ) :
    serreDerivative a (n • f) x = n • serreDerivative a f x := by
  rw [show n • f = (n : ℂ) • f by ext; simp]
  have hd : deriv (((n : ℂ) • f) ∘ ofComplex) (x : ℂ) =
      (n : ℂ) * deriv (f ∘ ofComplex) (x : ℂ) :=
    deriv_const_mul_field (n : ℂ)
  simp only [serreDerivative_apply, normalizedDerivOfComplex, Pi.smul_apply, smul_eq_mul]
  rw [hd]
  simp only [nsmul_eq_mul]
  ring

/-- The Serre derivative commutes with finite sums of locally analytic functions. -/
theorem serreDerivative_finsetSum_local {ι : Type*} (a : ℂ) (S : Finset ι)
    (F : ι → ℍ → ℂ) {x : ℍ}
    (hF : ∀ i ∈ S, AnalyticAt ℂ (F i ∘ ofComplex) (x : ℂ)) :
    serreDerivative a (∑ i ∈ S, F i) x = ∑ i ∈ S, serreDerivative a (F i) x := by
  have hd : deriv ((∑ i ∈ S, F i) ∘ ofComplex) (x : ℂ) =
      ∑ i ∈ S, deriv (F i ∘ ofComplex) (x : ℂ) := by
    rw [show ((∑ i ∈ S, F i) ∘ ofComplex) = ∑ i ∈ S, F i ∘ ofComplex by
      ext w
      simp]
    exact deriv_sum fun i hi ↦ (hF i hi).differentiableAt
  simp only [serreDerivative_apply, normalizedDerivOfComplex, Finset.sum_apply]
  rw [hd]
  simp only [Finset.mul_sum, Finset.sum_sub_distrib]

/-- The changing-weight Leibniz formula for iterated Serre derivatives at an analytic point. -/
theorem serreJet_mul_local (a b : ℂ) (r : ℕ) {f g : ℍ → ℂ} {x : ℍ}
    (hf : AnalyticAt ℂ (f ∘ ofComplex) (x : ℂ))
    (hg : AnalyticAt ℂ (g ∘ ofComplex) (x : ℂ)) :
    𝒟 (a + b) r (f * g) x =
      (∑ j ∈ Finset.range (r + 1), r.choose j •
        (𝒟 a (r - j) f * 𝒟 b j g)) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
      have hjetF (q : ℕ) := serreJet_analyticAt_local a q hf
      have hjetG (q : ℕ) := serreJet_analyticAt_local b q hg
      have hIH : (𝒟 (a + b) r (f * g) ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)]
          ((∑ j ∈ Finset.range (r + 1), r.choose j •
            (𝒟 a (r - j) f * 𝒟 b j g)) ∘ ofComplex) := by
        filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt,
          isOpen_upperHalfPlaneSet.mem_nhds x.im_pos] with w hwf hwg hw
        have hc : (ofComplex w : ℂ) = w := by simp [ofComplex_apply_of_im_pos hw]
        have hfw : AnalyticAt ℂ (f ∘ ofComplex) (ofComplex w : ℂ) := by rw [hc]; exact hwf
        have hgw : AnalyticAt ℂ (g ∘ ofComplex) (ofComplex w : ℂ) := by rw [hc]; exact hwg
        exact ih hfw hgw
      have hderivIH := (serreDerivative_congr_germ (a + b + 2 * r) hIH).eq_of_nhds
      have hx : ofComplex (x : ℂ) = x := by
        apply UpperHalfPlane.ext
        simp [ofComplex_apply_of_im_pos x.im_pos]
      simp only [Function.comp_apply, hx] at hderivIH
      change serreDerivative (a + b + 2 * r) (𝒟 (a + b) r (f * g)) x = _
      rw [hderivIH, serreDerivative_finsetSum_local]
      · calc
          _ = (∑ j ∈ Finset.range (r + 1), r.choose j •
                (𝒟 a (r + 1 - j) f x * 𝒟 b j g x)) +
              ∑ j ∈ Finset.range (r + 1), r.choose j •
                (𝒟 a (r - j) f x * 𝒟 b (j + 1) g x) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            have hjle : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            have hweight : (a + 2 * ((r - j : ℕ) : ℂ)) + (b + 2 * (j : ℂ)) =
                a + b + 2 * (r : ℂ) := by
              push_cast [Nat.cast_sub hjle]
              ring
            rw [serreDerivative_nsmul_local, ← hweight,
              serreDerivative_mul_local _ _ (hjetF (r - j)) (hjetG j)]
            change r.choose j • (𝒟 a (r - j + 1) f x * 𝒟 b j g x +
              𝒟 a (r - j) f x * 𝒟 b (j + 1) g x) = _
            rw [nsmul_add, show r - j + 1 = r + 1 - j by omega]
          _ = _ := by
            symm
            simpa only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Nat.add_sub_cancel]
              using Finset.sum_choose_succ_nsmul
                (fun j q ↦ 𝒟 a q f x * 𝒟 b j g x) r
      · intro j _
        have h : ((r.choose j • (𝒟 a (r - j) f * 𝒟 b j g)) ∘ ofComplex) =
            (r.choose j : ℂ) • ((𝒟 a (r - j) f ∘ ofComplex) *
              (𝒟 b j g ∘ ofComplex)) := by
          ext w
          simp
        rw [h]
        exact ((hjetF (r - j)).mul (hjetG j)).const_smul

end

end ModularForm
