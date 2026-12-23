/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Basic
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
open scoped Manifold Topology UpperHalfPlane

namespace ModularForm

noncomputable section

/-- The changing-weight Serre iterate with an arbitrary complex starting weight.
At step `n` the derivative has weight `k + 2 * n`. -/
@[expose]
def serreJet (k : ℂ) (r : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  Nat.rec (motive := fun _ ↦ ℍ → ℂ) f
    (fun n g ↦ serreDerivative (k + 2 * (n : ℂ)) g) r

@[simp]
theorem serreJet_zero (k : ℂ) (f : ℍ → ℂ) : serreJet k 0 f = f := (rfl)

/-- One more step differentiates the current iterate at its shifted weight. -/
theorem serreJet_succ (k : ℂ) (r : ℕ) (f : ℍ → ℂ) :
    serreJet k (r + 1) f = serreDerivative (k + 2 * r) (serreJet k r f) := (rfl)

/-- At an integral starting weight, the complex-weight iterate agrees with the integral one. -/
theorem serreJet_intCast (k : ℤ) (r : ℕ) (f : ℍ → ℂ) :
    serreJet (k : ℂ) r f = TauCeti.serreIter k r f := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [serreJet_succ, TauCeti.serreIter_succ, ih]
      push_cast
      rfl

/-- The complex-weight Serre iterate preserves holomorphy. -/
theorem serreJet_mdifferentiable (k : ℂ) (r : ℕ) {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (serreJet k r f) := by
  induction r with
  | zero => exact hf
  | succ r ih => exact serreDerivative_mdifferentiable _ ih

local notation "𝒟" => serreJet

/-- In an ordinary complex neighborhood, the Serre derivative is the ordinary derivative
with its normalization and the Eisenstein correction. -/
theorem serreDerivative_comp_eventually (a : ℂ) (f : ℍ → ℂ) (x : ℍ) :
    (serreDerivative a f ∘ ofComplex) =ᶠ[𝓝 (x : ℂ)]
      fun w ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * deriv (f ∘ ofComplex) w -
        a * 12⁻¹ * EisensteinSeries.E2 (ofComplex w) * f (ofComplex w) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds x.im_pos] with w hw
  simp only [Function.comp_apply, serreDerivative_apply, normalizedDerivOfComplex,
    ofComplex_apply_of_im_pos hw]

/-- Iterated changing-weight Serre derivatives preserve local analyticity. -/
theorem serreJet_analyticAt_local (a : ℂ) (r : ℕ) {f : ℍ → ℂ} {x : ℍ}
    (hf : AnalyticAt ℂ (f ∘ ofComplex) (x : ℂ)) :
    AnalyticAt ℂ (𝒟 a r f ∘ ofComplex) (x : ℂ) := by
  induction r with
  | zero => exact hf
  | succ r ih =>
    exact TauCeti.SerreDerivative.analyticAt_serreDerivative_comp_ofComplex _ x.im_pos ih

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

private theorem serreDerivative_leibniz_summand (a b : ℂ) {r j : ℕ} (hj : j ≤ r)
    {f g : ℍ → ℂ} {x : ℍ}
    (hf : AnalyticAt ℂ (f ∘ ofComplex) (x : ℂ))
    (hg : AnalyticAt ℂ (g ∘ ofComplex) (x : ℂ)) :
    serreDerivative (a + b + 2 * r) (r.choose j • (𝒟 a (r - j) f * 𝒟 b j g)) x =
      r.choose j • (𝒟 a (r + 1 - j) f x * 𝒟 b j g x) +
        r.choose j • (𝒟 a (r - j) f x * 𝒟 b (j + 1) g x) := by
  have hweight : (a + 2 * ((r - j : ℕ) : ℂ)) + (b + 2 * (j : ℂ)) =
      a + b + 2 * (r : ℂ) := by
    push_cast [Nat.cast_sub hj]
    ring
  have hsmul := congrFun
    (TauCeti.serreDerivative_smul' (a + b + 2 * r) (r.choose j : ℂ)
      (𝒟 a (r - j) f * 𝒟 b j g)) x
  simp only [Nat.cast_smul_eq_nsmul, Pi.smul_apply] at hsmul
  let F := 𝒟 a (r - j) f
  let G := 𝒟 b j g
  have hF : AnalyticAt ℂ (F ∘ ofComplex) (x : ℂ) := serreJet_analyticAt_local a (r - j) hf
  have hG : AnalyticAt ℂ (G ∘ ofComplex) (x : ℂ) := serreJet_analyticAt_local b j hg
  have hd : deriv ((F * G) ∘ ofComplex) (x : ℂ) =
      deriv (F ∘ ofComplex) (x : ℂ) * G x + F x * deriv (G ∘ ofComplex) (x : ℂ) := by
    change deriv ((F ∘ ofComplex) * (G ∘ ofComplex)) (x : ℂ) = _
    rw [deriv_mul hF.differentiableAt hG.differentiableAt]
    simp only [Function.comp_apply, ofComplex_apply]
  have hsplit : serreDerivative (a + b + 2 * r) (F * G) x =
      serreDerivative (a + 2 * (r - j : ℕ)) F x * G x +
        F x * serreDerivative (b + 2 * j) G x := by
    simp only [serreDerivative_apply, normalizedDerivOfComplex, Pi.mul_apply]
    rw [hd, ← hweight]
    ring
  rw [hsmul, hsplit]
  change r.choose j • (𝒟 a (r - j + 1) f x * 𝒟 b j g x +
    𝒟 a (r - j) f x * 𝒟 b (j + 1) g x) = _
  rw [nsmul_add, show r - j + 1 = r + 1 - j by omega]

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
      simp only [Function.comp_apply, ofComplex_apply] at hderivIH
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
            exact serreDerivative_leibniz_summand a b (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
              hf hg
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
