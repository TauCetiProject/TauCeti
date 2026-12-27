/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Analysis.Fourier.Torus.FourierCoeff
public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Uniqueness

/-!
# The Fourier coefficients of a product of Lebesgue functions on the torus

Let `f ∈ L^{p₁}(𝕋ᵈ)` and `g ∈ L^{p₂}(𝕋ᵈ)` with `1/r = 1/p₁ + 1/p₂`, so that `f g ∈ Lʳ(𝕋ᵈ)`, where
`𝕋ᵈ = UnitAddTorus d`. If the Fourier coefficients of `f` are summable, for instance if `f` is a
trigonometric polynomial, the coefficients of `f g` are the convolution
`(f g)^(n) = ∑ₘ f̂(m) ĝ(n - m)`. In particular the frequencies of `f g` are sums of a frequency of
`f` and a frequency of `g`, which locates them in balls and outside balls of `ℝᵈ`.

## Main declarations

* `TauCeti.UnitAddTorus.hasSum_mFourierCoeff_lpSMul`: the convolution formula.
* `TauCeti.UnitAddTorus.mFourierCoeff_lpSMul_eq_zero_of_forall_norm_le`: if `f` has frequencies in
  a ball and `g` has no frequency `n - m` with `m` in that ball, then `n` is not a frequency of
  `f g`.
* `TauCeti.UnitAddTorus.mFourierCoeff_lpSMul_eq_zero_of_add_lt_norm`: if `f` and `g` have
  frequencies in the balls of radius `R₁` and `R₂`, then `f g` has frequencies in the ball of
  radius `R₁ + R₂`.
* `TauCeti.UnitAddTorus.mFourierCoeff_lpSMul_eq_zero_of_norm_lt_sub`: if `f` has frequencies in the
  ball of radius `R₁` and `g` outside the open ball of radius `R₂`, then `f g` has frequencies
  outside the open ball of radius `R₂ - R₁`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- Take the spaces `Lᵖ(𝕋ᵈ)` for the product of the Haar probability measures on the circle factors,
-- as Mathlib's monomials `mFourierLp` do.
open scoped TauCeti.UnitAddTorus.Haar

variable {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r]
  {f : Lp ℂ p₁ (volume : Measure (UnitAddTorus d))}
  {g : Lp ℂ p₂ (volume : Measure (UnitAddTorus d))}

/-- **Fourier coefficients of a product of Lebesgue functions.** If `f ∈ L^{p₁}(𝕋ᵈ)` has summable
Fourier coefficients and `g ∈ L^{p₂}(𝕋ᵈ)`, the Fourier coefficients of `f g ∈ Lʳ(𝕋ᵈ)`,
`1/r = 1/p₁ + 1/p₂`, are `(f g)^(n) = ∑ₘ f̂(m) ĝ(n - m)`. -/
theorem hasSum_mFourierCoeff_lpSMul (hf : Summable (mFourierCoeff f))
    (g : Lp ℂ p₂ (volume : Measure (UnitAddTorus d))) (n : d → ℤ) :
    HasSum (fun m ↦ mFourierCoeff f m * mFourierCoeff g (n - m))
      (mFourierCoeff (f • g : Lp ℂ r (volume : Measure (UnitAddTorus d))) n) := by
  -- `f` is almost everywhere equal to the continuous sum `F` of its Fourier series.
  set F : C(UnitAddTorus d, ℂ) := ⟨fun x ↦ ∑' m, mFourier m x • mFourierCoeff f m,
    continuous_tsum (fun m ↦ by fun_prop) hf.norm fun m x ↦ by
      rw [norm_smul, norm_mFourier_apply, one_mul]⟩
  have hFf : mFourierCoeff F = mFourierCoeff f :=
    funext fun m ↦ mFourierCoeff_tsum_mFourier_smul hf.norm m
  -- `volume_eq_pi_haarAddCircle` identifies the global volume on the torus, for which the lemmas
  -- used here are stated, with the one of the scope `TauCeti.UnitAddTorus.Haar`.
  have hfF : f =ᵐ[volume] F := by
    have h := Integrable.ae_eq_of_forall_mFourierCoeff_eq (f := f) (g := F)
      (by rw [volume_eq_pi_haarAddCircle]; exact (Lp.memLp f).integrable Fact.out)
      (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) fun m ↦ by rw [hFf]
    rwa [volume_eq_pi_haarAddCircle] at h
  have h := hasSum_mFourierCoeff_mul (hFf ▸ hf) (f := g) (by
    rw [volume_eq_pi_haarAddCircle]; exact (Lp.memLp g).integrable Fact.out) n
  rw [hFf] at h
  convert h using 1
  refine congrFun (mFourierCoeff_congr_ae ?_) n
  filter_upwards [Lp.coeFn_lpSMul (r := r) f g, hfF] with x hx hx'
  rw [hx, Pi.smul_apply', hx', smul_eq_mul]

/-- If the frequencies of `f` lie in the ball of radius `R` and no frequency `m` in that ball has
`n - m` among the frequencies of `g`, then `n` is not a frequency of `f g`. -/
theorem mFourierCoeff_lpSMul_eq_zero_of_forall_norm_le {R : ℝ}
    (hf : ∀ m, R < ‖latticePoint m‖ → mFourierCoeff f m = 0) {n : d → ℤ}
    (hg : ∀ m, ‖latticePoint m‖ ≤ R → mFourierCoeff g (n - m) = 0) :
    mFourierCoeff (f • g : Lp ℂ r (volume : Measure (UnitAddTorus d))) n = 0 := by
  refine (hasSum_mFourierCoeff_lpSMul (summable_of_forall_lt_norm_latticePoint hf) g n).unique
    (hasSum_zero.congr_fun fun m ↦ ?_)
  rcases lt_or_ge R ‖latticePoint m‖ with hm | hm
  · rw [hf m hm, zero_mul]
  · rw [hg m hm, mul_zero]

/-- **Frequencies of a product add up: balls.** If the frequencies of `f` lie in the ball of
radius `R₁` and those of `g` in the ball of radius `R₂`, then the frequencies of `f g` lie in the
ball of radius `R₁ + R₂`. -/
theorem mFourierCoeff_lpSMul_eq_zero_of_add_lt_norm {R₁ R₂ : ℝ}
    (hf : ∀ m, R₁ < ‖latticePoint m‖ → mFourierCoeff f m = 0)
    (hg : ∀ m, R₂ < ‖latticePoint m‖ → mFourierCoeff g m = 0) {n : d → ℤ}
    (hn : R₁ + R₂ < ‖latticePoint n‖) :
    mFourierCoeff (f • g : Lp ℂ r (volume : Measure (UnitAddTorus d))) n = 0 := by
  refine mFourierCoeff_lpSMul_eq_zero_of_forall_norm_le hf fun m hm ↦ hg (n - m) ?_
  rw [latticePoint_sub]
  linarith [norm_sub_norm_le (latticePoint n) (latticePoint m)]

/-- **Frequencies of a product add up: complements of balls.** If the frequencies of `f` lie in the
ball of radius `R₁` and those of `g` outside the open ball of radius `R₂`, then the frequencies of
`f g` lie outside the open ball of radius `R₂ - R₁`. -/
theorem mFourierCoeff_lpSMul_eq_zero_of_norm_lt_sub {R₁ R₂ : ℝ}
    (hf : ∀ m, R₁ < ‖latticePoint m‖ → mFourierCoeff f m = 0)
    (hg : ∀ m, ‖latticePoint m‖ < R₂ → mFourierCoeff g m = 0) {n : d → ℤ}
    (hn : ‖latticePoint n‖ < R₂ - R₁) :
    mFourierCoeff (f • g : Lp ℂ r (volume : Measure (UnitAddTorus d))) n = 0 := by
  refine mFourierCoeff_lpSMul_eq_zero_of_forall_norm_le hf fun m hm ↦ hg (n - m) ?_
  rw [latticePoint_sub]
  linarith [norm_sub_le (latticePoint n) (latticePoint m)]

end TauCeti.UnitAddTorus
