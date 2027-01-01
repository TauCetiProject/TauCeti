/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Function.L2Space.TailConvergence
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.MeanPrimitive
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Joint

/-!
# Skew matrix kernels built from half-line translates

Near the edge of the spectrum the `2 × 2` matrix kernels of orthogonal ensembles are expressed by
two functions `f` and `g` on the line and a number `γ`. For superexponentially decaying `f` and `g`
let

`S(x, y) = ½ ∫₀^∞ (g(x + t) f(y + t) + f(x + t) g(y + t)) dt + ½ g(x) (γ - ∫_y^∞ f)`.

This file studies the matrix kernel `TauCeti.tailSkewKernel f g γ`,

`K(x, y) = !![∂_y S(x, y), S(x, y); -S(y, x), ∫_y^x S(t, y) dt - sign(x - y) / 2]`,

which is defined by the closed forms of its entries: inner products in `L²(0, ∞)` of the translates
of `f`, `g`, their derivatives and their tail integrals. The formula for the lower entries holds for
all superexponentially decaying `f` and `g`. If `f` and `g` are moreover differentiable and their
derivatives decay superexponentially, then the upper left entry is the derivative `∂_y S(x, y)`, and
the kernel is skew, `K(y, x)ᵀ = -K(x, y)`. The entries depend continuously on `f`, `g`, their
derivatives and `γ`.

For the Gaussian orthogonal ensemble of even size `N = 2m > 0` the functions are the Hermite
functions of index `N` and `N - 1` in the edge scaling and `γ` is half the integral of the first
one; in the limit `f = g = Ai` and `γ = 1`, which gives the matrix Airy kernel
`TauCeti.goeAiryKernel`.

## Main definitions

* `TauCeti.tailSkewKernel`: the matrix kernel.

## Main results

* `TauCeti.hasDerivAt_tailSkewKernel_zero_one`: for differentiable `f` and `g` which decay
  superexponentially together with their derivatives, the upper left entry is the derivative of the
  upper right one in the second variable.
* `TauCeti.tailSkewKernel_apply_one_one_eq_integral`: for superexponentially decaying `f` and `g`
  the lower right entry is, apart from its jump on the diagonal, a primitive of the upper right one
  in the first variable.
* `TauCeti.tailSkewKernel_transpose`: the kernel is skew, for differentiable `f` and `g` which decay
  superexponentially together with their derivatives.
* `Measurable.tailSkewKernel`: for measurable `f` and `g` the entries are measurable.
* `TauCeti.exists_forall_norm_tailSkewKernel_le`: the entries are bounded on compact sets, for `f`
  and `g` which decay superexponentially together with their derivatives.
* `TauCeti.tendstoLocallyUniformly_tailSkewKernel_of_ne`: if `F n → f` and `G n → g`, each with a
  common exponential tail of positive rate, and `γ n → γ`, then the entries of the kernels other
  than the upper left one converge locally uniformly. The two rates may be different.
* `TauCeti.tendstoLocallyUniformly_tailSkewKernel_zero_zero`,
  `TauCeti.tendstoLocallyUniformly_tailSkewKernel`: if moreover the derivatives of `F n` and `G n`
  converge to those of `f` and `g`, each with a common exponential tail of any positive rate, then
  the upper left entry, and hence every entry, converges locally uniformly.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.9.
* C. A. Tracy, H. Widom, *Matrix kernels for the Gaussian orthogonal and symplectic ensembles*,
  Ann. Inst. Fourier 55 (2005), 2197–2207.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace TauCeti

variable {f g : ℝ → ℝ} {γ : ℝ}

/-- The **matrix kernel of two functions `f`, `g` on half-lines** and a number `γ`. For arbitrary
`f` and `g` the entries are defined by closed forms in the inner products of the translates
`TauCeti.tailTranslate` in `L²(0, ∞)`, where a translate which is not square-integrable on `(0, ∞)`
is replaced by `0`. Their meaning requires hypotheses on `f` and `g`.

* If `f` and `g` decay superexponentially, then the upper right entry is
  `S(x, y) = ½ ∫₀^∞ (g(x + t) f(y + t) + f(x + t) g(y + t)) dt + ½ g(x) (γ - ∫_y^∞ f)`, the lower
  left one is `-S(y, x)`, and the lower right one is `∫_y^x S(t, y) dt - sign(x - y) / 2`
  (`TauCeti.tailSkewKernel_apply_one_one_eq_integral`).
* If `f` and `g` are moreover differentiable and their derivatives decay superexponentially, then
  the upper left entry is `∂_y S(x, y)` (`TauCeti.hasDerivAt_tailSkewKernel_zero_one`) and the
  kernel is skew, `K(y, x)ᵀ = -K(x, y)` (`TauCeti.tailSkewKernel_transpose`). -/
def tailSkewKernel (f g : ℝ → ℝ) (γ x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(⟪tailTranslate g x, tailTranslate (deriv f) y⟫ +
        ⟪tailTranslate f x, tailTranslate (deriv g) y⟫ + g x * f y) / 2,
    (⟪tailTranslate g x, tailTranslate f y⟫ + ⟪tailTranslate f x, tailTranslate g y⟫ +
        g x * (γ - ∫ t in Ioi y, f t)) / 2;
    -(⟪tailTranslate g y, tailTranslate f x⟫ + ⟪tailTranslate f y, tailTranslate g x⟫ +
        g y * (γ - ∫ t in Ioi x, f t)) / 2,
    (γ * ((∫ t in Ioi y, g t) - ∫ t in Ioi x, g t) + (∫ t in Ioi x, g t) * (∫ t in Ioi y, f t) -
        ⟪tailTranslate (fun s ↦ ∫ t in Ioi s, g t) x, tailTranslate f y⟫ -
        ⟪tailTranslate (fun s ↦ ∫ t in Ioi s, f t) x, tailTranslate g y⟫) / 2 -
      (SignType.sign (x - y) : ℝ) / 2]

/-- The defining formula of `TauCeti.tailSkewKernel`. -/
theorem tailSkewKernel_def (f g : ℝ → ℝ) (γ x y : ℝ) : tailSkewKernel f g γ x y =
    !![(⟪tailTranslate g x, tailTranslate (deriv f) y⟫ +
          ⟪tailTranslate f x, tailTranslate (deriv g) y⟫ + g x * f y) / 2,
      (⟪tailTranslate g x, tailTranslate f y⟫ + ⟪tailTranslate f x, tailTranslate g y⟫ +
          g x * (γ - ∫ t in Ioi y, f t)) / 2;
      -(⟪tailTranslate g y, tailTranslate f x⟫ + ⟪tailTranslate f y, tailTranslate g x⟫ +
          g y * (γ - ∫ t in Ioi x, f t)) / 2,
      (γ * ((∫ t in Ioi y, g t) - ∫ t in Ioi x, g t) +
          (∫ t in Ioi x, g t) * (∫ t in Ioi y, f t) -
          ⟪tailTranslate (fun s ↦ ∫ t in Ioi s, g t) x, tailTranslate f y⟫ -
          ⟪tailTranslate (fun s ↦ ∫ t in Ioi s, f t) x, tailTranslate g y⟫) / 2 -
        (SignType.sign (x - y) : ℝ) / 2] := (rfl)

/-- The upper left entry of `TauCeti.tailSkewKernel`. -/
theorem tailSkewKernel_apply_zero_zero (f g : ℝ → ℝ) (γ x y : ℝ) :
    tailSkewKernel f g γ x y 0 0 = (⟪tailTranslate g x, tailTranslate (deriv f) y⟫ +
      ⟪tailTranslate f x, tailTranslate (deriv g) y⟫ + g x * f y) / 2 := (rfl)

/-- The upper right entry of `TauCeti.tailSkewKernel`. -/
theorem tailSkewKernel_apply_zero_one (f g : ℝ → ℝ) (γ x y : ℝ) :
    tailSkewKernel f g γ x y 0 1 = (⟪tailTranslate g x, tailTranslate f y⟫ +
      ⟪tailTranslate f x, tailTranslate g y⟫ + g x * (γ - ∫ t in Ioi y, f t)) / 2 := (rfl)

/-- The lower left entry of `TauCeti.tailSkewKernel` is the negative of the upper right one with the
variables exchanged. -/
@[simp]
theorem tailSkewKernel_apply_one_zero (f g : ℝ → ℝ) (γ x y : ℝ) :
    tailSkewKernel f g γ x y 1 0 = -tailSkewKernel f g γ y x 0 1 := by
  rw [tailSkewKernel_apply_zero_one, ← neg_div]
  rfl

/-- The lower right entry of `TauCeti.tailSkewKernel`. -/
theorem tailSkewKernel_apply_one_one (f g : ℝ → ℝ) (γ x y : ℝ) :
    tailSkewKernel f g γ x y 1 1 = (γ * ((∫ t in Ioi y, g t) - ∫ t in Ioi x, g t) +
        (∫ t in Ioi x, g t) * (∫ t in Ioi y, f t) -
        ⟪tailTranslate (fun s ↦ ∫ t in Ioi s, g t) x, tailTranslate f y⟫ -
        ⟪tailTranslate (fun s ↦ ∫ t in Ioi s, f t) x, tailTranslate g y⟫) / 2 -
      (SignType.sign (x - y) : ℝ) / 2 := (rfl)

/-! ### Relations between the entries -/

section Entries

variable (hf : SuperexponentialDecay f) (hg : SuperexponentialDecay g)
include hf hg

/-- For differentiable `f` and `g` which decay superexponentially together with their derivatives,
the upper left entry is the derivative of the upper right one in the second variable. -/
theorem hasDerivAt_tailSkewKernel_zero_one (hfd : Differentiable ℝ f) (hgd : Differentiable ℝ g)
    (hf' : SuperexponentialDecay (deriv f)) (hg' : SuperexponentialDecay (deriv g)) (γ x y : ℝ) :
    HasDerivAt (fun y ↦ tailSkewKernel f g γ x y 0 1) (tailSkewKernel f g γ x y 0 0) y := by
  have hF := hf.hasDerivAt_tailTranslate hf' (fun x ↦ (hfd x).hasDerivAt) y
  have hG := hg.hasDerivAt_tailTranslate hg' (fun x ↦ (hgd x).hasDerivAt) y
  have h := ((((hasDerivAt_const y (tailTranslate g x)).inner ℝ hF).add
    ((hasDerivAt_const y (tailTranslate f x)).inner ℝ hG)).add
      (((hf.hasDerivAt_integral_Ioi y).const_sub γ).const_mul (g x))).div_const 2
  simp only [tailSkewKernel_apply_zero_one, tailSkewKernel_apply_zero_zero]
  refine h.congr_deriv ?_
  simp

/-- The closed form of the lower right entry without its jump has the upper right entry as its
derivative in the first variable. -/
private theorem hasDerivAt_tailSkewKernel_one_one_add_sign (γ x y : ℝ) :
    HasDerivAt (fun x ↦ tailSkewKernel f g γ x y 1 1 + (SignType.sign (x - y) : ℝ) / 2)
      (tailSkewKernel f g γ x y 0 1) x := by
  have h := (((((hg.hasDerivAt_integral_Ioi x).const_sub (∫ t in Ioi y, g t)).const_mul γ).add
    ((hg.hasDerivAt_integral_Ioi x).mul_const (∫ t in Ioi y, f t))).sub
      ((hg.hasDerivAt_tailTranslate_integral_Ioi x).inner ℝ
        (hasDerivAt_const x (tailTranslate f y)))).sub
          ((hf.hasDerivAt_tailTranslate_integral_Ioi x).inner ℝ
            (hasDerivAt_const x (tailTranslate g y))) |>.div_const 2
  simp only [tailSkewKernel_apply_one_one, sub_add_cancel]
  refine h.congr_deriv ?_
  rw [tailSkewKernel_apply_zero_one]
  simp only [inner_zero_right, inner_neg_left]
  ring

/-- For superexponentially decaying `f` and `g` the upper right entry is continuous. -/
theorem continuous_tailSkewKernel_zero_one (γ : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ tailSkewKernel f g γ p.1 p.2 0 1 := by
  have hF := hf.continuous_tailTranslate
  have hG := hg.continuous_tailTranslate
  simp only [tailSkewKernel_apply_zero_one]
  exact ((((hG.comp continuous_fst).inner (hF.comp continuous_snd)).add
    ((hF.comp continuous_fst).inner (hG.comp continuous_snd))).add
      ((hg.continuous.comp continuous_fst).mul
        (continuous_const.sub (hf.integral_Ioi.continuous.comp continuous_snd)))).div_const 2

/-- **The lower right entry is a primitive of the upper right one** in the first variable, apart
from its jump on the diagonal: `K(x, y)₁₁ = ∫_y^x K(t, y)₀₁ dt - sign(x - y) / 2` for
superexponentially decaying `f` and `g`. -/
theorem tailSkewKernel_apply_one_one_eq_integral (γ x y : ℝ) : tailSkewKernel f g γ x y 1 1 =
    (∫ t in y..x, tailSkewKernel f g γ t y 0 1) - (SignType.sign (x - y) : ℝ) / 2 := by
  have hc : Continuous fun t ↦ tailSkewKernel f g γ t y 0 1 := by
    simpa only [Function.comp_def, id_eq] using
      (continuous_tailSkewKernel_zero_one hf hg γ).comp (continuous_id.prodMk continuous_const)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ tailSkewKernel f g γ t y 1 1 + (SignType.sign (t - y) : ℝ) / 2)
    (f' := fun t ↦ tailSkewKernel f g γ t y 0 1)
    (fun t _ ↦ hasDerivAt_tailSkewKernel_one_one_add_sign hf hg γ t y) (hc.intervalIntegrable y x)
  -- the closed form vanishes on the diagonal
  have h1 : tailSkewKernel f g γ y y 1 1 = 0 := by
    have h0 := hg.inner_tailTranslate_integral_Ioi_add hf y y
    rw [real_inner_comm (tailTranslate (fun s ↦ ∫ t in Ioi s, f t) y)] at h0
    rw [tailSkewKernel_apply_one_one, sub_self y, sign_zero, SignType.coe_zero]
    linarith
  rw [hI, h1, sub_self y, sign_zero, SignType.coe_zero]
  ring

/-- For differentiable `f` and `g` which decay superexponentially together with their derivatives,
the matrix kernel is skew: `K(y, x)ᵀ = -K(x, y)`. -/
theorem tailSkewKernel_transpose (hfd : Differentiable ℝ f) (hgd : Differentiable ℝ g)
    (hf' : SuperexponentialDecay (deriv f)) (hg' : SuperexponentialDecay (deriv g)) (γ x y : ℝ) :
    (tailSkewKernel f g γ y x)ᵀ = -tailSkewKernel f g γ x y := by
  ext σ τ
  rw [transpose_apply, Matrix.neg_apply]
  fin_cases σ <;> fin_cases τ <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h₁ := hg.inner_tailTranslate_add_inner_tailTranslate hg' hf hf'
      (fun x ↦ (hgd x).hasDerivAt) (fun x ↦ (hfd x).hasDerivAt) x y
    have h₂ := hg.inner_tailTranslate_add_inner_tailTranslate hg' hf hf'
      (fun x ↦ (hgd x).hasDerivAt) (fun x ↦ (hfd x).hasDerivAt) y x
    rw [real_inner_comm] at h₁ h₂
    simp only [tailSkewKernel_apply_zero_zero]
    linarith
  · exact tailSkewKernel_apply_one_zero f g γ y x
  · rw [tailSkewKernel_apply_one_zero, neg_neg]
  · have h₁ := hg.inner_tailTranslate_integral_Ioi_add hf x y
    have h₂ := hg.inner_tailTranslate_integral_Ioi_add hf y x
    rw [real_inner_comm (tailTranslate (fun s ↦ ∫ t in Ioi s, f t) _) (tailTranslate g _)] at h₁ h₂
    rw [tailSkewKernel_apply_one_one, tailSkewKernel_apply_one_one, sign_sub_div_two_swap y x]
    linarith

end Entries

/-! ### Regularity of the entries -/

/-- For measurable `f` and `g` the entries of the matrix kernel are measurable. Neither decay of
`f` and `g` nor regularity of their derivatives is needed. -/
protected theorem _root_.Measurable.tailSkewKernel (hf : Measurable f) (hg : Measurable g) (γ : ℝ)
    (σ τ : Fin 2) : Measurable fun p : ℝ × ℝ ↦ tailSkewKernel f g γ p.1 p.2 σ τ := by
  have hF := (hf.stronglyMeasurable.integral_Ioi (μ := volume)).measurable
  have hG := (hg.stronglyMeasurable.integral_Ioi (μ := volume)).measurable
  have h01 : Measurable fun p : ℝ × ℝ ↦ tailSkewKernel f g γ p.1 p.2 0 1 := by
    simp only [tailSkewKernel_apply_zero_one]
    exact (((hg.inner_tailTranslate_tailTranslate hf).add
      (hf.inner_tailTranslate_tailTranslate hg)).add ((hg.comp measurable_fst).mul
        ((hF.comp measurable_snd).const_sub γ))).div_const 2
  fin_cases σ <;> fin_cases τ <;> simp only [Fin.zero_eta, Fin.mk_one,
    tailSkewKernel_apply_one_zero]
  · simp only [tailSkewKernel_apply_zero_zero]
    exact (((hg.inner_tailTranslate_tailTranslate (measurable_deriv f)).add
      (hf.inner_tailTranslate_tailTranslate (measurable_deriv g))).add
        ((hg.comp measurable_fst).mul (hf.comp measurable_snd))).div_const 2
  · exact h01
  · exact (h01.comp measurable_swap).neg
  · simp only [tailSkewKernel_apply_one_one]
    exact (((((((hG.comp measurable_snd).sub (hG.comp measurable_fst)).const_mul γ).add
      ((hG.comp measurable_fst).mul (hF.comp measurable_snd))).sub
        (hG.inner_tailTranslate_tailTranslate hf)).sub
          (hF.inner_tailTranslate_tailTranslate hg)).div_const 2).sub measurable_sign_sub_div_two

section Regularity

variable (hf : SuperexponentialDecay f) (hg : SuperexponentialDecay g)
include hf hg

/-- If `f`, `g` and their derivatives decay superexponentially, then the upper left entry is
continuous. -/
theorem continuous_tailSkewKernel_zero_zero (hf' : SuperexponentialDecay (deriv f))
    (hg' : SuperexponentialDecay (deriv g)) (γ : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ tailSkewKernel f g γ p.1 p.2 0 0 := by
  simp only [tailSkewKernel_apply_zero_zero]
  exact ((((hg.continuous_tailTranslate.comp continuous_fst).inner
    (hf'.continuous_tailTranslate.comp continuous_snd)).add
      ((hf.continuous_tailTranslate.comp continuous_fst).inner
        (hg'.continuous_tailTranslate.comp continuous_snd))).add
          ((hg.continuous.comp continuous_fst).mul
            (hf.continuous.comp continuous_snd))).div_const 2

/-- For superexponentially decaying `f` and `g` the lower right entry is continuous apart from its
jump `-sign(x - y) / 2` on the diagonal. -/
theorem continuous_tailSkewKernel_one_one_add_sign (γ : ℝ) : Continuous fun p : ℝ × ℝ ↦
    tailSkewKernel f g γ p.1 p.2 1 1 + (SignType.sign (p.1 - p.2) : ℝ) / 2 := by
  have hf₀ := hf.integral_Ioi
  have hg₀ := hg.integral_Ioi
  simp only [tailSkewKernel_apply_one_one, sub_add_cancel]
  exact (((((hg₀.continuous.comp continuous_snd).sub
    (hg₀.continuous.comp continuous_fst)).const_mul γ).add
      ((hg₀.continuous.comp continuous_fst).mul (hf₀.continuous.comp continuous_snd))).sub
        ((hg₀.continuous_tailTranslate.comp continuous_fst).inner
          (hf.continuous_tailTranslate.comp continuous_snd))).sub
            ((hf₀.continuous_tailTranslate.comp continuous_fst).inner
              (hg.continuous_tailTranslate.comp continuous_snd)) |>.div_const 2

/-- If `f`, `g` and their derivatives decay superexponentially, then the entries of the matrix
kernel have a common bound on `[-R, R]²`. -/
theorem exists_forall_norm_tailSkewKernel_le (hf' : SuperexponentialDecay (deriv f))
    (hg' : SuperexponentialDecay (deriv g)) (γ R : ℝ) :
    ∃ C, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ σ τ, ‖tailSkewKernel f g γ x y σ τ‖ ≤ C := by
  have hQ : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₁, h₁⟩ := hQ.exists_bound_of_continuousOn
    (continuous_tailSkewKernel_zero_zero hf hg hf' hg' γ).continuousOn
  obtain ⟨C₂, h₂⟩ := hQ.exists_bound_of_continuousOn
    (continuous_tailSkewKernel_zero_one hf hg γ).continuousOn
  obtain ⟨C₃, h₃⟩ := hQ.exists_bound_of_continuousOn
    (continuous_tailSkewKernel_one_one_add_sign hf hg γ).continuousOn
  refine ⟨max C₁ (max C₂ (C₃ + 1 / 2)), fun x hx y hy σ τ ↦ ?_⟩
  fin_cases σ <;> fin_cases τ <;> simp only [Fin.zero_eta, Fin.mk_one,
    tailSkewKernel_apply_one_zero, norm_neg, le_max_iff]
  · exact .inl (h₁ (x, y) ⟨hx, hy⟩)
  · exact .inr (.inl (h₂ (x, y) ⟨hx, hy⟩))
  · exact .inr (.inl (h₂ (y, x) ⟨hy, hx⟩))
  · -- the jump on the diagonal is at most `1 / 2`
    rw [← add_sub_cancel_right (tailSkewKernel f g γ x y 1 1) ((SignType.sign (x - y) : ℝ) / 2)]
    exact .inr (.inr ((norm_sub_le _ _).trans
      (add_le_add (h₃ (x, y) ⟨hx, hy⟩) (abs_sign_div_two_le _))))

end Regularity

/-! ### Convergence -/

section Convergence

variable {ι : Type*} {l : Filter ι} {a b a' b' : ℝ} {F G : ι → ℝ → ℝ} {Γ : ι → ℝ}

/-- Joint convergence of the upper right entry. -/
private theorem tendsto_tailSkewKernel_zero_one (ha : 0 < a) (hb : 0 < b)
    (hF : TendstoExpTail a F f l) (hG : TendstoExpTail b G g l) (hΓ : Tendsto Γ l (𝓝 γ))
    (x y : ℝ) :
    Tendsto (fun p : ι × (ℝ × ℝ) ↦ tailSkewKernel (F p.1) (G p.1) (Γ p.1) p.2.1 p.2.2 0 1)
      (l ×ˢ 𝓝 (x, y)) (𝓝 (tailSkewKernel f g γ x y 0 1)) := by
  simp only [tailSkewKernel_apply_zero_one]
  exact (((hG.tendsto_inner_tailTranslate_tailTranslate hb ha hF x y).add
    (hF.tendsto_inner_tailTranslate_tailTranslate ha hb hG x y)).add
    ((hG.tendsto_fst x y).mul ((hΓ.comp Filter.tendsto_fst).sub
      ((hF.integral_Ioi ha).tendsto_snd x y)))).div_const 2

/-- Joint convergence of the lower right entry without its jump on the diagonal. -/
private theorem tendsto_tailSkewKernel_one_one_add_sign (ha : 0 < a) (hb : 0 < b)
    (hF : TendstoExpTail a F f l) (hG : TendstoExpTail b G g l) (hΓ : Tendsto Γ l (𝓝 γ))
    (x y : ℝ) :
    Tendsto (fun p : ι × (ℝ × ℝ) ↦ tailSkewKernel (F p.1) (G p.1) (Γ p.1) p.2.1 p.2.2 1 1 +
        (SignType.sign (p.2.1 - p.2.2) : ℝ) / 2) (l ×ˢ 𝓝 (x, y))
      (𝓝 (tailSkewKernel f g γ x y 1 1 + (SignType.sign (x - y) : ℝ) / 2)) := by
  have hFi := hF.integral_Ioi ha
  have hGi := hG.integral_Ioi hb
  simp only [tailSkewKernel_apply_one_one, sub_add_cancel]
  exact ((((hΓ.comp Filter.tendsto_fst).mul ((hGi.tendsto_snd x y).sub (hGi.tendsto_fst x y))).add
    ((hGi.tendsto_fst x y).mul (hFi.tendsto_snd x y))).sub
      (hGi.tendsto_inner_tailTranslate_tailTranslate hb ha hF x y)).sub
      (hFi.tendsto_inner_tailTranslate_tailTranslate ha hb hG x y) |>.div_const 2

/-- **Locally uniform convergence of the upper left entry.** If `F n → f` and `G n → g`, each
with a common exponential tail, and if the derivatives converge in the same way, `(F n)' → f'` and
`(G n)' → g'`, then the upper left entry of `tailSkewKernel (F n) (G n) (γ n)` converges to that of
`tailSkewKernel f g γ`, uniformly on compact subsets of `ℝ²`. The rates of the four tails are
arbitrary positive numbers. This entry does not depend on the numbers `γ n` and `γ`, which are
arbitrary. -/
theorem tendstoLocallyUniformly_tailSkewKernel_zero_zero (ha : 0 < a) (hb : 0 < b)
    (ha' : 0 < a') (hb' : 0 < b') (hF : TendstoExpTail a F f l) (hG : TendstoExpTail b G g l)
    (hF' : TendstoExpTail a' (fun n ↦ deriv (F n)) (deriv f) l)
    (hG' : TendstoExpTail b' (fun n ↦ deriv (G n)) (deriv g) l) (Γ : ι → ℝ) (γ : ℝ) :
    TendstoLocallyUniformly (fun n (p : ℝ × ℝ) ↦ tailSkewKernel (F n) (G n) (Γ n) p.1 p.2 0 0)
      (fun p ↦ tailSkewKernel f g γ p.1 p.2 0 0) l := by
  simp only [tailSkewKernel_apply_zero_zero]
  exact tendstoLocallyUniformly_of_forall_tendsto_prod_nhds fun p ↦
    (((hG.tendsto_inner_tailTranslate_tailTranslate hb ha' hF' p.1 p.2).add
      (hF.tendsto_inner_tailTranslate_tailTranslate ha hb' hG' p.1 p.2)).add
      ((hG.tendsto_fst p.1 p.2).mul (hF.tendsto_snd p.1 p.2))).div_const 2

/-- **Locally uniform convergence of the other entries.** If `F n → f` and `G n → g`, each with a
common exponential tail, and if `γ n → γ`, then every entry of `tailSkewKernel (F n) (G n) (γ n)`
other than the upper left one converges to that of `tailSkewKernel f g γ`, uniformly on compact
subsets of `ℝ²`. The rates of the two tails are arbitrary positive numbers, and nothing is assumed
about the derivatives. -/
theorem tendstoLocallyUniformly_tailSkewKernel_of_ne (ha : 0 < a) (hb : 0 < b)
    (hF : TendstoExpTail a F f l) (hG : TendstoExpTail b G g l) (hΓ : Tendsto Γ l (𝓝 γ))
    {σ τ : Fin 2} (hστ : (σ, τ) ≠ (0, 0)) :
    TendstoLocallyUniformly (fun n (p : ℝ × ℝ) ↦ tailSkewKernel (F n) (G n) (Γ n) p.1 p.2 σ τ)
      (fun p ↦ tailSkewKernel f g γ p.1 p.2 σ τ) l := by
  have h01 := tendsto_tailSkewKernel_zero_one ha hb hF hG hΓ
  fin_cases σ <;> fin_cases τ <;> simp only [Fin.zero_eta, Fin.mk_one,
    tailSkewKernel_apply_one_zero]
  · exact absurd rfl hστ
  · exact tendstoLocallyUniformly_of_forall_tendsto_prod_nhds fun p ↦ h01 p.1 p.2
  · exact tendstoLocallyUniformly_of_forall_tendsto_prod_nhds fun p ↦ ((h01 p.2 p.1).comp
      (tendsto_id.prodMap (continuous_swap.tendsto p))).neg
  · -- the jumps on the diagonal agree, so it suffices to compare the continuous parts
    have h := tendstoLocallyUniformly_of_forall_tendsto_prod_nhds
      (F := fun n (p : ℝ × ℝ) ↦ tailSkewKernel (F n) (G n) (Γ n) p.1 p.2 1 1 +
        (SignType.sign (p.1 - p.2) : ℝ) / 2)
      (f := fun p ↦ tailSkewKernel f g γ p.1 p.2 1 1 + (SignType.sign (p.1 - p.2) : ℝ) / 2)
      fun p ↦ tendsto_tailSkewKernel_one_one_add_sign ha hb hF hG hΓ p.1 p.2
    rw [Metric.tendstoLocallyUniformly_iff] at h ⊢
    simpa only [dist_add_right] using h

/-- **Locally uniform convergence of the matrix kernels.** If `F n → f` and `G n → g`, each with a
common exponential tail, if the derivatives converge in the same way, `(F n)' → f'` and
`(G n)' → g'`, and if `γ n → γ`, then every entry of `tailSkewKernel (F n) (G n) (γ n)` converges to
that of `tailSkewKernel f g γ`, uniformly on compact subsets of `ℝ²`. The rates of the four tails
are arbitrary positive numbers. -/
theorem tendstoLocallyUniformly_tailSkewKernel (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') (hF : TendstoExpTail a F f l) (hG : TendstoExpTail b G g l)
    (hF' : TendstoExpTail a' (fun n ↦ deriv (F n)) (deriv f) l)
    (hG' : TendstoExpTail b' (fun n ↦ deriv (G n)) (deriv g) l) (hΓ : Tendsto Γ l (𝓝 γ))
    (σ τ : Fin 2) :
    TendstoLocallyUniformly (fun n (p : ℝ × ℝ) ↦ tailSkewKernel (F n) (G n) (Γ n) p.1 p.2 σ τ)
      (fun p ↦ tailSkewKernel f g γ p.1 p.2 σ τ) l := by
  by_cases h : (σ, τ) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 h
    exact tendstoLocallyUniformly_tailSkewKernel_zero_zero ha hb ha' hb' hF hG hF' hG' Γ γ
  · exact tendstoLocallyUniformly_tailSkewKernel_of_ne ha hb hF hG hΓ h

end Convergence

end TauCeti
