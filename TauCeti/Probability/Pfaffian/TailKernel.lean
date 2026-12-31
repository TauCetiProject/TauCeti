/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Function.L2Space.TailConvergence
import Mathlib.Analysis.InnerProductSpace.Calculus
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
of `f`, `g`, their derivatives and their tail integrals. The closed forms show that the kernel is
skew, `K(y, x)ᵀ = -K(x, y)`, and that its entries depend continuously on `f`, `g` and `γ`.

For the Gaussian orthogonal ensemble of size `N = 2m` the functions are the Hermite functions of
index `N` and `N - 1` in the edge scaling and `γ` is half the integral of the first one; in the
limit `f = g = Ai` and `γ = 1`, which gives the matrix Airy kernel `TauCeti.goeAiryKernel`.

## Main definitions

* `TauCeti.tailSkewKernel`: the matrix kernel.

## Main results

* `TauCeti.hasDerivAt_tailSkewKernel_zero_one`: the upper left entry is the derivative of the upper
  right one in the second variable.
* `TauCeti.tailSkewKernel_apply_one_one_eq_integral`: apart from its jump on the diagonal, the lower
  right entry is a primitive of the upper right one in the first variable.
* `TauCeti.tailSkewKernel_transpose`: the kernel is skew.
* `TauCeti.tendstoLocallyUniformly_tailSkewKernel`: if `F n → f` and `G n → g`, together with their
  derivatives, with common exponential tails, and `γ n → γ`, then the kernels converge locally
  uniformly.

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

/-- The **skew matrix kernel of two functions `f`, `g` on half-lines** and a number `γ`: with
`S(x, y) = ½ ∫₀^∞ (g(x + t) f(y + t) + f(x + t) g(y + t)) dt + ½ g(x) (γ - ∫_y^∞ f)` it is
`K(x, y) = !![∂_y S(x, y), S(x, y); -S(y, x), ∫_y^x S(t, y) dt - sign(x - y) / 2]`, where the
diagonal entries are given by their closed forms. -/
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

/-- The upper left entry is the derivative of the upper right one in the second variable. -/
theorem hasDerivAt_tailSkewKernel_zero_one (hfd : Differentiable ℝ f) (hgd : Differentiable ℝ g)
    (hf' : SuperexponentialDecay (deriv f)) (hg' : SuperexponentialDecay (deriv g)) (γ x y : ℝ) :
    HasDerivAt (fun y ↦ tailSkewKernel f g γ x y 0 1) (tailSkewKernel f g γ x y 0 0) y := by
  have hF := hf.hasDerivAt_tailTranslate hf' (fun x ↦ (hfd x).hasDerivAt) y
  have hG := hg.hasDerivAt_tailTranslate hg' (fun x ↦ (hgd x).hasDerivAt) y
  have h := ((((hasDerivAt_const y (tailTranslate g x)).inner ℝ hF).add
    ((hasDerivAt_const y (tailTranslate f x)).inner ℝ hG)).add
      (((hf.hasDerivAt_integral_Ioi y).const_sub γ).const_mul (g x))).div_const 2
  refine h.congr_deriv ?_
  rw [tailSkewKernel_apply_zero_zero]
  simp

/-- Integration by parts for the translates of the tail integrals of `f` and `g`. -/
private theorem inner_tailTranslate_integral_Ioi_add (x y : ℝ) :
    ⟪tailTranslate (fun s ↦ ∫ t in Ioi s, g t) x, tailTranslate f y⟫ +
      ⟪tailTranslate g x, tailTranslate (fun s ↦ ∫ t in Ioi s, f t) y⟫ =
        (∫ t in Ioi x, g t) * ∫ t in Ioi y, f t := by
  have h := hg.integral_Ioi.inner_tailTranslate_add_inner_tailTranslate hg.neg hf.integral_Ioi
    hf.neg hg.hasDerivAt_integral_Ioi hf.hasDerivAt_integral_Ioi x y
  have hneg {u : ℝ → ℝ} (t : ℝ) : tailTranslate (fun s ↦ -u s) t = -tailTranslate u t := by
    simpa only [neg_one_mul, neg_one_smul] using tailTranslate_const_mul u (-1) t
  rw [hneg, hneg, inner_neg_left, inner_neg_right] at h
  linarith

/-- The closed form of the lower right entry without its jump has the upper right entry as its
derivative in the first variable. -/
private theorem hasDerivAt_tailSkewKernel_one_one_add_sign (γ x y : ℝ) :
    HasDerivAt (fun x ↦ tailSkewKernel f g γ x y 1 1 + (SignType.sign (x - y) : ℝ) / 2)
      (tailSkewKernel f g γ x y 0 1) x := by
  have hP {u : ℝ → ℝ} (hu : SuperexponentialDecay u) :
      HasDerivAt (tailTranslate fun s ↦ ∫ t in Ioi s, u t) (-tailTranslate u x) x := by
    refine (hu.integral_Ioi.hasDerivAt_tailTranslate hu.neg hu.hasDerivAt_integral_Ioi
      x).congr_deriv ?_
    simpa only [neg_one_mul, neg_one_smul] using tailTranslate_const_mul u (-1) x
  have h := (((((hg.hasDerivAt_integral_Ioi x).const_sub (∫ t in Ioi y, g t)).const_mul γ).add
    ((hg.hasDerivAt_integral_Ioi x).mul_const (∫ t in Ioi y, f t))).sub
      ((hP hg).inner ℝ (hasDerivAt_const x (tailTranslate f y)))).sub
        ((hP hf).inner ℝ (hasDerivAt_const x (tailTranslate g y))) |>.div_const 2
  simp only [tailSkewKernel_apply_one_one, sub_add_cancel]
  refine h.congr_deriv ?_
  rw [tailSkewKernel_apply_zero_one]
  simp only [inner_zero_right, inner_neg_left]
  ring

/-- The upper right entry is continuous. -/
theorem continuous_tailSkewKernel_zero_one (γ : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ tailSkewKernel f g γ p.1 p.2 0 1 := by
  have hF := hf.continuous_tailTranslate
  have hG := hg.continuous_tailTranslate
  exact ((((hG.comp continuous_fst).inner (hF.comp continuous_snd)).add
    ((hF.comp continuous_fst).inner (hG.comp continuous_snd))).add
      ((hg.continuous.comp continuous_fst).mul
        (continuous_const.sub (hf.integral_Ioi.continuous.comp continuous_snd)))).div_const 2

/-- **The lower right entry is a primitive of the upper right one** in the first variable, apart
from its jump on the diagonal: `K(x, y)₁₁ = ∫_y^x K(t, y)₀₁ dt - sign(x - y) / 2`. -/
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
    have h0 := inner_tailTranslate_integral_Ioi_add hf hg y y
    rw [real_inner_comm (tailTranslate (fun s ↦ ∫ t in Ioi s, f t) y)] at h0
    rw [tailSkewKernel_apply_one_one, sub_self y, sign_zero, SignType.coe_zero]
    linarith
  rw [hI, h1, sub_self y, sign_zero, SignType.coe_zero]
  ring

/-- The matrix kernel is skew: `K(y, x)ᵀ = -K(x, y)`. -/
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
  · have h₁ := inner_tailTranslate_integral_Ioi_add hf hg x y
    have h₂ := inner_tailTranslate_integral_Ioi_add hf hg y x
    rw [real_inner_comm (tailTranslate (fun s ↦ ∫ t in Ioi s, f t) _) (tailTranslate g _)] at h₁ h₂
    rw [tailSkewKernel_apply_one_one, tailSkewKernel_apply_one_one, sign_sub_div_two_swap y x]
    linarith

end Entries

/-! ### Regularity of the entries -/

section Regularity

variable (hf : SuperexponentialDecay f) (hg : SuperexponentialDecay g)
include hf hg

/-- The upper left entry is continuous. -/
theorem continuous_tailSkewKernel_zero_zero (hf' : SuperexponentialDecay (deriv f))
    (hg' : SuperexponentialDecay (deriv g)) (γ : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ tailSkewKernel f g γ p.1 p.2 0 0 :=
  ((((hg.continuous_tailTranslate.comp continuous_fst).inner
    (hf'.continuous_tailTranslate.comp continuous_snd)).add
      ((hf.continuous_tailTranslate.comp continuous_fst).inner
        (hg'.continuous_tailTranslate.comp continuous_snd))).add
          ((hg.continuous.comp continuous_fst).mul
            (hf.continuous.comp continuous_snd))).div_const 2

/-- The lower right entry is continuous apart from its jump `-sign(x - y) / 2` on the diagonal. -/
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

/-- The entries of the matrix kernel are measurable. -/
theorem measurable_tailSkewKernel (hf' : SuperexponentialDecay (deriv f))
    (hg' : SuperexponentialDecay (deriv g)) (γ : ℝ) (σ τ : Fin 2) :
    Measurable fun p : ℝ × ℝ ↦ tailSkewKernel f g γ p.1 p.2 σ τ := by
  have h := continuous_tailSkewKernel_zero_one hf hg γ
  fin_cases σ <;> fin_cases τ <;> simp only [Fin.zero_eta, Fin.mk_one,
    tailSkewKernel_apply_one_zero]
  · exact (continuous_tailSkewKernel_zero_zero hf hg hf' hg' γ).measurable
  · exact h.measurable
  · exact (h.comp continuous_swap).neg.measurable
  · simpa only [Pi.sub_def, add_sub_cancel_right] using
      (continuous_tailSkewKernel_one_one_add_sign hf hg γ).measurable.sub
        measurable_sign_sub_div_two

end Regularity

/-! ### Convergence -/

section Convergence

variable {ι : Type*} {l : Filter ι} {a a' : ℝ} {F G : ι → ℝ → ℝ} {Γ : ι → ℝ}

/-- Joint convergence at the first of two points. -/
private theorem TendstoExpTail.tendsto_fst {u : ι → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu : TendstoExpTail a u u₀ l) (x y : ℝ) :
    Tendsto (fun p : ι × (ℝ × ℝ) ↦ u p.1 p.2.1) (l ×ˢ 𝓝 (x, y)) (𝓝 (u₀ x)) :=
  (hu.tendsto x).comp (tendsto_id.prodMap (continuous_fst.tendsto (x, y)))

/-- Joint convergence at the second of two points. -/
private theorem TendstoExpTail.tendsto_snd {u : ι → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu : TendstoExpTail a u u₀ l) (x y : ℝ) :
    Tendsto (fun p : ι × (ℝ × ℝ) ↦ u p.1 p.2.2) (l ×ˢ 𝓝 (x, y)) (𝓝 (u₀ y)) :=
  (hu.tendsto y).comp (tendsto_id.prodMap (continuous_snd.tendsto (x, y)))

/-- Joint convergence of the inner products of translates by two points. -/
private theorem TendstoExpTail.tendsto_inner {u v : ι → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} (ha : 0 < a)
    (ha' : 0 < a') (hu : TendstoExpTail a u u₀ l) (hv : TendstoExpTail a' v v₀ l) (x y : ℝ) :
    Tendsto (fun p : ι × (ℝ × ℝ) ↦ ⟪tailTranslate (u p.1) p.2.1, tailTranslate (v p.1) p.2.2⟫)
      (l ×ˢ 𝓝 (x, y)) (𝓝 ⟪tailTranslate u₀ x, tailTranslate v₀ y⟫) :=
  ((hu.tendsto_tailTranslate ha x).comp
    (tendsto_id.prodMap (continuous_fst.tendsto (x, y)))).inner
      ((hv.tendsto_tailTranslate ha' y).comp
        (tendsto_id.prodMap (continuous_snd.tendsto (x, y))))

/-- Joint convergence of the upper left entry. -/
private theorem tendsto_tailSkewKernel_zero_zero (ha : 0 < a) (ha' : 0 < a')
    (hF : TendstoExpTail a F f l) (hG : TendstoExpTail a G g l)
    (hF' : TendstoExpTail a' (fun n ↦ deriv (F n)) (deriv f) l)
    (hG' : TendstoExpTail a' (fun n ↦ deriv (G n)) (deriv g) l) (x y : ℝ) :
    Tendsto (fun p : ι × (ℝ × ℝ) ↦ tailSkewKernel (F p.1) (G p.1) (Γ p.1) p.2.1 p.2.2 0 0)
      (l ×ˢ 𝓝 (x, y)) (𝓝 (tailSkewKernel f g γ x y 0 0)) := by
  simp only [tailSkewKernel_apply_zero_zero]
  exact (((hG.tendsto_inner ha ha' hF' x y).add (hF.tendsto_inner ha ha' hG' x y)).add
    ((hG.tendsto_fst x y).mul (hF.tendsto_snd x y))).div_const 2

/-- Joint convergence of the upper right entry. -/
private theorem tendsto_tailSkewKernel_zero_one (ha : 0 < a) (hF : TendstoExpTail a F f l)
    (hG : TendstoExpTail a G g l) (hΓ : Tendsto Γ l (𝓝 γ)) (x y : ℝ) :
    Tendsto (fun p : ι × (ℝ × ℝ) ↦ tailSkewKernel (F p.1) (G p.1) (Γ p.1) p.2.1 p.2.2 0 1)
      (l ×ˢ 𝓝 (x, y)) (𝓝 (tailSkewKernel f g γ x y 0 1)) := by
  simp only [tailSkewKernel_apply_zero_one]
  exact (((hG.tendsto_inner ha ha hF x y).add (hF.tendsto_inner ha ha hG x y)).add
    ((hG.tendsto_fst x y).mul ((hΓ.comp Filter.tendsto_fst).sub
      ((hF.integral_Ioi ha).tendsto_snd x y)))).div_const 2

/-- Joint convergence of the lower right entry without its jump on the diagonal. -/
private theorem tendsto_tailSkewKernel_one_one_add_sign (ha : 0 < a)
    (hF : TendstoExpTail a F f l) (hG : TendstoExpTail a G g l) (hΓ : Tendsto Γ l (𝓝 γ))
    (x y : ℝ) :
    Tendsto (fun p : ι × (ℝ × ℝ) ↦ tailSkewKernel (F p.1) (G p.1) (Γ p.1) p.2.1 p.2.2 1 1 +
        (SignType.sign (p.2.1 - p.2.2) : ℝ) / 2) (l ×ˢ 𝓝 (x, y))
      (𝓝 (tailSkewKernel f g γ x y 1 1 + (SignType.sign (x - y) : ℝ) / 2)) := by
  have hFi := hF.integral_Ioi ha
  have hGi := hG.integral_Ioi ha
  simp only [tailSkewKernel_apply_one_one, sub_add_cancel]
  exact ((((hΓ.comp Filter.tendsto_fst).mul ((hGi.tendsto_snd x y).sub (hGi.tendsto_fst x y))).add
    ((hGi.tendsto_fst x y).mul (hFi.tendsto_snd x y))).sub (hGi.tendsto_inner ha ha hF x y)).sub
      (hFi.tendsto_inner ha ha hG x y) |>.div_const 2

/-- **Locally uniform convergence of the matrix kernels.** If `F n → f` and `G n → g` with a common
exponential tail, if the same holds for the derivatives, and if `γ n → γ`, then every entry of
`tailSkewKernel (F n) (G n) (γ n)` converges to that of `tailSkewKernel f g γ`, uniformly on compact
subsets of `ℝ²`. -/
theorem tendstoLocallyUniformly_tailSkewKernel (ha : 0 < a) (ha' : 0 < a')
    (hF : TendstoExpTail a F f l) (hG : TendstoExpTail a G g l)
    (hF' : TendstoExpTail a' (fun n ↦ deriv (F n)) (deriv f) l)
    (hG' : TendstoExpTail a' (fun n ↦ deriv (G n)) (deriv g) l) (hΓ : Tendsto Γ l (𝓝 γ))
    (σ τ : Fin 2) :
    TendstoLocallyUniformly (fun n (p : ℝ × ℝ) ↦ tailSkewKernel (F n) (G n) (Γ n) p.1 p.2 σ τ)
      (fun p ↦ tailSkewKernel f g γ p.1 p.2 σ τ) l := by
  have h01 := tendsto_tailSkewKernel_zero_one ha hF hG hΓ
  fin_cases σ <;> fin_cases τ <;> simp only [Fin.zero_eta, Fin.mk_one,
    tailSkewKernel_apply_one_zero]
  · exact tendstoLocallyUniformly_of_forall_tendsto_prod_nhds fun p ↦
      tendsto_tailSkewKernel_zero_zero ha ha' hF hG hF' hG' p.1 p.2
  · exact tendstoLocallyUniformly_of_forall_tendsto_prod_nhds fun p ↦ h01 p.1 p.2
  · exact tendstoLocallyUniformly_of_forall_tendsto_prod_nhds fun p ↦ ((h01 p.2 p.1).comp
      (tendsto_id.prodMap (continuous_swap.tendsto p))).neg
  · -- the jumps on the diagonal agree, so it suffices to compare the continuous parts
    have h := tendstoLocallyUniformly_of_forall_tendsto_prod_nhds
      (F := fun n (p : ℝ × ℝ) ↦ tailSkewKernel (F n) (G n) (Γ n) p.1 p.2 1 1 +
        (SignType.sign (p.1 - p.2) : ℝ) / 2)
      (f := fun p ↦ tailSkewKernel f g γ p.1 p.2 1 1 + (SignType.sign (p.1 - p.2) : ℝ) / 2)
      fun p ↦ tendsto_tailSkewKernel_one_one_add_sign ha hF hG hΓ p.1 p.2
    rw [Metric.tendstoLocallyUniformly_iff] at h ⊢
    simpa only [dist_add_right] using h

end Convergence

end TauCeti
