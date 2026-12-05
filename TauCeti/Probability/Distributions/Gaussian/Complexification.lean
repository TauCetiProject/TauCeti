/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.LinearAlgebra.Complex.Complexification
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Antilipschitz
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Distributions.Gaussian.LpSpan

/-!
# The Gaussian norm on the complexification of a real normed space

Let `X` be a real normed space, `γ₁, γ₂` independent standard real Gaussians and `0 < p < ∞`. On
the complexification `X_ℂ = X ⊕ i X` (`TauCeti.Complexification`) put

`Nₚ(x + i y) = ‖γ₁ x + γ₂ y‖_{Lᵖ} / cₚ`,  where `cₚ = ‖γ₁‖_{Lᵖ}`

(its value is `TauCeti.Probability.eLpNorm_id_gaussianReal`).

The law of `(γ₁, γ₂)` is the product `(gaussianReal 0 1).prod (gaussianReal 0 1)` on `ℝ × ℝ`,
which is invariant under rotations (`ProbabilityTheory.IsGaussian.map_rotation_eq_self`). Since
multiplying `x + i y` by `c = ‖c‖ e^{iθ}` replaces `(γ₁, γ₂)` by `‖c‖` times its rotation by `θ`,
this gives complex homogeneity, `Nₚ(c (x + i y)) = ‖c‖ Nₚ(x + i y)`, for every exponent. The
reflection `(γ₁, γ₂) ↦ (γ₁, -γ₂)` preserves the law as well, so `2 γ₁ x` is a sum of two random
vectors with the law of `γ₁ x + γ₂ y` and `γ₁ x - γ₂ y`; for `1 ≤ p < ∞`, Minkowski's inequality
then gives

`max (‖x‖, ‖y‖) ≤ Nₚ(x + i y) ≤ ‖x‖ + ‖y‖`.

Hence `Nₚ` is a complex norm on `X_ℂ` extending the norm of `X`
(`TauCeti.Complexification.gaussianPairNorm_ofReal`), equivalent to the product norm on `X × X`
and complete when `X` is. For `X = ℝ` it is the modulus of `x + i y`
(`TauCeti.Complexification.gaussianPairNorm_eq_sqrt_sq_add_sq`).

These Gaussian norms are the fibre norms used to complexify a bounded real operator on a Bochner
space `Lᵖ(μ; X)` without changing its norm: applied to the real Gaussian combinations
`γ₁ f + γ₂ g`, the operator acts coordinatewise and Fubini's theorem compares the resulting mixed
norms.

## Main definitions

* `TauCeti.Complexification.gaussianPairNorm p z`: the Gaussian norm `Nₚ(z)`.
* `TauCeti.Complexification.gaussianPairAddGroupNorm`: `Nₚ` as an `AddGroupNorm` on
  `TauCeti.Complexification X`, for `1 ≤ p < ∞`.

## Main results

* `TauCeti.Complexification.gaussianPairNorm_smul`: complex homogeneity.
* `TauCeti.Complexification.gaussianPairNorm_add_le`: the triangle inequality.
* `TauCeti.Complexification.norm_re_le_gaussianPairNorm`,
  `TauCeti.Complexification.norm_im_le_gaussianPairNorm` and
  `TauCeti.Complexification.gaussianPairNorm_le_norm_re_add_norm_im`: comparison with the
  coordinates.
* `TauCeti.Complexification.completeSpace_gaussianPairAddGroupNorm`: completeness.
* `TauCeti.Complexification.lintegral_eLpNorm_gaussianPair_rpow`: the mixed-norm identity
  `𝔼 ‖γ₁ f + γ₂ g‖_{Lᵖ(μ)} ^ p = cₚ ^ p ‖s ↦ Nₚ(f s + i g s)‖_{Lᵖ(μ)} ^ p`.
* `ContinuousLinearMap.eLpNorm_gaussianPairNorm_le` and
  `ContinuousLinearMap.isLeast_opNNNorm_gaussianPairNorm`: for a bounded real operator `T` from a
  subspace of `Lᵖ(μ; X)` to `Lᵖ(ν; Y)`, the coordinatewise extension `f + i g ↦ T f + i T g` is
  bounded for the Gaussian fibre norms, with least constant `‖T‖`.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Chapter 2 (operators on Bochner spaces).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Complexification

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Gaussian norm `Nₚ(x + i y) = ‖γ₁ x + γ₂ y‖_{Lᵖ} / ‖γ₁‖_{Lᵖ}` on the complexification
of a real normed space, where `γ₁, γ₂` are independent standard real Gaussians. It is a complex
norm for `1 ≤ p < ∞` (`TauCeti.Complexification.gaussianPairAddGroupNorm`). -/
def gaussianPairNorm (p : ℝ≥0∞) (z : Complexification X) : ℝ :=
  (eLpNorm (fun a : ℝ × ℝ ↦ a.1 • z.re + a.2 • z.im) p
      ((gaussianReal 0 1).prod (gaussianReal 0 1))).toReal /
    (eLpNorm id p (gaussianReal 0 1)).toReal

theorem gaussianPairNorm_def (p : ℝ≥0∞) (z : Complexification X) :
    gaussianPairNorm p z =
      (eLpNorm (fun a : ℝ × ℝ ↦ a.1 • z.re + a.2 • z.im) p
          ((gaussianReal 0 1).prod (gaussianReal 0 1))).toReal /
        (eLpNorm id p (gaussianReal 0 1)).toReal :=
  (rfl)

/-! ### Gaussian combinations -/

section Combination

variable {p : ℝ≥0∞}

private theorem aestronglyMeasurable_gaussianPair (x y : X) :
    AEStronglyMeasurable (fun a : ℝ × ℝ ↦ a.1 • x + a.2 • y)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (by fun_prop : Continuous fun a : ℝ × ℝ ↦ a.1 • x + a.2 • y).aestronglyMeasurable

private theorem eLpNorm_fst_smul (x : X) (p : ℝ≥0∞) :
    eLpNorm (fun a : ℝ × ℝ ↦ a.1 • x) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      eLpNorm id p (gaussianReal 0 1) * ‖x‖ₑ := by
  rw [measurable_fst.aestronglyMeasurable.eLpNorm_smul_const x p]
  exact congrArg (· * ‖x‖ₑ)
    (eLpNorm_comp_measurePreserving aestronglyMeasurable_id measurePreserving_fst)

private theorem eLpNorm_snd_smul (y : X) (p : ℝ≥0∞) :
    eLpNorm (fun a : ℝ × ℝ ↦ a.2 • y) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      eLpNorm id p (gaussianReal 0 1) * ‖y‖ₑ := by
  rw [measurable_snd.aestronglyMeasurable.eLpNorm_smul_const y p]
  exact congrArg (· * ‖y‖ₑ)
    (eLpNorm_comp_measurePreserving aestronglyMeasurable_id measurePreserving_snd)

private theorem eLpNorm_id_gaussianReal_lt_top (hp : p ≠ ⊤) :
    eLpNorm id p (gaussianReal 0 1) < ⊤ :=
  (memLp_id_gaussianReal' p hp).eLpNorm_lt_top

private theorem eLpNorm_gaussianPair_lt_top (hp : p ≠ ⊤) (x y : X) :
    eLpNorm (fun a : ℝ × ℝ ↦ a.1 • x + a.2 • y) p
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) < ⊤ := by
  have hx : MemLp (fun a : ℝ × ℝ ↦ a.1 • x) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [memLp_iff, eLpNorm_fst_smul]
    exact ENNReal.mul_lt_top (eLpNorm_id_gaussianReal_lt_top hp) eNorm_lt_top
  have hy : MemLp (fun a : ℝ × ℝ ↦ a.2 • y) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [memLp_iff, eLpNorm_snd_smul]
    exact ENNReal.mul_lt_top (eLpNorm_id_gaussianReal_lt_top hp) eNorm_lt_top
  exact eLpNorm_add_lt_top hx hy

/-- The Gaussian constant `cₚ = ‖γ₁‖_{Lᵖ}` is positive for `0 < p < ∞`. -/
private theorem toReal_eLpNorm_id_gaussianReal_pos (hp₀ : p ≠ 0) (hp : p ≠ ⊤) :
    0 < (eLpNorm id p (gaussianReal 0 1)).toReal := by
  rw [TauCeti.Probability.eLpNorm_id_gaussianReal 1 hp₀ hp, ENNReal.toReal_ofReal (by positivity)]
  have := Real.Gamma_pos_of_pos (by positivity : 0 < (p.toReal + 1) / 2)
  positivity

/-- Multiplication by `c = ‖c‖ e^{iθ}` replaces the Gaussian pair by `‖c‖` times its rotation by
`θ`, which has the same law up to the factor `‖c‖`. -/
private theorem eLpNorm_gaussianPair_smul (p : ℝ≥0∞) (c : ℂ) (z : Complexification X) :
    eLpNorm (fun a : ℝ × ℝ ↦ a.1 • (c • z).re + a.2 • (c • z).im) p
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ‖c‖ₑ * eLpNorm (fun a : ℝ × ℝ ↦ a.1 • z.re + a.2 • z.im) p
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  set θ := Complex.arg c
  have hrot : MeasurePreserving (ContinuousLinearMap.rotation θ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self (μ := gaussianReal 0 1)
      (by simp [integral_id_gaussianReal]) θ⟩
  have hfun : (fun a : ℝ × ℝ ↦ a.1 • (c • z).re + a.2 • (c • z).im) =
      ‖c‖ • ((fun a : ℝ × ℝ ↦ a.1 • z.re + a.2 • z.im) ∘ ContinuousLinearMap.rotation θ) := by
    funext a
    simp only [smul_re, smul_im, ← Complex.norm_mul_cos_arg c, ← Complex.norm_mul_sin_arg c,
      Pi.smul_apply, Function.comp_apply, ContinuousLinearMap.rotation_apply, smul_eq_mul, θ]
    module
  rw [hfun, eLpNorm_const_smul, eNorm_norm,
    eLpNorm_comp_measurePreserving (aestronglyMeasurable_gaussianPair z.re z.im) hrot]

/-- For `1 ≤ p`, the `Lᵖ` norm of `γ₁ x` is at most that of `γ₁ x + γ₂ y`. -/
private theorem eLpNorm_fst_smul_le (hp : 1 ≤ p) (x y : X) :
    eLpNorm (fun a : ℝ × ℝ ↦ a.1 • x) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      eLpNorm (fun a : ℝ × ℝ ↦ a.1 • x + a.2 • y) p
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  set μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  set F := fun a : ℝ × ℝ ↦ a.1 • x + a.2 • y
  have hneg : MeasurePreserving (fun t : ℝ ↦ -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, by simp [gaussianReal_map_neg]⟩
  have hrefl : eLpNorm (F ∘ Prod.map id (fun t : ℝ ↦ -t)) p μ = eLpNorm F p μ :=
    eLpNorm_comp_measurePreserving (aestronglyMeasurable_gaussianPair x y)
      ((MeasurePreserving.id (gaussianReal 0 1)).prod hneg)
  have hsum : (fun a : ℝ × ℝ ↦ a.1 • x) =
      (2⁻¹ : ℝ) • (F + F ∘ Prod.map id (fun t : ℝ ↦ -t)) := by
    funext a
    simp only [Pi.smul_apply, Pi.add_apply, Function.comp_apply, Prod.map_fst, Prod.map_snd,
      id, F]
    module
  rw [hsum, eLpNorm_const_smul]
  calc ‖(2⁻¹ : ℝ)‖ₑ * eLpNorm (F + F ∘ Prod.map id (fun t : ℝ ↦ -t)) p μ
      ≤ 2⁻¹ * (eLpNorm F p μ + eLpNorm (F ∘ Prod.map id (fun t : ℝ ↦ -t)) p μ) := by
        gcongr
        · rw [Real.eNorm_of_nonneg (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
          simp
        · exact eLpNorm_add_le hp
    _ = eLpNorm F p μ := by
        rw [hrefl, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]

end Combination

/-! ### The Gaussian norm -/

section Norm

variable {p : ℝ≥0∞}

theorem gaussianPairNorm_nonneg (p : ℝ≥0∞) (z : Complexification X) :
    0 ≤ gaussianPairNorm p z :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

@[simp]
theorem gaussianPairNorm_zero (p : ℝ≥0∞) : gaussianPairNorm p (0 : Complexification X) = 0 := by
  simp [gaussianPairNorm_def]

/-- The Gaussian norm is complex homogeneous, for every exponent. -/
@[simp]
theorem gaussianPairNorm_smul (p : ℝ≥0∞) (c : ℂ) (z : Complexification X) :
    gaussianPairNorm p (c • z) = ‖c‖ * gaussianPairNorm p z := by
  rw [gaussianPairNorm_def, eLpNorm_gaussianPair_smul, ENNReal.toReal_mul, toReal_eNorm,
    mul_div_assoc, ← gaussianPairNorm_def]

@[simp]
theorem gaussianPairNorm_neg (p : ℝ≥0∞) (z : Complexification X) :
    gaussianPairNorm p (-z) = gaussianPairNorm p z := by
  rw [← neg_one_smul ℂ z, gaussianPairNorm_smul, norm_neg, norm_one, one_mul]

/-- The Gaussian norm extends the norm of `X`. -/
@[simp]
theorem gaussianPairNorm_ofReal (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (x : X) :
    gaussianPairNorm p (ofReal x) = ‖x‖ := by
  simp only [gaussianPairNorm_def, ofReal_re, ofReal_im, smul_zero, add_zero, eLpNorm_fst_smul,
    ENNReal.toReal_mul, toReal_eNorm]
  rw [mul_div_cancel_left₀ _ (toReal_eLpNorm_id_gaussianReal_pos hp₀ hp).ne']

/-- The triangle inequality for the Gaussian norm, by Minkowski's inequality in `Lᵖ`. -/
theorem gaussianPairNorm_add_le (hp : 1 ≤ p) (hfin : p ≠ ⊤) (z w : Complexification X) :
    gaussianPairNorm p (z + w) ≤ gaussianPairNorm p z + gaussianPairNorm p w := by
  simp only [gaussianPairNorm_def, ← add_div, add_re, add_im]
  gcongr
  refine ENNReal.toReal_le_add ?_ (eLpNorm_gaussianPair_lt_top hfin _ _).ne
    (eLpNorm_gaussianPair_lt_top hfin _ _).ne
  have hfun : (fun a : ℝ × ℝ ↦ a.1 • (z.re + w.re) + a.2 • (z.im + w.im)) =
      (fun a : ℝ × ℝ ↦ a.1 • z.re + a.2 • z.im) + fun a : ℝ × ℝ ↦ a.1 • w.re + a.2 • w.im := by
    funext a
    simp only [Pi.add_apply, smul_add]
    abel
  rw [hfun]
  exact eLpNorm_add_le hp

theorem norm_re_le_gaussianPairNorm (hp : 1 ≤ p) (hfin : p ≠ ⊤) (z : Complexification X) :
    ‖z.re‖ ≤ gaussianPairNorm p z := by
  have hc := toReal_eLpNorm_id_gaussianReal_pos (zero_lt_one.trans_le hp).ne' hfin
  rw [gaussianPairNorm_def, le_div_iff₀ hc]
  have h := ENNReal.toReal_mono (eLpNorm_gaussianPair_lt_top hfin z.re z.im).ne
    (eLpNorm_fst_smul_le hp z.re z.im)
  rwa [eLpNorm_fst_smul, ENNReal.toReal_mul, toReal_eNorm, mul_comm] at h

theorem norm_im_le_gaussianPairNorm (hp : 1 ≤ p) (hfin : p ≠ ⊤) (z : Complexification X) :
    ‖z.im‖ ≤ gaussianPairNorm p z := by
  have h := norm_re_le_gaussianPairNorm hp hfin (Complex.I • z)
  rwa [gaussianPairNorm_smul, Complex.norm_I, one_mul, smul_re, Complex.I_re, Complex.I_im,
    zero_smul, one_smul, zero_sub, norm_neg] at h

theorem gaussianPairNorm_le_norm_re_add_norm_im (hp : 1 ≤ p) (hfin : p ≠ ⊤)
    (z : Complexification X) :
    gaussianPairNorm p z ≤ ‖z.re‖ + ‖z.im‖ := by
  have hc := toReal_eLpNorm_id_gaussianReal_pos (zero_lt_one.trans_le hp).ne' hfin
  rw [gaussianPairNorm_def, div_le_iff₀ hc]
  have hlt := (eLpNorm_id_gaussianReal_lt_top hfin).ne
  have h : eLpNorm (fun a : ℝ × ℝ ↦ a.1 • z.re + a.2 • z.im) p
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      eLpNorm id p (gaussianReal 0 1) * ‖z.re‖ₑ + eLpNorm id p (gaussianReal 0 1) * ‖z.im‖ₑ := by
    rw [← eLpNorm_fst_smul, ← eLpNorm_snd_smul]
    exact eLpNorm_add_le hp
  have h' := ENNReal.toReal_le_add h (ENNReal.mul_ne_top hlt eNorm_ne_top)
    (ENNReal.mul_ne_top hlt eNorm_ne_top)
  simp only [ENNReal.toReal_mul, toReal_eNorm] at h'
  linarith

/-- For the complexification of `ℝ`, the Gaussian norm of `x + i y` is the modulus
`√(x ^ 2 + y ^ 2)`. -/
theorem gaussianPairNorm_eq_sqrt_sq_add_sq (hp₀ : p ≠ 0) (hp : p ≠ ⊤)
    (z : Complexification ℝ) :
    gaussianPairNorm p z = √(z.re ^ 2 + z.im ^ 2) := by
  have hz : z = (⟨z.re, z.im⟩ : ℂ) • ofReal (1 : ℝ) := by
    ext <;> simp [smul_re, smul_im]
  rw [hz, gaussianPairNorm_smul, gaussianPairNorm_ofReal hp₀ hp, norm_one, mul_one,
    Complex.norm_def, Complex.normSq_mk, ← sq, ← sq]
  simp

/-- The Gaussian norm `Nₚ` on the complexification, for `1 ≤ p < ∞`, as an additive group
norm. It is complex homogeneous (`TauCeti.Complexification.gaussianPairNorm_smul`). -/
def gaussianPairAddGroupNorm (hp : 1 ≤ p) (hfin : p ≠ ⊤) : AddGroupNorm (Complexification X) where
  toFun := gaussianPairNorm p
  map_zero' := gaussianPairNorm_zero p
  add_le' := gaussianPairNorm_add_le hp hfin
  neg' := gaussianPairNorm_neg p
  eq_zero_of_map_eq_zero' z hz := by
    ext
    · exact norm_le_zero_iff.1 (hz ▸ norm_re_le_gaussianPairNorm hp hfin z)
    · exact norm_le_zero_iff.1 (hz ▸ norm_im_le_gaussianPairNorm hp hfin z)

@[simp]
theorem coe_gaussianPairAddGroupNorm (hp : 1 ≤ p) (hfin : p ≠ ⊤) :
    ⇑(gaussianPairAddGroupNorm (X := X) hp hfin) = gaussianPairNorm p :=
  (rfl)

/-- The complexification of a real Banach space is complete for the Gaussian norm, since the
Gaussian norm is equivalent to the product norm on `X × X`. -/
theorem completeSpace_gaussianPairAddGroupNorm [CompleteSpace X] (hp : 1 ≤ p) (hfin : p ≠ ⊤) :
    @CompleteSpace (Complexification X)
      (gaussianPairAddGroupNorm (X := X) hp hfin).toNormedAddCommGroup.toUniformSpace := by
  let _ := (gaussianPairAddGroupNorm (X := X) hp hfin).toNormedAddCommGroup
  have hnorm (z : Complexification X) : ‖z‖ = gaussianPairNorm p z := rfl
  have hlip := AddMonoidHomClass.lipschitz_of_bound (equivProdLm X) 1 fun z ↦ by
    rw [one_mul, hnorm, equivProdLm_apply, Prod.norm_def]
    exact max_le (norm_re_le_gaussianPairNorm hp hfin z) (norm_im_le_gaussianPairNorm hp hfin z)
  have hanti := AddMonoidHomClass.antilipschitz_of_bound (equivProdLm X) (K := 2) fun z ↦ by
    rw [hnorm, equivProdLm_apply, Prod.norm_def]
    refine (gaussianPairNorm_le_norm_re_add_norm_im hp hfin z).trans ?_
    have := le_max_left ‖z.re‖ ‖z.im‖
    have := le_max_right ‖z.re‖ ‖z.im‖
    push_cast
    linarith
  exact (completeSpace_congr (e := (equivProdLm X).toEquiv)
    (hanti.isUniformEmbedding hlip.uniformContinuous)).2 inferInstance


/-- The Gaussian norm of `x + i y` depends continuously on `(x, y)`. -/
theorem continuous_gaussianPairNorm (hp : 1 ≤ p) (hfin : p ≠ ⊤) :
    Continuous fun q : X × X ↦ gaussianPairNorm p ⟨q.1, q.2⟩ := by
  refine (LipschitzWith.of_dist_le_mul fun q q' ↦ ?_).continuous (K := 2)
  set z : Complexification X := ⟨q.1, q.2⟩
  set w : Complexification X := ⟨q'.1, q'.2⟩
  have h₁ := gaussianPairNorm_add_le hp hfin (z - w) w
  have h₂ := gaussianPairNorm_add_le hp hfin (-(z - w)) z
  have h₃ := gaussianPairNorm_le_norm_re_add_norm_im hp hfin (z - w)
  rw [sub_add_cancel] at h₁
  rw [gaussianPairNorm_neg, neg_sub, sub_add_cancel] at h₂
  have h₄ : ‖(z - w).re‖ = dist q.1 q'.1 := by rw [sub_re, dist_eq_norm]
  have h₅ : ‖(z - w).im‖ = dist q.2 q'.2 := by rw [sub_im, dist_eq_norm]
  have := le_max_left (dist q.1 q'.1) (dist q.2 q'.2)
  have := le_max_right (dist q.1 q'.1) (dist q.2 q'.2)
  rw [Real.dist_eq, abs_sub_le_iff, NNReal.coe_ofNat, Prod.dist_eq]
  constructor <;> linarith

/-- The Gaussian norm of `x + i 0` is `‖x‖`. -/
private theorem gaussianPairNorm_mk_zero (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (x : X) :
    gaussianPairNorm p (⟨x, 0⟩ : Complexification X) = ‖x‖ := by
  rw [← gaussianPairNorm_ofReal hp₀ hp x]
  congr 1
  ext <;> simp

end Norm

/-! ### Mixed norms and the complexification of operators

Write `cₚ = ‖γ₁‖_{Lᵖ}`. For functions `f, g : S → X`, Tonelli's theorem identifies the `p`-th power
of the `Lᵖ(μ)` norm of `s ↦ Nₚ(f s + i g s)`, multiplied by `cₚ ^ p`, with the average over the
Gaussian pair `(a₁, a₂)` of `‖a₁ f + a₂ g‖_{Lᵖ(μ)} ^ p`. A bounded real-linear `T` with values
in `Lᵖ(ν; Y)` maps `a₁ f + a₂ g` to `a₁ T f + a₂ T g`, so its complexification has the same bound
for the Gaussian fibre norms. -/

section Operator

variable {S R Y : Type*} [MeasurableSpace S] [MeasurableSpace R] {μ : Measure S} {ν : Measure R}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : ℝ≥0∞}

/-- `cₚ ^ p` times the `p`-th power of the Gaussian norm of `x + i y` is the `p`-th moment of
`γ₁ x + γ₂ y`. -/
private theorem rpow_mul_eNorm_gaussianPairNorm_rpow (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (x y : X) :
    eLpNorm id p (gaussianReal 0 1) ^ p.toReal *
        ‖gaussianPairNorm p (⟨x, y⟩ : Complexification X)‖ₑ ^ p.toReal =
      eLpNorm (fun a : ℝ × ℝ ↦ a.1 • x + a.2 • y) p
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) ^ p.toReal := by
  have hc := toReal_eLpNorm_id_gaussianReal_pos hp₀ hp
  have hcne : eLpNorm id p (gaussianReal 0 1) ≠ 0 := fun h ↦ by simp [h] at hc
  rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
    Real.eNorm_of_nonneg (gaussianPairNorm_nonneg p _), gaussianPairNorm_def,
    ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_toReal (eLpNorm_gaussianPair_lt_top hp x y).ne,
    ENNReal.ofReal_toReal (eLpNorm_id_gaussianReal_lt_top hp).ne,
    ENNReal.mul_div_cancel hcne (eLpNorm_id_gaussianReal_lt_top hp).ne]

/-- **Mixed norms of Gaussian combinations.** For a.e. strongly measurable `f, g : S → X`, the
average over the Gaussian pair `(a₁, a₂)` of `‖a₁ f + a₂ g‖_{Lᵖ(μ)} ^ p` is `cₚ ^ p` times the
`p`-th power of the `Lᵖ(μ)` norm of `s ↦ Nₚ(f s + i g s)`, where `cₚ = ‖γ₁‖_{Lᵖ}`. -/
theorem lintegral_eLpNorm_gaussianPair_rpow [SFinite μ] (hp : 1 ≤ p) (hfin : p ≠ ⊤)
    {f g : S → X} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ a, eLpNorm (fun s ↦ a.1 • f s + a.2 • g s) p μ ^ p.toReal
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      eLpNorm id p (gaussianReal 0 1) ^ p.toReal *
        eLpNorm (fun s ↦ gaussianPairNorm p (⟨f s, g s⟩ : Complexification X)) p μ ^ p.toReal := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  -- Stated without an expected type, which would make unification unfold `gaussianPairNorm`.
  have hN := (continuous_gaussianPairNorm (X := X) hp hfin).comp_aestronglyMeasurable
    (hf.prodMk hg)
  dsimp only at hN
  have hprod : AEMeasurable
      (Function.uncurry fun (s : S) (a : ℝ × ℝ) ↦ ‖a.1 • f s + a.2 • g s‖ₑ ^ p.toReal)
      (μ.prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
    have hfst : AEStronglyMeasurable (fun q : S × (ℝ × ℝ) ↦ q.2.1)
        (μ.prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by fun_prop
    have hsnd : AEStronglyMeasurable (fun q : S × (ℝ × ℝ) ↦ q.2.2)
        (μ.prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by fun_prop
    exact ((hfst.smul hf.comp_fst).add (hsnd.smul hg.comp_fst)).eNorm.pow_const _
  rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp₀ hfin hN,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (eLpNorm_id_gaussianReal_lt_top hfin).ne)]
  simp_rw [rpow_mul_eNorm_gaussianPairNorm_rpow hp₀ hfin, ← lintegral_rpow_enorm_eq_eLpNorm_rpow
    hp₀ hfin (aestronglyMeasurable_gaussianPair _ _)]
  rw [lintegral_lintegral_swap hprod]
  refine lintegral_congr fun a ↦ ?_
  exact (lintegral_rpow_enorm_eq_eLpNorm_rpow (f := fun s ↦ a.1 • f s + a.2 • g s) hp₀ hfin
    ((hf.const_smul a.1).add (hg.const_smul a.2))).symm

end Operator

end TauCeti.Complexification

namespace ContinuousLinearMap

open TauCeti TauCeti.Complexification

variable {X Y S R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [MeasurableSpace S] [MeasurableSpace R] {μ : Measure S} {ν : Measure R}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- In `Lᵖ`, the combination `a₁ T f + a₂ T g` is `T (a₁ f + a₂ g)`, so its norm is at most
`‖T‖ ‖a₁ f + a₂ g‖`. -/
private theorem eLpNorm_smul_add_smul_apply_le {M : Submodule ℝ (Lp X p μ)}
    (T : M →L[ℝ] Lp Y p ν) (f g : M) (a : ℝ × ℝ) :
    eLpNorm (fun t ↦ a.1 • T f t + a.2 • T g t) p ν ≤
      ‖T‖ₑ * eLpNorm (fun s ↦ a.1 • (f : Lp X p μ) s + a.2 • (g : Lp X p μ) s) p μ := by
  have hT : eLpNorm (fun t ↦ a.1 • T f t + a.2 • T g t) p ν = ‖T (a.1 • f + a.2 • g)‖ₑ := by
    rw [map_add, map_smul, map_smul, Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_add (a.1 • T f) (a.2 • T g), Lp.coeFn_smul a.1 (T f),
      Lp.coeFn_smul a.2 (T g)] with t h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply]
  have hx : ‖a.1 • f + a.2 • g‖ₑ =
      eLpNorm (fun s ↦ a.1 • (f : Lp X p μ) s + a.2 • (g : Lp X p μ) s) p μ := by
    rw [← ofReal_norm, ← Submodule.norm_coe, ofReal_norm, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_smul, Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_add (a.1 • (f : Lp X p μ)) (a.2 • (g : Lp X p μ)),
      Lp.coeFn_smul a.1 (f : Lp X p μ), Lp.coeFn_smul a.2 (g : Lp X p μ)] with s h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply]
  rw [hT, ← hx]
  exact T.le_opENorm _

/-- **Complexification of a bounded real operator on Bochner spaces.** Let `T` be a bounded real
operator from a subspace `M` of `Lᵖ(μ; X)` to `Lᵖ(ν; Y)`, `1 ≤ p < ∞`. For the Gaussian fibre
norms `Nₚ` on the complexifications, the coordinatewise extension `f + i g ↦ T f + i T g` has
norm at most `‖T‖`. -/
theorem eLpNorm_gaussianPairNorm_le [SFinite μ] [SFinite ν] (hp : p ≠ ⊤)
    {M : Submodule ℝ (Lp X p μ)} (T : M →L[ℝ] Lp Y p ν) (f g : M) :
    eLpNorm (fun t ↦ gaussianPairNorm p (⟨T f t, T g t⟩ : Complexification Y)) p ν ≤
      ‖T‖ₑ * eLpNorm (fun s ↦
        gaussianPairNorm p (⟨(f : Lp X p μ) s, (g : Lp X p μ) s⟩ : Complexification X)) p μ := by
  have hp₁ : 1 ≤ p := Fact.out
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp₁).ne' hp
  have hc := toReal_eLpNorm_id_gaussianReal_pos (zero_lt_one.trans_le hp₁).ne' hp
  set c := eLpNorm id p (gaussianReal 0 1) ^ p.toReal
  have hc₀ : c ≠ 0 := by
    refine (ENNReal.rpow_pos ?_ ?_).ne'
    · exact ENNReal.toReal_pos_iff.1 hc |>.1
    · exact ENNReal.toReal_pos_iff.1 hc |>.2.ne
  have hc₁ : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.toReal_pos_iff.1 hc).2.ne
  rw [← ENNReal.rpow_le_rpow_iff hP, ← ENNReal.mul_le_mul_iff_right hc₀ hc₁,
    ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, mul_left_comm,
    ← lintegral_eLpNorm_gaussianPair_rpow hp₁ hp (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _),
    ← lintegral_eLpNorm_gaussianPair_rpow hp₁ hp (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      eNorm_ne_top)]
  refine lintegral_mono fun a ↦ ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
  gcongr
  exact T.eLpNorm_smul_add_smul_apply_le f g a

/-- **The complexified operator has the same norm.** For a bounded real operator `T` from a
subspace `M` of `Lᵖ(μ; X)` to `Lᵖ(ν; Y)`, `1 ≤ p < ∞`, the least constant in the bound of
`ContinuousLinearMap.eLpNorm_gaussianPairNorm_le` for the Gaussian fibre norms is `‖T‖`. -/
theorem isLeast_opNNNorm_gaussianPairNorm [SFinite μ] [SFinite ν] (hp : p ≠ ⊤)
    {M : Submodule ℝ (Lp X p μ)} (T : M →L[ℝ] Lp Y p ν) :
    IsLeast {C : ℝ≥0 | ∀ f g : M,
      eLpNorm (fun t ↦ gaussianPairNorm p (⟨T f t, T g t⟩ : Complexification Y)) p ν ≤
        C * eLpNorm (fun s ↦
          gaussianPairNorm p (⟨(f : Lp X p μ) s, (g : Lp X p μ) s⟩ : Complexification X)) p μ}
      ‖T‖₊ := by
  refine ⟨fun f g ↦ T.eLpNorm_gaussianPairNorm_le hp f g, fun C hC ↦ ?_⟩
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine T.opNNNorm_le_bound C fun f ↦ ?_
  have h := hC f 0
  rw [map_zero] at h
  have hY : eLpNorm (fun t ↦ gaussianPairNorm p (⟨T f t, (0 : Lp Y p ν) t⟩ : Complexification Y))
      p ν = ‖T f‖ₑ := by
    rw [Lp.eNorm_def, ← eLpNorm_norm (T f : R → Y) (Lp.aestronglyMeasurable _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_zero Y p ν] with t ht
    rw [ht, Pi.zero_apply, gaussianPairNorm_mk_zero hp₀ hp]
  have hX : eLpNorm (fun s ↦
      gaussianPairNorm p (⟨(f : Lp X p μ) s, ((0 : M) : Lp X p μ) s⟩ : Complexification X)) p μ =
        ‖f‖ₑ := by
    rw [← ofReal_norm, ← Submodule.norm_coe, ofReal_norm, Lp.eNorm_def,
      ← eLpNorm_norm ((f : Lp X p μ) : S → X) (Lp.aestronglyMeasurable _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_zero X p μ] with s hs
    rw [Submodule.coe_zero, hs, Pi.zero_apply, gaussianPairNorm_mk_zero hp₀ hp]
  rw [hY, hX, eNorm_eq_nnNorm, eNorm_eq_nnNorm] at h
  exact_mod_cast h

end ContinuousLinearMap
