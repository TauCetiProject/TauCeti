/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.MovingBoundary
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.Analysis.Calculus.FDeriv.Inv
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.Strip.Frame
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Geometry.Symplectic.Complex.Line
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.WeightCrossing
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.TotallyReal.Complex
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Automatic transversality for a strip with two convex corners

Let `u` be a holomorphic map from the strip `ℝ × [0, 1]` to `ℂ` whose boundary lines run along two
curves, and whose ends converge to corners where these curves meet at angles `θ₁` at `-∞` and `θ₂`
at `∞`, both in `(0, π)`: this is a parametrized bigon. The linearization of the Cauchy–Riemann
equation at `u` is `ξ ↦ ∂s ξ + i ∂t ξ` on sections `ξ` whose boundary value at `(s, j)` lies in
the tangent line of the corresponding curve at `u(s, j)`. That line is spanned by `h (s, j)`,
where `h = u'` is the derivative. This file proves that the linearization from `W^{1,2}` to `L²`
is onto and that its kernel is the line spanned by `h`, the infinitesimal translation of the
strip.

What is used of `h : ℝ × ℝ → ℂ` is that it is `C²`, that it solves `∂s h + i ∂t h = 0` on the
strip, that `c m ≤ |h| ≤ C m` for the function `m(s) = exp (min (θ₁ s) (-θ₂ s))` which is
the rate at which `u` converges to corners of angles `θ₁` and `θ₂`, and that `|dh| ≤ C m`. The
bounds are asked for on the plane, where `h` can be any extension of the function on the strip.
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Bigon.Holomorphic` provides one for a map `u`
which is holomorphic on a slightly wider strip.

**The proof.** Let `w` be a smooth function of `s` with `|w - log m|` bounded, whose derivative `λ`
runs from `θ₁` to `-θ₂`. Then `g = h exp(-w)` is bounded above and below, and
`∂s (g η) + i ∂t (g η) = g (∂s η + i ∂t η - λ(s) η)`. Multiplication by `g` is therefore an
isomorphism from sections with real boundary values onto sections with boundary values in the lines
`ℝ h`, which carries `∂s + i ∂t - λ(s)` to `∂s + i ∂t`. The limits `θ₁` and `-θ₂` of `λ` are
decreasing and not in `πℤ`, so the model operator is onto, and the only `c ∈ (-θ₂, θ₁)` for which
`ℝ` and `e^{ic} ℝ` meet is `0`, so its kernel is a line, by the dimension formula of
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.WeightCrossing`.

## Main results

In the namespace `TauCeti.StripSobolev`:

* `surjective_movingCauchyRiemann_span`: the linearization is onto.
* `finrank_ker_movingCauchyRiemann_span`: its kernel has dimension one.
* `exists_ker_movingCauchyRiemann_span_eq_span`: its kernel is spanned by `h`.

## References

* V. de Silva, J. Robbin and D. Salamon, *Combinatorial Floer homology*, Mem. Amer. Math. Soc.
  **230** (2014), no. 1080 (smooth lunes and the Fredholm operator of a strip in a surface).
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), 1213–1236, §3 (embedded bigons).
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, §7.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

/-! ### The model operator on the complex line -/

local notation "Jℂ" => AlmostComplexStructure.ofComplexModule ℂ

local notation "ℓ" => Submodule.span ℝ {(1 : ℂ)}

/-- The real line in `ℂ` is Lagrangian. -/
private theorem isLagrangian_span_one : stdComplexSymplecticForm.IsLagrangian ℓ :=
  isLagrangian_stdComplexSymplecticForm_of_finrank_eq_one (finrank_span_singleton one_ne_zero)

/-- The real line and its rotation by an angle outside `πℤ` are transverse. -/
private theorem disjoint_span_one_map_rotation {c : ℝ} (hc : sin c ≠ 0) :
    Disjoint ℓ ((ℓ).map ((Jℂ).rotation (cos c, sin c) : ℂ →ₗ[ℝ] ℂ)) := by
  rw [Submodule.disjoint_def]
  rintro _ hx ⟨y, hy, rfl⟩
  have hy' := Complex.mem_span_one_iff.1 hy
  have hx' := Complex.mem_span_one_iff.1 hx
  have hre : y.re = 0 := by simpa [hy', hc, ← Complex.ofReal_sin] using hx'
  simp [Complex.ext_iff (z := y) (w := 0) |>.2 ⟨hre, hy'⟩]

/-- Between a limit in `(-π, 0)` and one in `(0, π)`, only `c = 0` contributes to the kernel. -/
private theorem finsum_finrank_span_one_inf_map_rotation {a b : ℝ} (ha : a ∈ Ioo (-π) 0)
    (hb : b ∈ Ioo 0 π) :
    ∑ᶠ c ∈ Ioo a b,
      (finrank ℝ ↥(ℓ ⊓ (ℓ).map ((Jℂ).rotation (cos c, sin c) : ℂ →ₗ[ℝ] ℂ)) : ℤ) = 1 := by
  rw [finsum_mem_inter_support_eq' _ _ {0} fun c hc ↦ ?_, finsum_mem_singleton]
  · have h : (ℓ).map ((Jℂ).rotation (cos 0, sin 0) : ℂ →ₗ[ℝ] ℂ) = ℓ := by
      have hid : ((Jℂ).rotation (cos 0, sin 0) : ℂ →ₗ[ℝ] ℂ) = LinearMap.id :=
        LinearMap.ext fun v ↦ by simp
      rw [hid, Submodule.map_id]
    rw [h, inf_idem, finrank_span_singleton one_ne_zero, Nat.cast_one]
  · refine ⟨fun hcab ↦ by_contra fun h0 ↦ hc ?_, fun h ↦ h ▸ ⟨ha.2, hb.1⟩⟩
    have hs : sin c ≠ 0 := fun h ↦ h0 <|
      (sin_eq_zero_iff_of_lt_of_lt (ha.1.trans hcab.1) (hcab.2.trans hb.2)).1 h
    beta_reduce
    rw [(disjoint_span_one_map_rotation hs).eq_bot, finrank_bot, Nat.cast_zero]

/-! ### The frame given by a solution -/

section Frame

variable {h : ℝ × ℝ → ℂ} {w lam : ℝ → ℝ} {c C K : ℝ}

/-- The solution `h` divided by the weight `exp w`. -/
private def unitFrame (h : ℝ × ℝ → ℂ) (w : ℝ → ℝ) (z : ℝ × ℝ) : ℂ := rexp (-w z.1) • h z

/-- `unitFrame h w` is `C²`. -/
private theorem contDiff_unitFrame (hh : ContDiff ℝ 2 h) (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 2 (unitFrame h w) :=
  ((hw.comp contDiff_fst).neg.exp).smul hh

/-- The derivative of `h exp(-w)` is `exp(-w) (dh - w' h ds)`. -/
private theorem hasFDerivAt_unitFrame (hh : ContDiff ℝ 2 h) (hw : ∀ s, HasDerivAt w (lam s) s)
    (z : ℝ × ℝ) : HasFDerivAt (unitFrame h w)
      (rexp (-w z.1) • (fderiv ℝ h z -
        (lam z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (h z))) z := by
  have h₁ : HasFDerivAt (fun z : ℝ × ℝ ↦ rexp (-w z.1))
      (rexp (-w z.1) • -(lam z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    ((hw z.1).comp_hasFDerivAt z hasFDerivAt_fst).neg.exp
  refine (h₁.smul ((hh.differentiable two_ne_zero) z).hasFDerivAt).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  module

/-- The lower bound on `h` bounds `h exp(-w)` below. -/
private theorem le_norm_unitFrame (hlow : ∀ z, c * rexp (w z.1) ≤ ‖h z‖) (z : ℝ × ℝ) :
    c ≤ ‖unitFrame h w z‖ := by
  rw [unitFrame, norm_smul, norm_of_nonneg (exp_pos _).le, exp_neg, inv_mul_eq_div,
    le_div_iff₀ (exp_pos _)]
  exact hlow z

/-- The upper bound on `h` bounds `h exp(-w)` above. -/
private theorem norm_unitFrame_le (hup : ∀ z, ‖h z‖ ≤ C * rexp (w z.1)) (z : ℝ × ℝ) :
    ‖unitFrame h w z‖ ≤ C := by
  rw [unitFrame, norm_smul, norm_of_nonneg (exp_pos _).le, exp_neg, inv_mul_eq_div,
    div_le_iff₀ (exp_pos _)]
  exact hup z

/-- The bounds on `h`, `dh` and `w'` bound the derivative of `h exp(-w)`. -/
private theorem norm_fderiv_unitFrame_le (hh : ContDiff ℝ 2 h)
    (hw : ∀ s, HasDerivAt w (lam s) s) (hK : ∀ s, ‖lam s‖ ≤ K)
    (hup : ∀ z, ‖h z‖ ≤ C * rexp (w z.1)) (hd : ∀ z, ‖fderiv ℝ h z‖ ≤ C * rexp (w z.1))
    (z : ℝ × ℝ) : ‖fderiv ℝ (unitFrame h w) z‖ ≤ C + K * C := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  rw [(hasFDerivAt_unitFrame hh hw z).fderiv, norm_smul, norm_of_nonneg (exp_pos _).le, exp_neg,
    inv_mul_eq_div, div_le_iff₀ (exp_pos _)]
  refine (norm_sub_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, add_mul, mul_assoc K]
  gcongr
  · exact hd z
  · exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)).trans
      (hK z.1)
  · exact hup z

/-- Multiplication by a `C²` function, as a frame. -/
private def mulFrame (g : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (g z)

/-- The frame `mulFrame g` at `z` multiplies by `g z`. -/
private theorem mulFrame_apply (g : ℝ × ℝ → ℂ) (z : ℝ × ℝ) (v : ℂ) :
    mulFrame g z v = g z * v := by
  simp [mulFrame]

/-- Multiplication by a `C²` function is a `C²` frame. -/
private theorem contDiff_mulFrame {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (mulFrame g) :=
  (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp hg

/-- The norm of multiplication by `g z` is `‖g z‖`. -/
private theorem norm_mulFrame (g : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ‖mulFrame g z‖ = ‖g z‖ :=
  ContinuousLinearMap.opNorm_mul_apply ℝ ℂ _

/-- The derivative of the frame `mulFrame g` is multiplication by that of `g`. -/
private theorem fderiv_mulFrame {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g) (z : ℝ × ℝ) :
    fderiv ℝ (mulFrame g) z = (ContinuousLinearMap.mul ℝ ℂ).comp (fderiv ℝ g z) :=
  ((ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp z
    ((hg.differentiable two_ne_zero) z).hasFDerivAt).fderiv

/-- The derivative of the frame `mulFrame g` is bounded by that of `g`. -/
private theorem norm_fderiv_mulFrame_le {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g) (z : ℝ × ℝ) :
    ‖fderiv ℝ (mulFrame g) z‖ ≤ ‖fderiv ℝ g z‖ := by
  rw [fderiv_mulFrame hg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ))

/-- Multiplications by inverse functions are inverse frames. -/
private theorem mulFrame_comp_mulFrame {g g' : ℝ × ℝ → ℂ} {z : ℝ × ℝ} (h : g z * g' z = 1) :
    (mulFrame g z).comp (mulFrame g' z) = ContinuousLinearMap.id ℝ ℂ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [mulFrame_apply, ← mul_assoc, h]

/-- In the frame `h exp(-w)`, the operator `∂s + i ∂t` reads as `∂s + i ∂t - w'(s)` where `h`
solves `∂s h + i ∂t h = 0`. -/
private theorem cauchyRiemannJetCoeff_comp_frameJetCoeff_mulFrame (hh : ContDiff ℝ 2 h)
    (hw2 : ContDiff ℝ 2 w) (hw : ∀ s, HasDerivAt w (lam s) s) {z : ℝ × ℝ}
    (hCR : fderiv ℝ h z (1, 0) + Complex.I * fderiv ℝ h z (0, 1) = 0) :
    (cauchyRiemannJetCoeff (Jℂ)).comp (frameJetCoeff (mulFrame (unitFrame h w)) z) =
      (mulFrame (unitFrame h w) z).comp (firstOrderJetCoeff
        (LinearMap.toContinuousLinearMap (Jℂ).toLinearMap)
        (-lam z.1 • ContinuousLinearMap.id ℝ ℂ)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, frameJetCoeff_apply, cauchyRiemannJetCoeff_apply,
    firstOrderJetCoeff_apply, fderiv_mulFrame (contDiff_unitFrame hh hw2),
    (hasFDerivAt_unitFrame hh hw z).fderiv]
  simp only [mulFrame_apply, unitFrame, Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg,
    smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    smul_eq_mul, mul_one, ContinuousLinearMap.mul_apply', mul_zero, zero_smul, sub_zero,
    AlmostComplexStructure.apply_add, AlmostComplexStructure.ofComplexModule_apply,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.id_apply, neg_smul]
  linear_combination (Complex.exp (-(w z.1 : ℂ)) * v.1) * hCR

/-- Multiplication by `h exp(-w)` carries the real line to the line spanned by `h`. -/
private theorem mapsTo_mulFrame_unitFrame (h : ℝ × ℝ → ℂ) (w : ℝ → ℝ) (z : ℝ × ℝ) :
    MapsTo (mulFrame (unitFrame h w) z) ℓ (ℝ ∙ h z) := fun v hv ↦ by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
  refine Submodule.mem_span_singleton.2 ⟨a * rexp (-w z.1), ?_⟩
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
    mul_one, mulFrame_apply, unitFrame]
  ring

/-- Division by `h exp(-w)` carries the line spanned by `h` to the real line. -/
private theorem mapsTo_mulFrame_inv_unitFrame {h : ℝ × ℝ → ℂ} (w : ℝ → ℝ) {z : ℝ × ℝ}
    (hz : h z ≠ 0) :
    MapsTo (mulFrame (fun z ↦ (unitFrame h w z)⁻¹) z) (ℝ ∙ h z) ℓ := fun v hv ↦ by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
  refine Submodule.mem_span_singleton.2 ⟨a * rexp (w z.1), ?_⟩
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp, mul_one, unitFrame,
    Complex.ofReal_neg, Complex.exp_neg, mul_inv_rev, inv_inv, mulFrame_apply]
  field_simp

/-- Multiplication by `h exp(-w)` carries test sections with real boundary values to test sections
with boundary values in the lines spanned by `h`. -/
private theorem mulFrame_unitFrame_mem_movingTestSection (hh : ContDiff ℝ 2 h)
    (hw : ContDiff ℝ 2 w) {ξ : ℝ × ℝ → ℂ} (hξ : ξ ∈ testSection ℓ ℓ) :
    (fun z ↦ mulFrame (unitFrame h w) z (ξ z)) ∈
      movingTestSection (fun s ↦ ℝ ∙ h (s, 0)) fun s ↦ ℝ ∙ h (s, 1) := by
  rw [← movingTestSection_const] at hξ
  exact clm_apply_mem_movingTestSection (contDiff_mulFrame (contDiff_unitFrame hh hw))
    (fun s ↦ mapsTo_mulFrame_unitFrame h w _) (fun s ↦ mapsTo_mulFrame_unitFrame h w _) hξ

/-- Division by `h exp(-w)` carries test sections with boundary values in the lines spanned by `h`
to test sections with real boundary values. -/
private theorem mulFrame_inv_unitFrame_mem_testSection (hh : ContDiff ℝ 2 h) (hw : ContDiff ℝ 2 w)
    (h0 : ∀ z, h z ≠ 0) {η : ℝ × ℝ → ℂ}
    (hη : η ∈ movingTestSection (fun s ↦ ℝ ∙ h (s, 0)) fun s ↦ ℝ ∙ h (s, 1)) :
    (fun z ↦ mulFrame (fun z ↦ (unitFrame h w z)⁻¹) z (η z)) ∈ testSection ℓ ℓ := by
  have hg0 (z : ℝ × ℝ) : unitFrame h w z ≠ 0 := smul_ne_zero (exp_pos _).ne' (h0 z)
  rw [← movingTestSection_const]
  exact clm_apply_mem_movingTestSection (contDiff_mulFrame ((contDiff_unitFrame hh hw).inv hg0))
    (fun s ↦ mapsTo_mulFrame_inv_unitFrame w (h0 _))
    (fun s ↦ mapsTo_mulFrame_inv_unitFrame w (h0 _)) hη

variable (hh : ContDiff ℝ 2 h)
  (hCR : ∀ᵐ z ∂stripMeasure, fderiv ℝ h z (1, 0) + Complex.I * fderiv ℝ h z (0, 1) = 0)
  (hw2 : ContDiff ℝ 2 w) (hw : ∀ s, HasDerivAt w (lam s) s) (hK : ∀ s, ‖lam s‖ ≤ K) (hc : 0 < c)
  (hlow : ∀ z, c * rexp (w z.1) ≤ ‖h z‖) (hup : ∀ z, ‖h z‖ ≤ C * rexp (w z.1))
  (hd : ∀ z, ‖fderiv ℝ h z‖ ≤ C * rexp (w z.1))
include hh hCR hw2 hw hK hc hlow hup hd

/-- **Conjugation to the model operator.** Multiplication by `h exp(-w)` is an isomorphism from
`W^{1,2}` with real boundary values onto `W^{1,2}` with boundary values in the lines spanned by
`h`, and carries `∂s + i ∂t - w'(s)` to `∂s + i ∂t`. -/
private theorem exists_equiv_movingCauchyRiemann_comp_eq :
    ∃ (e : H1 ℓ ℓ ≃L[ℝ] jetClosure 2 (movingTestSection (fun s ↦ ℝ ∙ h (s, 0))
        fun s ↦ ℝ ∙ h (s, 1)))
      (G : Lp ℂ 2 stripMeasure →L[ℝ] Lp ℂ 2 stripMeasure), G.IsInvertible ∧
      (movingCauchyRiemann (Jℂ) (fun s ↦ ℝ ∙ h (s, 0))
        fun s ↦ ℝ ∙ h (s, 1)).comp (e : H1 ℓ ℓ →L[ℝ] _) =
        G.comp ((jetOperator 2 stripMeasure fun z ↦ firstOrderJetCoeff
          (LinearMap.toContinuousLinearMap (Jℂ).toLinearMap)
          (-lam z.1 • ContinuousLinearMap.id ℝ ℂ)).comp (H1 ℓ ℓ).subtypeL) ∧
      ∀ x, (fun z ↦ ((e x : Lp (ℂ × ℂ × ℂ) 2 stripMeasure) z).1) =ᵐ[stripMeasure]
        fun z ↦ unitFrame h w z * valueL ℓ ℓ 2 x z := by
  set g := unitFrame h w
  have hg : ContDiff ℝ 2 g := contDiff_unitFrame hh hw2
  have hgc : ∀ z, c ≤ ‖g z‖ := le_norm_unitFrame hlow
  have hg0 (z : ℝ × ℝ) : g z ≠ 0 := norm_pos_iff.1 (hc.trans_le (hgc z))
  have hh0 (z : ℝ × ℝ) : h z ≠ 0 :=
    norm_pos_iff.1 ((mul_pos hc (exp_pos _)).trans_le (hlow z))
  have hg' : ContDiff ℝ 2 fun z ↦ (g z)⁻¹ := hg.inv hg0
  have hΦB (z : ℝ × ℝ) : ‖mulFrame g z‖ ≤ C := (norm_mulFrame g z).trans_le
    (norm_unitFrame_le hup z)
  have hΦ'B (z : ℝ × ℝ) := (norm_fderiv_mulFrame_le hg z).trans
    (norm_fderiv_unitFrame_le hh hw hK hup hd z)
  have hΨB (z : ℝ × ℝ) : ‖mulFrame (fun z ↦ (g z)⁻¹) z‖ ≤ c⁻¹ := by
    rw [norm_mulFrame, norm_inv]
    exact inv_anti₀ hc (hgc z)
  have hΨ'B (z : ℝ × ℝ) := (norm_fderiv_mulFrame_le hg' z).trans
    (norm_fderiv_inv_le hc (hgc z) (norm_fderiv_unitFrame_le hh hw hK hup hd z))
  have hΨΦ (z : ℝ × ℝ) : (mulFrame (fun z ↦ (g z)⁻¹) z).comp (mulFrame g z) =
    ContinuousLinearMap.id ℝ ℂ := mulFrame_comp_mulFrame (inv_mul_cancel₀ (hg0 z))
  have hΦΨ (z : ℝ × ℝ) : (mulFrame g z).comp (mulFrame (fun z ↦ (g z)⁻¹) z) =
    ContinuousLinearMap.id ℝ ℂ := mulFrame_comp_mulFrame (mul_inv_cancel₀ (hg0 z))
  have hST := fun ξ ↦ mulFrame_unitFrame_mem_movingTestSection (ξ := ξ) hh hw2
  have hTS := fun η ↦ mulFrame_inv_unitFrame_mem_testSection (η := η) hh hw2 hh0
  have hΦm : MemLp (mulFrame g) ∞ stripMeasure :=
    memLp_top_of_bound (contDiff_mulFrame hg).continuous.aestronglyMeasurable _ (ae_of_all _ hΦB)
  have hΨm : MemLp (mulFrame fun z ↦ (g z)⁻¹) ∞ stripMeasure :=
    memLp_top_of_bound (contDiff_mulFrame hg').continuous.aestronglyMeasurable _ (ae_of_all _ hΨB)
  have hlam : Continuous lam := by
    rw [← funext fun s ↦ (hw s).deriv]
    exact hw2.continuous_deriv (by norm_num)
  refine ⟨frameEquiv (contDiff_mulFrame hg) hST hΦB hΦ'B (contDiff_mulFrame hg') hTS hΨB hΨ'B
    hΨΦ hΦΨ, Lp.operatorMultiplication 2 (hΦm.toLp _),
    Lp.isInvertible_operatorMultiplication_of_comp_eq_id hΦm hΨm (ae_of_all _ hΨΦ)
    (ae_of_all _ hΦΨ), ?_, fun x ↦ ?_⟩
  · rw [coe_frameEquiv, movingCauchyRiemann_def, cauchyRiemannOn_def,
      jetOperator_comp_subtypeL_comp_frameL (contDiff_mulFrame hg) hST hΦB hΦ'B
        (memLp_top_const _), jetOperator_congr_ae
        (hCR.mono fun z hz ↦ cauchyRiemannJetCoeff_comp_frameJetCoeff_mulFrame hh hw2 hw hz),
      jetOperator_comp_eq_operatorMultiplication_comp hΦm
        (memLp_top_firstOrderJetCoeff_neg_smul _ hlam.measurable hK),
      ContinuousLinearMap.comp_assoc]
  · filter_upwards [coeFn_jetOperator (memLp_frameJetCoeff ((contDiff_mulFrame hg).of_le
      one_le_two) hΦB hΦ'B) (x : Lp (ℂ × ℂ × ℂ) 2 stripMeasure), coeFn_valueL x] with z h₁ h₂
    rw [coe_frameEquiv_apply, h₁, h₂, frameJetCoeff_apply, mulFrame_apply]

end Frame

/-! ### The weight of a bigon -/

section Weight

variable {θ₁ θ₂ : ℝ}

/-- A smooth weight which differs by a bounded function from `min (θ₁ s) (-θ₂ s)`. -/
private def bigonWeight (θ₁ θ₂ s : ℝ) : ℝ := (θ₁ - θ₂) / 2 * s - (θ₁ + θ₂) / 2 * log (cosh s)

/-- The derivative of `bigonWeight`, which runs from `θ₁` to `-θ₂`. -/
private def bigonRate (θ₁ θ₂ s : ℝ) : ℝ := (θ₁ - θ₂) / 2 - (θ₁ + θ₂) / 2 * tanh s

/-- The weight is `C²`. -/
private theorem contDiff_bigonWeight : ContDiff ℝ 2 (bigonWeight θ₁ θ₂) :=
  (contDiff_const.mul contDiff_id).sub
    (contDiff_const.mul (contDiff_cosh.log fun s ↦ (cosh_pos s).ne'))

/-- `bigonRate` is the derivative of `bigonWeight`. -/
private theorem hasDerivAt_bigonWeight (s : ℝ) :
    HasDerivAt (bigonWeight θ₁ θ₂) (bigonRate θ₁ θ₂ s) s := by
  have h := ((hasDerivAt_id s).const_mul ((θ₁ - θ₂) / 2)).sub
    ((hasDerivAt_log_cosh s).const_mul ((θ₁ + θ₂) / 2))
  rwa [mul_one] at h

/-- The derivative of the weight is continuous. -/
private theorem continuous_bigonRate : Continuous (bigonRate θ₁ θ₂) :=
  continuous_const.sub (continuous_const.mul continuous_tanh)

/-- The derivative of the weight tends to `θ₁` at `-∞`. -/
private theorem tendsto_bigonRate_atBot : Tendsto (bigonRate θ₁ θ₂) atBot (𝓝 θ₁) := by
  have h := (tendsto_tanh_atBot.const_mul ((θ₁ + θ₂) / 2)).const_sub ((θ₁ - θ₂) / 2)
  rwa [show (θ₁ - θ₂) / 2 - (θ₁ + θ₂) / 2 * -1 = θ₁ by ring] at h

/-- The derivative of the weight tends to `-θ₂` at `∞`. -/
private theorem tendsto_bigonRate_atTop : Tendsto (bigonRate θ₁ θ₂) atTop (𝓝 (-θ₂)) := by
  have h := (tendsto_tanh_atTop.const_mul ((θ₁ + θ₂) / 2)).const_sub ((θ₁ - θ₂) / 2)
  rwa [show (θ₁ - θ₂) / 2 - (θ₁ + θ₂) / 2 * 1 = -θ₂ by ring] at h

/-- The transversality hypotheses of the model operator for the slope `bigonRate θ₁ θ₂`: the real
line is transverse to its rotations by the limits `θ₁` and `-θ₂` of the slope, and `-θ₂ ≤ θ₁`. -/
private theorem disjoint_span_one_map_rotation_bigonRate (hθ₁ : θ₁ ∈ Ioo 0 π)
    (hθ₂ : θ₂ ∈ Ioo 0 π) :
    Disjoint ℓ ((ℓ).map ((Jℂ).rotation (cos θ₁, sin θ₁) : ℂ →ₗ[ℝ] ℂ)) ∧
      Disjoint ℓ ((ℓ).map ((Jℂ).rotation (cos (-θ₂), sin (-θ₂)) : ℂ →ₗ[ℝ] ℂ)) ∧ -θ₂ ≤ θ₁ :=
  ⟨disjoint_span_one_map_rotation (sin_pos_of_mem_Ioo hθ₁).ne',
    disjoint_span_one_map_rotation (by simpa using (sin_pos_of_mem_Ioo hθ₂).ne'),
    by linarith [hθ₁.1, hθ₂.1]⟩

/-- `min (θ₁ s) (-θ₂ s)` in terms of `|s|`. -/
private theorem min_eq_sub_abs (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) (s : ℝ) :
    min (θ₁ * s) (-(θ₂ * s)) = (θ₁ - θ₂) / 2 * s - (θ₁ + θ₂) / 2 * |s| := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, min_eq_right (by nlinarith)]
    ring
  · rw [abs_of_nonpos hs, min_eq_left (by nlinarith)]
    ring

/-- The weight is at least `min (θ₁ s) (-θ₂ s)`. -/
private theorem min_le_bigonWeight (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) (s : ℝ) :
    min (θ₁ * s) (-(θ₂ * s)) ≤ bigonWeight θ₁ θ₂ s := by
  rw [min_eq_sub_abs h₁ h₂, bigonWeight]
  gcongr
  exact log_cosh_le_abs s

/-- The weight exceeds `min (θ₁ s) (-θ₂ s)` by at most a constant. -/
private theorem bigonWeight_le_min_add (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) (s : ℝ) :
    bigonWeight θ₁ θ₂ s ≤ min (θ₁ * s) (-(θ₂ * s)) + (θ₁ + θ₂) / 2 * log 2 := by
  have h := mul_le_mul_of_nonneg_left (abs_sub_log_two_le_log_cosh s)
    (by positivity : 0 ≤ (θ₁ + θ₂) / 2)
  rw [min_eq_sub_abs h₁ h₂, bigonWeight]
  linarith

/-- The exponential of the weight decays at both ends, so it is square integrable. -/
private theorem memLp_exp_bigonWeight (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) :
    MemLp (fun s ↦ rexp (bigonWeight θ₁ θ₂ s)) 2 := by
  refine ((memLp_exp_neg_mul_abs (lt_min h₁ h₂) 2 two_ne_zero).const_mul
    (rexp ((θ₁ + θ₂) / 2 * log 2))).of_le
    (contDiff_bigonWeight.continuous.rexp.aestronglyMeasurable) (.of_forall fun s ↦ ?_)
  rw [norm_mul, norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le,
    norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp]
  refine (bigonWeight_le_min_add h₁ h₂ s).trans ?_
  have hmin : min (θ₁ * s) (-(θ₂ * s)) ≤ -(min θ₁ θ₂ * |s|) := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      exact (min_le_right _ _).trans (by gcongr; exact min_le_right _ _)
    · rw [abs_of_nonpos hs, mul_neg, neg_neg]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonpos_right (min_le_left _ _) hs)
  linarith

end Weight

/-! ### Regularity in terms of the asymptotics at the corners -/

section Main

variable {h : ℝ × ℝ → ℂ} {θ₁ θ₂ c C : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 π) (hθ₂ : θ₂ ∈ Ioo 0 π)
  (hh : ContDiff ℝ 2 h)
  (hCR : ∀ᵐ z ∂stripMeasure, fderiv ℝ h z (1, 0) + Complex.I * fderiv ℝ h z (0, 1) = 0)
  (hc : 0 < c) (hlow : ∀ z, c * rexp (min (θ₁ * z.1) (-(θ₂ * z.1))) ≤ ‖h z‖)
  (hup : ∀ z, ‖h z‖ ≤ C * rexp (min (θ₁ * z.1) (-(θ₂ * z.1))))
  (hd : ∀ z, ‖fderiv ℝ h z‖ ≤ C * rexp (min (θ₁ * z.1) (-(θ₂ * z.1))))
include hθ₁ hθ₂ hh hCR hc hlow hup hd

/-- The conjugation `exists_equiv_movingCauchyRiemann_comp_eq` for the weight
`bigonWeight θ₁ θ₂`. -/
private theorem exists_equiv_movingCauchyRiemann_comp_eq_bigonRate :
    ∃ (e : H1 ℓ ℓ ≃L[ℝ] jetClosure 2 (movingTestSection (fun s ↦ ℝ ∙ h (s, 0))
        fun s ↦ ℝ ∙ h (s, 1)))
      (G : Lp ℂ 2 stripMeasure →L[ℝ] Lp ℂ 2 stripMeasure), G.IsInvertible ∧
      (movingCauchyRiemann (Jℂ) (fun s ↦ ℝ ∙ h (s, 0))
        fun s ↦ ℝ ∙ h (s, 1)).comp (e : H1 ℓ ℓ →L[ℝ] _) =
        G.comp ((jetOperator 2 stripMeasure fun z ↦ firstOrderJetCoeff
          (LinearMap.toContinuousLinearMap (Jℂ).toLinearMap)
          (-bigonRate θ₁ θ₂ z.1 • ContinuousLinearMap.id ℝ ℂ)).comp (H1 ℓ ℓ).subtypeL) ∧
      ∀ x, (fun z ↦ ((e x : Lp (ℂ × ℂ × ℂ) 2 stripMeasure) z).1) =ᵐ[stripMeasure]
        fun z ↦ unitFrame h (bigonWeight θ₁ θ₂) z * valueL ℓ ℓ 2 x z := by
  obtain ⟨K, hK⟩ := (continuous_bigonRate (θ₁ := θ₁) (θ₂ := θ₂)).exists_forall_norm_le_of_tendsto
    tendsto_bigonRate_atBot tendsto_bigonRate_atTop
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hup 0)) (exp_pos _)
  have hle (z : ℝ × ℝ) : C * rexp (min (θ₁ * z.1) (-(θ₂ * z.1))) ≤
      C * rexp (bigonWeight θ₁ θ₂ z.1) := by
    gcongr
    exact min_le_bigonWeight hθ₁.1 hθ₂.1 z.1
  refine exists_equiv_movingCauchyRiemann_comp_eq hh hCR contDiff_bigonWeight
    hasDerivAt_bigonWeight hK
    (mul_pos hc (exp_pos (-((θ₁ + θ₂) / 2 * log 2)))) (fun z ↦ le_trans ?_ (hlow z))
    (fun z ↦ (hup z).trans (hle z)) fun z ↦ (hd z).trans (hle z)
  rw [mul_assoc, ← exp_add]
  gcongr
  linarith [bigonWeight_le_min_add hθ₁.1 hθ₂.1 z.1]

/-- **The linearization is onto.** Let `h` be a `C²` function which solves `∂s h + i ∂t h = 0` on
the strip and is comparable to `exp (min (θ₁ s) (-θ₂ s))`, with `θ₁, θ₂ ∈ (0, π)`, and whose
derivative is bounded by a multiple of the same function. Then `∂s + i ∂t` maps the `W^{1,2}`
sections of the strip with boundary values in the lines spanned by `h (s, 0)` and `h (s, 1)` onto
`L²`. -/
theorem surjective_movingCauchyRiemann_span :
    Surjective (movingCauchyRiemann (Jℂ) (fun s ↦ ℝ ∙ h (s, 0))
      fun s ↦ ℝ ∙ h (s, 1)) := by
  obtain ⟨e, G, hG, he, -⟩ :=
    exists_equiv_movingCauchyRiemann_comp_eq_bigonRate hθ₁ hθ₂ hh hCR hc hlow hup hd
  obtain ⟨hbot, htop, hle⟩ := disjoint_span_one_map_rotation_bigonRate hθ₁ hθ₂
  have hD := surjective_jetOperator_firstOrderJetCoeff_neg_smul_comp_subtypeL
    stdComplexSymplecticForm_apply_ofComplexModule_eq_inner isLagrangian_span_one
    isLagrangian_span_one (continuous_bigonRate (θ₁ := θ₁) (θ₂ := θ₂)) tendsto_bigonRate_atBot
    tendsto_bigonRate_atTop hbot htop hle
  have h := (ContinuousLinearMap.isInvertible_iff_bijective.1 hG).2.comp hD
  rw [← ContinuousLinearMap.coe_comp, ← he, ContinuousLinearMap.coe_comp] at h
  exact h.of_comp

/-- **The kernel of the linearization is a line**, under the hypotheses of
`TauCeti.StripSobolev.surjective_movingCauchyRiemann_span`. -/
theorem finrank_ker_movingCauchyRiemann_span :
    finrank ℝ (movingCauchyRiemann (Jℂ) (fun s ↦ ℝ ∙ h (s, 0))
      fun s ↦ ℝ ∙ h (s, 1)).ker = 1 := by
  obtain ⟨e, G, hG, he, -⟩ :=
    exists_equiv_movingCauchyRiemann_comp_eq_bigonRate hθ₁ hθ₂ hh hCR hc hlow hup hd
  obtain ⟨hbot, htop, hle⟩ := disjoint_span_one_map_rotation_bigonRate hθ₁ hθ₂
  have hD := finrank_ker_jetOperator_firstOrderJetCoeff_neg_smul_comp_subtypeL_eq_finsum
    stdComplexSymplecticForm_apply_ofComplexModule_eq_inner isLagrangian_span_one
    isLagrangian_span_one (continuous_bigonRate (θ₁ := θ₁) (θ₂ := θ₂)) tendsto_bigonRate_atBot
    tendsto_bigonRate_atTop hbot htop hle
  have hsum := finsum_finrank_span_one_inf_map_rotation (a := -θ₂) (b := θ₁)
    ⟨neg_lt_neg hθ₂.2, neg_neg_iff_pos.2 hθ₂.1⟩ hθ₁
  rw [← LinearMap.map_ker_eq_ker_of_comp_eq _ e.toLinearEquiv.surjective hG.injective
      (congrArg ContinuousLinearMap.toLinearMap he), LinearEquiv.finrank_map_eq]
  exact_mod_cast hD.trans hsum

/-- **The kernel of the linearization is spanned by `h`**, under the hypotheses of
`TauCeti.StripSobolev.surjective_movingCauchyRiemann_span`. For the derivative `h` of a holomorphic
strip these are the infinitesimal translations. -/
theorem exists_ker_movingCauchyRiemann_span_eq_span :
    ∃ x : jetClosure 2 (movingTestSection (fun s ↦ ℝ ∙ h (s, 0))
        fun s ↦ ℝ ∙ h (s, 1)),
      (movingCauchyRiemann (Jℂ) (fun s ↦ ℝ ∙ h (s, 0))
        fun s ↦ ℝ ∙ h (s, 1)).ker = ℝ ∙ x ∧
      (fun z ↦ ((x : Lp (ℂ × ℂ × ℂ) 2 stripMeasure) z).1) =ᵐ[stripMeasure] h := by
  obtain ⟨e, G, hG, he, hev⟩ :=
    exists_equiv_movingCauchyRiemann_comp_eq_bigonRate hθ₁ hθ₂ hh hCR hc hlow hup hd
  obtain ⟨K, hK⟩ := (continuous_bigonRate (θ₁ := θ₁) (θ₂ := θ₂)).exists_forall_norm_le_of_tendsto
    tendsto_bigonRate_atBot tendsto_bigonRate_atTop
  obtain ⟨y, hy, hyv⟩ := exists_jetOperator_firstOrderJetCoeff_neg_smul_eq_zero
    stdComplexSymplecticForm_apply_ofComplexModule_eq_inner isLagrangian_span_one
    isLagrangian_span_one continuous_bigonRate hK hasDerivAt_bigonWeight
    (memLp_exp_bigonWeight hθ₁.1 hθ₂.1)
    (Submodule.mem_span_singleton_self 1) (Submodule.mem_span_singleton_self 1)
  have hx : (fun z ↦ ((e y : Lp (ℂ × ℂ × ℂ) 2 stripMeasure) z).1) =ᵐ[stripMeasure] h := by
    filter_upwards [hev y, hyv] with z h₁ h₂
    rw [h₁, h₂, unitFrame]
    simp only [Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_neg, mul_one]
    field_simp
  refine ⟨e y, eq_span_singleton_of_mem_of_finrank_eq_one
    (finrank_ker_movingCauchyRiemann_span hθ₁ hθ₂ hh hCR hc hlow hup hd) ?_ ?_, hx⟩
  · rw [← LinearMap.map_ker_eq_ker_of_comp_eq _ e.toLinearEquiv.surjective hG.injective
      (congrArg ContinuousLinearMap.toLinearMap he)]
    exact Submodule.mem_map_of_mem hy
  · -- The value `h` of `e y` vanishes nowhere, and the strip has positive measure.
    intro h0
    rw [h0] at hx
    have hne : ∀ᵐ _ ∂stripMeasure, False := by
      filter_upwards [hx, Lp.coeFn_zero (ℂ × ℂ × ℂ) 2 stripMeasure] with z h₁ h₂
      have hz := (mul_pos hc (exp_pos _)).trans_le (hlow z)
      rw [← h₁, Submodule.coe_zero, h₂] at hz
      simp at hz
    have h1 := measure_mono_null (subset_univ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
      (by simpa using ae_iff.1 hne : stripMeasure univ = 0)
    rw [stripMeasure_Icc_prod_Icc] at h1
    simp at h1

end Main

end TauCeti.StripSobolev
