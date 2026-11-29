/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Convolution.Basic
public import TauCeti.Geometry.Lie.TestFunction.RightDeriv.Basic
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv

/-!
# Derivatives of a convolution of test functions

Let `G` be a real Lie group and `μ` a measure on `G` that is finite on compact sets.
For each Lie algebra vector `X`, `Manifold.exists_contMDiffAt_curveVelocity_eq` gives a local
`C¹` curve `γ` through the identity with velocity `X`. The proofs differentiate the convolution
`(a * b) g = ∫ x, a x * b (x⁻¹ g) ∂μ` along translations of `γ` using
`IsCompact.hasDerivAt_parametric_integral` and the translated-curve formulas
`TauCeti.LieTestFunction.hasDerivAt_apply_mul_curve` and
`TauCeti.LieTestFunction.hasDerivAt_apply_curve_mul`:

* `R(X) (a * b) = a * R(X) b`, since `(a * b) (g * γ t) = ∫ x, a x * b (x⁻¹ * (g * γ t)) ∂μ`;
* `L_X (a * b) = L_X a * b` for a left-invariant measure, since then
  `(a * b) (γ t * g) = ∫ x, a (γ t * x) * b (x⁻¹ * g) ∂μ`.

In both cases the integrand vanishes outside one compact set for every `t`: outside the support
of `a` in the first, and outside `g (supp b)⁻¹` in the second. Neither identity needs a complete
model space or a boundaryless model.

## Main results

* `TauCeti.LieTestFunction.rightDeriv_convolution`: `R(X) (a * b) = a * R(X) b`.
* `TauCeti.LieTestFunction.leftDeriv_convolution`,
  `MeasureTheory.Measure.leftDerivWord_convolution`:
  left differentiation acts on the first factor for a left-invariant measure.

## References

* J. R. Getz, *An introduction to automorphic representations*, §3.3.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace LieTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Derivatives of convolutions -/

variable [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ]

/-- **Right differentiation acts on the second factor of a convolution**:
`R(X) (a * b) = a * R(X) b`. -/
theorem rightDeriv_convolution (X : GroupLieAlgebra I G) (a b : LieTestFunction I G) :
    rightDeriv X (convolution μ a b) = convolution μ a (rightDeriv X b) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have hi : I.IsInteriorPoint (1 : G) := ContMDiffMul.isInteriorPoint (n := ∞) (by simp) 1
  obtain ⟨γ, hγ₀, hγ, hvel⟩ := Manifold.exists_contMDiffAt_curveVelocity_eq (n := 1) 1 hi X 0
  have hγ' := hγ.mdifferentiableAt one_ne_zero
  ext g
  let f : ℝ → G → ℂ := fun t x ↦ a x * b (x⁻¹ * (g * γ t))
  have hf (x : G) : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) 1 (uncurry f) (0, x) := by
    have ha : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) 1 (fun p : ℝ × G ↦ a p.2) (0, x) :=
      ((a.contMDiff.comp contMDiff_snd).of_le (by simp)).contMDiffAt
    have hb : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) 1
        (fun p : ℝ × G ↦ b (p.2⁻¹ * (g * γ p.1))) (0, x) :=
      (b.contMDiff.of_le (by simp)).contMDiffAt.comp (0, x)
        (contMDiff_snd.contMDiffAt.inv.mul
          (contMDiff_const.contMDiffAt.mul (hγ.comp (0, x) contMDiff_fst.contMDiffAt)))
    rw [uncurry_def]
    exact ha.mul hb
  have hK := a.hasCompactSupport.isCompact
  have hderiv := hK.hasDerivAt_parametric_integral (μ := μ) (t₀ := 0) (f := f)
    (isClosed_tsupport _).measurableSet hK.measure_lt_top.ne (fun x _ ↦ hf x)
    (.of_forall fun t x hx ↦ by simp only [f, image_eq_zero_of_notMem_tsupport hx, zero_mul])
  have hfx (x : G) : deriv (fun s ↦ f s x) 0 = a x * rightDeriv X b (x⁻¹ * g) := by
    have h := (b.hasDerivAt_apply_mul_curve (x⁻¹ * g) hγ' hγ₀ hvel).const_mul (a x)
    simp only [mul_assoc] at h
    exact h.deriv
  simp only [hfx] at hderiv
  refine ((convolution μ a b).hasDerivAt_apply_mul_curve g hγ' hγ₀ hvel).unique ?_
  simpa only [convolution_apply, f] using hderiv

/-- **Left differentiation acts on the first factor of a convolution** for a left-invariant
measure: `L_X (a * b) = L_X a * b`. -/
theorem leftDeriv_convolution [μ.IsMulLeftInvariant]
    (a b : LieTestFunction I G) (X : GroupLieAlgebra I G) :
    leftDeriv X (convolution μ a b) = convolution μ (leftDeriv X a) b := by
  have hi : I.IsInteriorPoint (1 : G) := ContMDiffMul.isInteriorPoint (n := ∞) (by simp) 1
  obtain ⟨γ, hγ₀, hγ, hvel⟩ := Manifold.exists_contMDiffAt_curveVelocity_eq (n := 1) 1 hi X 0
  have hγ' := hγ.mdifferentiableAt one_ne_zero
  ext g
  let c := leftTranslate g (inversion b)
  have hc (x : G) : c x = b (x⁻¹ * g) := by
    simp only [c, leftTranslate_apply, inversion_apply, mul_inv_rev, inv_inv]
  let f : ℝ → G → ℂ := fun t x ↦ a (γ t * x) * c x
  have hf (x : G) : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) 1 (uncurry f) (0, x) := by
    have ha : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) 1 (fun p ↦ a (γ p.1 * p.2)) (0, x) :=
      ((a.contMDiff.of_le (by simp)).contMDiffAt.comp (0, x)
        ((hγ.comp (0, x) contMDiff_fst.contMDiffAt).mul contMDiff_snd.contMDiffAt))
    have hc' : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) 1 (fun p : ℝ × G ↦ c p.2) (0, x) :=
      ((c.contMDiff.comp contMDiff_snd).of_le (by simp)).contMDiffAt
    rw [uncurry_def]
    exact ha.mul hc'
  have hK := c.hasCompactSupport.isCompact
  have hderiv := hK.hasDerivAt_parametric_integral (μ := μ) (t₀ := 0) (f := f)
    (isClosed_tsupport _).measurableSet hK.measure_lt_top.ne (fun x _ ↦ hf x)
    (.of_forall fun t x hx ↦ by simp only [f, image_eq_zero_of_notMem_tsupport hx, mul_zero])
  have hfx (x : G) : deriv (fun s ↦ f s x) 0 = leftDeriv X a x * c x :=
    ((a.hasDerivAt_apply_curve_mul x hγ' hγ₀ hvel).mul_const (c x)).deriv
  simp only [hfx, hc] at hderiv
  refine ((convolution μ a b).hasDerivAt_apply_curve_mul g hγ' hγ₀ hvel).unique ?_
  have hconv (t : ℝ) : convolution μ a b (γ t * g) = ∫ x, f t x ∂μ := by
    have ht := congrArg (fun c : LieTestFunction I G ↦ c g)
      (leftTranslate_convolution μ (γ t)⁻¹ a b)
    simpa only [leftTranslate_apply, inv_inv, convolution_apply, f, hc] using ht
  rwa [funext hconv, convolution_apply]

/-- Iterated left differentiation of a convolution against a left-invariant measure acts on
the first factor. -/
theorem _root_.MeasureTheory.Measure.leftDerivWord_convolution [μ.IsMulLeftInvariant]
    (a b : LieTestFunction I G) (w : List (GroupLieAlgebra I G)) :
    leftDerivWord w (convolution μ a b) = convolution μ (leftDerivWord w a) b := by
  induction w with
  | nil => simp only [leftDerivWord_nil, LinearMap.id_apply]
  | cons X w ih =>
    rw [leftDerivWord_cons, LinearMap.comp_apply, ih, leftDeriv_convolution, LinearMap.comp_apply]

end LieTestFunction

end TauCeti
