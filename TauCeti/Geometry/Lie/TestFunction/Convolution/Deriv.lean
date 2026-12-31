/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Convolution.Basic
public import TauCeti.Geometry.Lie.TestFunction.RightDeriv.Basic
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv

/-!
# Derivatives of a convolution of test functions

Let `G` be a real Lie group modelled on a complete space and `μ` a measure on `G` that is finite on
compact sets. The left and right differentiations of test functions are the derivatives along the
exponential lines through a point:

`R(X) a (g) = d/dt|₀ a (g exp(tX))`, `L_X a (g) = d/dt|₀ a (exp(tX) g)`

(`TauCeti.LieTestFunction.hasDerivAt_apply_mul_mulInvariantExp_smul_zero`,
`TauCeti.LieTestFunction.hasDerivAt_apply_mulInvariantExp_smul_mul_zero`).
Differentiating the convolution `(a * b) g = ∫ x, a x * b (x⁻¹ g) ∂μ` under the integral sign then
moves each derivative onto one factor:

* `R(X) (a * b) = a * R(X) b`, since `(a * b) (g exp(tX)) = ∫ x, a x * b (x⁻¹ g exp(tX)) ∂μ`;
* `L_X (a * b) = L_X a * b` for a left-invariant measure, since then
  `(a * b) (exp(tX) g) = ∫ x, a (exp(tX) x) * b (x⁻¹ g) ∂μ`.

In both cases the integrand vanishes outside one compact set for every `t`: outside the support
of `a` in the first, and outside `g (supp b)⁻¹` in the second.

## Main results

* `TauCeti.LieTestFunction.rightDeriv_convolution`: `R(X) (a * b) = a * R(X) b`.
* `TauCeti.LieTestFunction.leftDeriv_convolution`: `L_X (a * b) = L_X a * b` for a left-invariant
  measure.
* `TauCeti.LieTestFunction.leftDerivWord_convolution` extends the left derivative formula to
  arbitrary words.
* `TauCeti.LieTestFunction.hasDerivAt_integral_mul_apply_mul_mulInvariantExp_smul_zero`: for a
  locally integrable function `u` and a left-invariant measure, the derivative of
  `∫ y, a y * u (g * y) ∂μ` in `g` along `X` is `∫ y, (-L_X a) y * u (g * y) ∂μ`.

## References

* J. R. Getz, *An introduction to automorphic representations*, §3.3.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Manifold Pointwise

namespace TauCeti

namespace LieTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Derivatives of convolutions -/

variable [I.Boundaryless] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ]

/-- **Right differentiation acts on the second factor of a convolution**:
`R(X) (a * b) = a * R(X) b`. -/
theorem rightDeriv_convolution (X : GroupLieAlgebra I G) (a b : LieTestFunction I G) :
    rightDeriv X (convolution μ a b) = convolution μ a (rightDeriv X b) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  ext g
  let e : ℝ → G := fun t ↦ mulInvariantExp (I := I) (G := G) (t • X)
  have he : ContMDiff 𝓘(ℝ, ℝ) I ∞ e := contMDiff_mulInvariantExp_smul X
  let f : ℝ → G → ℂ := fun t x ↦ a x * b (x⁻¹ * (g * e t))
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ (uncurry f) :=
    ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp (a.contMDiff.comp contMDiff_snd)).clm_apply
      (b.contMDiff.comp (contMDiff_snd.inv.mul (contMDiff_const.mul (he.comp contMDiff_fst))))
  have hK := a.hasCompactSupport.isCompact
  have hderiv := hK.hasDerivAt_parametric_integral (μ := μ) (t₀ := 0) (f := f)
    (isClosed_tsupport _).measurableSet hK.measure_lt_top.ne
    (fun x _ ↦ (hf (0, x)).of_le (by simp))
    (.of_forall fun t x hx ↦ by simp [f, image_eq_zero_of_notMem_tsupport hx])
  have hfx (x : G) : deriv (fun s ↦ f s x) 0 = a x * rightDeriv X b (x⁻¹ * g) := by
    have h := (hasDerivAt_apply_mul_mulInvariantExp_smul_zero X b (x⁻¹ * g)).const_mul (a x)
    simp only [mul_assoc] at h
    exact h.deriv
  simp only [hfx] at hderiv
  refine (hasDerivAt_apply_mul_mulInvariantExp_smul_zero X (convolution μ a b) g).unique ?_
  simpa [f, e] using hderiv

/-- **Left differentiation acts on the first factor of a convolution** for a left-invariant
measure: `L_X (a * b) = L_X a * b`. -/
theorem leftDeriv_convolution [MeasurableMul G] [μ.IsMulLeftInvariant] (X : GroupLieAlgebra I G)
    (a b : LieTestFunction I G) :
    leftDeriv X (convolution μ a b) = convolution μ (leftDeriv X a) b := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  ext g
  let e : ℝ → G := fun t ↦ mulInvariantExp (I := I) (G := G) (t • X)
  have he : ContMDiff 𝓘(ℝ, ℝ) I ∞ e := contMDiff_mulInvariantExp_smul X
  let f : ℝ → G → ℂ := fun t x ↦ a (e t * x) * b (x⁻¹ * g)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ (uncurry f) :=
    ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp
      (a.contMDiff.comp ((he.comp contMDiff_fst).mul contMDiff_snd))).clm_apply
      (b.contMDiff.comp (contMDiff_snd.inv.mul contMDiff_const))
  -- the integrand vanishes unless `x⁻¹ * g ∈ tsupport b`, a compact condition on `x`
  let K : Set G := (fun y ↦ g * y⁻¹) '' tsupport b
  have hK : IsCompact K := b.hasCompactSupport.isCompact.image (by fun_prop)
  have hKb {x : G} (hx : x ∉ K) : x⁻¹ * g ∉ tsupport b := fun h ↦ hx ⟨x⁻¹ * g, h, by group⟩
  have hderiv := hK.hasDerivAt_parametric_integral (μ := μ) (t₀ := 0) (f := f)
    hK.isClosed.measurableSet hK.measure_lt_top.ne
    (fun x _ ↦ (hf (0, x)).of_le (by simp))
    (.of_forall fun t x hx ↦ by simp [f, image_eq_zero_of_notMem_tsupport (hKb hx)])
  have hfx (x : G) : deriv (fun s ↦ f s x) 0 = leftDeriv X a x * b (x⁻¹ * g) :=
    ((hasDerivAt_apply_mulInvariantExp_smul_mul_zero X a x).mul_const (b (x⁻¹ * g))).deriv
  simp only [hfx] at hderiv
  refine (hasDerivAt_apply_mulInvariantExp_smul_mul_zero X (convolution μ a b) g).unique ?_
  -- substitute `x ↦ exp(tX) x` in `(a * b) (exp(tX) g)`
  have hconv (t : ℝ) :
      convolution μ a b (mulInvariantExp (I := I) (G := G) (t • X) * g) = ∫ x, f t x ∂μ := by
    rw [convolution_apply, ← integral_mul_left_eq_self _ (e t)]
    simp [f, e, mul_assoc]
  rw [funext hconv, convolution_apply]
  exact hderiv

/-- Iterated left differentiation of a convolution acts on its first factor. -/
theorem leftDerivWord_convolution [MeasurableMul G] [μ.IsMulLeftInvariant]
    (w : List (GroupLieAlgebra I G)) (a b : LieTestFunction I G) :
    leftDerivWord w (convolution μ a b) = convolution μ (leftDerivWord w a) b := by
  induction w with
  | nil => simp
  | cons X w ih => simp only [leftDerivWord_cons, LinearMap.comp_apply, ih, leftDeriv_convolution]

/-! ### Derivatives of integrals against translates -/

attribute [local instance] ContMDiffMul.boundarylessManifold

omit [I.Boundaryless] [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ] in
/-- **The derivative of an integral against right translates falls on the test function.** For a
left-invariant measure `μ` and a locally integrable function `u` on `G`,
`d/dt|₀ ∫ a(y) u(g exp(tX) y) dμ(y) = ∫ (-L_X a)(y) u(g y) dμ(y)`. -/
theorem hasDerivAt_integral_mul_apply_mul_mulInvariantExp_smul_zero [BorelSpace G]
    [μ.IsMulLeftInvariant] (X : GroupLieAlgebra I G) (a : LieTestFunction I G) {u : G → ℂ}
    (hu : LocallyIntegrable u μ) (g : G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    HasDerivAt (fun t : ℝ ↦ ∫ y, a y * u (g * mulInvariantExp (I := I) (G := G) (t • X) * y) ∂μ)
      (∫ y, (-leftDeriv X a) y * u (g * y) ∂μ) 0 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  let e : ℝ → G := fun t ↦ mulInvariantExp (I := I) (G := G) (t • X)
  have he : Continuous e := (contMDiff_mulInvariantExp_smul X).continuous
  have hug : LocallyIntegrable (fun y ↦ u (g * y)) μ :=
    (locallyIntegrable_map_homeomorph (Homeomorph.mulLeft g)).1 <| by
      rwa [Homeomorph.coe_mulLeft, map_mul_left_eq_self]
  have hint (b : LieTestFunction I G) (t : ℝ) :
      Integrable (fun y ↦ b ((e t)⁻¹ * y) * u (g * y)) μ :=
    hug.integrable_smul_left_of_hasCompactSupport (b.continuous.comp (continuous_const_mul _))
      (b.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft (e t)⁻¹))
  obtain ⟨C, hC⟩ := (-leftDeriv X a).continuous.bounded_above_of_compact_support
    (-leftDeriv X a).hasCompactSupport
  -- for `|t| ≤ 1` the differentiated integrand vanishes unless `y ∈ exp(tX) * supp (L_X a)`
  let K : Set G := e '' Icc (-1) 1 * tsupport (-leftDeriv X a)
  have hK : IsCompact K :=
    (isCompact_Icc.image he).mul (-leftDeriv X a).hasCompactSupport.isCompact
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun t y ↦ a ((e t)⁻¹ * y) * u (g * y))
    (F' := fun t y ↦ (-leftDeriv X a) ((e t)⁻¹ * y) * u (g * y))
    (bound := K.indicator fun y ↦ C * ‖u (g * y)‖)
    (Icc_mem_nhds (by simp : (-1 : ℝ) < 0) one_pos)
    (.of_forall fun t ↦ (hint a t).aestronglyMeasurable) (hint a 0)
    (hint (-leftDeriv X a) 0).aestronglyMeasurable
    (.of_forall fun y t ht ↦ ?_)
    ((integrable_indicator_iff hK.isClosed.measurableSet).2
      ((hug.integrableOn_isCompact hK).norm.const_mul C))
    (.of_forall fun y t _ ↦ ?_)).2
  · -- substitute `y ↦ exp(-tX) y`
    refine (hderiv.congr_deriv (by simp [e])).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    simpa [e, mul_assoc] using
      (integral_mul_left_eq_self (μ := μ) (fun y ↦ a y * u (g * e t * y)) (e t)⁻¹).symm
  · rw [norm_mul]
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      gcongr
      exact hC _
    · have hy' : (e t)⁻¹ * y ∉ tsupport (-leftDeriv X a) := fun h ↦
        hy ⟨e t, mem_image_of_mem e ht, _, h, mul_inv_cancel_left _ _⟩
      simp [image_eq_zero_of_notMem_tsupport hy', indicator_of_notMem hy]
  · have h := hasDerivAt_apply_mulInvariantExp_smul_mul_zero X a ((e t)⁻¹ * y)
    rw [← sub_self t] at h
    have h' := (h.scomp t ((hasDerivAt_id t).const_sub t)).mul_const (u (g * y))
    refine (h'.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    have hs : t - s + -t = -s := by ring
    simp [e, ← mul_assoc, ← mulInvariantExp_neg, ← mulInvariantExp_add_smul, ← neg_smul, hs]

end LieTestFunction

end TauCeti
