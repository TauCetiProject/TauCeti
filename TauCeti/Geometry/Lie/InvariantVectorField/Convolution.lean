/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
public import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Lie.InvariantVectorField.Frame
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Weighted
import TauCeti.Geometry.Manifold.VectorField.Frame.Complete

/-!
# Convolution with an integrable function on a Lie group

Let `G` be a real Lie group with a measure `μ` finite on compact sets, let `a` be a continuous
integrable function on `G` and let `b` be a smooth function all of whose iterated right derivatives
`R_v b` are bounded, where `R_X b (g) = d/dt|₀ b (g exp(tX))`. For a continuous bilinear map `L` the
convolution `x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ` is smooth and its right derivatives are the
convolutions of `a` with `R_v b`. No function needs to have compact support and `a` is not
differentiated.

For the proof, restrict the integral to the sets of a compact exhaustion of `G`. The restricted
integrals are smooth and their right derivatives converge uniformly on `G`, so the limit is smooth
(`IsLocalFrameOn.exists_contMDiff_tendstoUniformlyOn_frameDerivWord`).

## Main results

* `ContinuousLinearMap.integrable_apply_apply_inv_mul`: the integrand is integrable.
* `ContMDiff.hasDerivAt_apply_mul_mulInvariantExp_smul`: the derivative of `t ↦ b (g exp(tX))` at
  every time.
* `ContinuousLinearMap.contMDiff_integral_inv_mul_of_integrable`: the convolution is smooth.
* `ContinuousLinearMap.frameDerivWord_integral_inv_mul_of_integrable`: its right derivatives.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-! ### The integrand -/

section Integrand

variable {G E₁ E₂ F : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure G} (L : E₁ →L[ℝ] E₂ →L[ℝ] F)
  {a : G → E₁} {b : G → E₂}

/-- The convolution integrand of an integrable function and a bounded continuous function is
integrable. -/
theorem _root_.ContinuousLinearMap.integrable_apply_apply_inv_mul (ha : Integrable a μ)
    (hb : Continuous b) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) (x : G) :
    Integrable (fun y ↦ L (a y) (b (y⁻¹ * x))) μ :=
  L.integrable_of_bilin_of_bdd_right B ha
    (hb.comp (by fun_prop : Continuous fun y : G ↦ y⁻¹ * x)).aestronglyMeasurable
    (.of_forall fun y ↦ hB _)

/-- Restricting the integral to large compact sets changes the convolution of an integrable function
with a bounded continuous function by a uniformly small amount. -/
private theorem tendstoUniformlyOn_setIntegral [T2Space G] (K : CompactExhaustion G)
    (ha : Integrable a μ) (hb : Continuous b) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) (s : Set G) :
    TendstoUniformlyOn (fun n x ↦ ∫ y in K n, L (a y) (b (y⁻¹ * x)) ∂μ)
      (fun x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ) atTop s := by
  have hKm (n : ℕ) : MeasurableSet (K n) := (K.isCompact n).isClosed.measurableSet
  have ht : Tendsto (fun n ↦ ‖L‖ * (∫ y in (K n)ᶜ, ‖a y‖ ∂μ) * B) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (μ := μ) (f := fun y ↦ ‖a y‖)
      (s := fun n ↦ (K n)ᶜ) (fun n ↦ (hKm n).compl)
      (fun m n hmn ↦ compl_subset_compl.2 (K.subset hmn)) ⟨0, ha.norm.integrableOn⟩
    rw [← compl_iUnion, K.iUnion_eq, compl_univ, setIntegral_empty] at h
    simpa using (h.const_mul ‖L‖).mul_const B
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with n hn x _
  have hi := L.integrable_apply_apply_inv_mul ha hb hB x
  rw [dist_eq_norm, ← integral_add_compl (hKm n) hi, add_sub_cancel_left]
  refine (norm_integral_le_of_norm_le (g := fun y ↦ ‖L‖ * ‖a y‖ * B)
    ((ha.norm.const_mul _).mul_const _).integrableOn (.of_forall fun y ↦ ?_)).trans_lt ?_
  · exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hB _) (by positivity))
  · rwa [integral_mul_const, integral_const_mul]

end Integrand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Differentiation along exponential lines -/

local instance instContMDiffMulOneConvolution : ContMDiffMul I 1 G :=
  ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)

local instance instBoundarylessManifoldConvolution : BoundarylessManifold I G :=
  ContMDiffMul.boundarylessManifold

/-- **Right differentiation is the derivative along right exponential lines**, at every time:
`d/dt b (g exp(tX)) = R_X b (g exp(tX))`. -/
theorem _root_.ContMDiff.hasDerivAt_apply_mul_mulInvariantExp_smul [CompleteSpace E]
    {b : G → F} (hb : ContMDiff I 𝓘(ℝ, F) ∞ b) (X : GroupLieAlgebra I G) (g : G) (t : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    HasDerivAt (fun s : ℝ ↦ b (g * mulInvariantExp (I := I) (G := G) (s • X)))
      (frameDeriv I mulInvariantVectorField X b
        (g * mulInvariantExp (I := I) (G := G) (t • X))) t := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  rw [frameDeriv_apply]
  have h := (hb.mdifferentiableAt (x := g * mulInvariantExp (I := I) (G := G) (t • X))
    (by simp)).hasMFDerivAt.hasDerivAt_comp_mul_mulInvariantExp_smul_zero X
  rw [← sub_self t] at h
  refine (h.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  simp only [mul_assoc, ← mulInvariantExp_add_smul, add_sub_cancel]

/-! ### Convolution -/

variable [FiniteDimensional ℝ E] [MeasurableSpace G] [OpensMeasurableSpace G]
  [SecondCountableTopology G] {μ : Measure G} (L : E₁ →L[ℝ] E₂ →L[ℝ] F) {a : G → E₁} {b : G → E₂}

/-- A right derivative of a convolution, once the convolution is known to be smooth. -/
private theorem frameDeriv_integral_inv_mul (ha : Integrable a μ) (hb : ContMDiff I 𝓘(ℝ, E₂) ∞ b)
    {B B' : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) (X : GroupLieAlgebra I G)
    (hB' : ∀ x, ‖frameDeriv I mulInvariantVectorField X b x‖ ≤ B')
    (hs : ContMDiff I 𝓘(ℝ, F) ∞ fun x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ) :
    frameDeriv I mulInvariantVectorField X (fun x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ) =
      fun x ↦ ∫ y, L (a y) (frameDeriv I mulInvariantVectorField X b (y⁻¹ * x)) ∂μ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := FiniteDimensional.completeSpace ℝ E
  have hb' := hb.frameDeriv contMDiff_mulInvariantVectorField_infty X
  funext x
  have h₁ := hs.hasDerivAt_apply_mul_mulInvariantExp_smul X x 0
  have h₂ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun (t : ℝ) y ↦ L (a y) (b (y⁻¹ * (x * mulInvariantExp (I := I) (G := G) (t • X)))))
    (F' := fun (t : ℝ) y ↦ L (a y) (frameDeriv I mulInvariantVectorField X b
      (y⁻¹ * (x * mulInvariantExp (I := I) (G := G) (t • X)))))
    (bound := fun y ↦ ‖L‖ * ‖a y‖ * B') univ_mem
    (.of_forall fun t ↦ (L.integrable_apply_apply_inv_mul ha hb.continuous hB _).1)
    (L.integrable_apply_apply_inv_mul ha hb.continuous hB _)
    (L.integrable_apply_apply_inv_mul ha hb'.continuous hB' _).1
    (.of_forall fun y t _ ↦ (L.le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_left (hB' _) (by positivity)))
    ((ha.norm.const_mul _).mul_const _) (.of_forall fun y t _ ↦ by
      have h := (hb.hasDerivAt_apply_mul_mulInvariantExp_smul X (y⁻¹ * x) t)
      simp only [mul_assoc] at h
      exact (L (a y)).hasFDerivAt.comp_hasDerivAt t h)).2
  simpa using h₁.unique h₂

/-- Iterated right derivatives of a convolution, once the convolution is known to be smooth. -/
private theorem frameDerivWord_integral_inv_mul (ha : Integrable a μ)
    (hb : ContMDiff I 𝓘(ℝ, E₂) ∞ b)
    (hB : ∀ v : List (GroupLieAlgebra I G), ∃ B : ℝ, ∀ x,
      ‖frameDerivWord I mulInvariantVectorField v b x‖ ≤ B)
    (hs : ContMDiff I 𝓘(ℝ, F) ∞ fun x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ)
    (v : List (GroupLieAlgebra I G)) :
    frameDerivWord I mulInvariantVectorField v (fun x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ) =
      fun x ↦ ∫ y, L (a y) (frameDerivWord I mulInvariantVectorField v b (y⁻¹ * x)) ∂μ := by
  induction v with
  | nil => simp only [frameDerivWord_nil]
  | cons X v ih =>
    obtain ⟨B, hB₁⟩ := hB v
    obtain ⟨B', hB₂⟩ := hB (X :: v)
    simp only [frameDerivWord_cons] at hB₂ ⊢
    rw [ih, frameDeriv_integral_inv_mul L ha
      (hb.frameDerivWord contMDiff_mulInvariantVectorField_infty v) hB₁ X hB₂]
    exact ih ▸ hs.frameDerivWord contMDiff_mulInvariantVectorField_infty v

variable [I.Boundaryless] [IsFiniteMeasureOnCompacts μ]

/-- **Smoothness of a convolution without compact support.** If `a` is continuous and integrable
and all iterated right derivatives of the smooth function `b` are bounded, then the convolution
`x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ` is smooth, for every continuous bilinear map `L`. Only `b` is
differentiated. -/
theorem _root_.ContinuousLinearMap.contMDiff_integral_inv_mul_of_integrable (hac : Continuous a)
    (ha : Integrable a μ) (hb : ContMDiff I 𝓘(ℝ, E₂) ∞ b)
    (hB : ∀ v : List (GroupLieAlgebra I G), ∃ B : ℝ, ∀ x,
      ‖frameDerivWord I mulInvariantVectorField v b x‖ ≤ B) :
    ContMDiff I 𝓘(ℝ, F) ∞ fun x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ := by
  by_cases hF : CompleteSpace F
  swap
  · simpa only [integral_of_not_completeSpace hF] using contMDiff_const
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  let K : CompactExhaustion G := CompactExhaustion.choice G
  let f (n : ℕ) (x : G) : F := ∫ y in K n, L (a y) (b (y⁻¹ * x)) ∂μ
  have hf (n : ℕ) : ContMDiff I 𝓘(ℝ, F) ∞ (f n) := fun x₀ ↦
    (K.isCompact n).contMDiffAt_parametric_setIntegral_clm (J := I) L.flip
      (K.isCompact n).measure_lt_top.ne
      (fun y _ ↦ (hb.comp (contMDiff_snd.inv.mul contMDiff_fst)).contMDiffAt) hac.continuousOn
  let V := Module.finBasis ℝ (GroupLieAlgebra I G)
  have hlim (w : List (Fin (Module.finrank ℝ (GroupLieAlgebra I G)))) (s : Set G) :
      TendstoUniformlyOn
        (fun n ↦ frameDerivWord I (fun j ↦ mulInvariantVectorField (V j)) w (f n))
        (fun x ↦ ∫ y, L (a y)
          (frameDerivWord I mulInvariantVectorField (w.map V) b (y⁻¹ * x)) ∂μ) atTop s := by
    obtain ⟨B, hB'⟩ := hB (w.map V)
    simp only [← frameDerivWord_map (V := mulInvariantVectorField) (b := V)]
    refine (tendstoUniformlyOn_setIntegral L K ha
      (hb.frameDerivWord contMDiff_mulInvariantVectorField_infty (w.map V)).continuous hB' s).congr
      (.of_forall fun n x _ ↦ ?_)
    exact (congrFun (frameDerivWord_integral_inv_mul L ha.integrableOn hb hB (hf n) (w.map V))
      x).symm
  obtain ⟨h, hh, hh'⟩ := (isLocalFrameOn_mulInvariantVectorField V)
    |>.exists_contMDiff_tendstoUniformlyOn_frameDerivWord (l := atTop) hf
      fun w s _ ↦ (hlim w s).uniformCauchySeqOn
  convert hh using 1
  funext x
  simpa using tendsto_nhds_unique ((hlim [] {x}).tendsto_at rfl)
    ((hh' [] {x} isCompact_singleton).tendsto_at rfl)

/-- **Right derivatives of a convolution without compact support** fall on the second factor:
`R_v (a * b) = a * R_v b`, if `a` is continuous and integrable and all iterated right derivatives of
the smooth function `b` are bounded. -/
theorem _root_.ContinuousLinearMap.frameDerivWord_integral_inv_mul_of_integrable
    (hac : Continuous a) (ha : Integrable a μ) (hb : ContMDiff I 𝓘(ℝ, E₂) ∞ b)
    (hB : ∀ v : List (GroupLieAlgebra I G), ∃ B : ℝ, ∀ x,
      ‖frameDerivWord I mulInvariantVectorField v b x‖ ≤ B) (v : List (GroupLieAlgebra I G)) :
    frameDerivWord I mulInvariantVectorField v (fun x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ) =
      fun x ↦ ∫ y, L (a y) (frameDerivWord I mulInvariantVectorField v b (y⁻¹ * x)) ∂μ :=
  frameDerivWord_integral_inv_mul L ha hb hB
    (L.contMDiff_integral_inv_mul_of_integrable hac ha hb hB) v

end TauCeti
