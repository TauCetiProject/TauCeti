/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Lie.InvariantVectorField.Exponential
import TauCeti.Geometry.Lie.InvariantVectorField.Frame
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Weighted
import TauCeti.Geometry.Manifold.VectorField.Frame.Complete
import TauCeti.MeasureTheory.Group.Convolution.Bilinear

/-!
# Convolution with an integrable function on a Lie group

Let `G` be a real Lie group with a measure `μ` finite on compact sets, let `a` be an integrable
function on `G` and let `b` be a smooth function all of whose iterated right derivatives `R_v b` are
bounded, where `R_X b (g) = d/dt|₀ b (g exp(tX))`. For a continuous bilinear map `L` the convolution
`x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ` is smooth and its right derivatives are the convolutions of `a`
with `R_v b`. No function needs to have compact support and `a` need not be continuous.

For the proof, approximate `a` in `L¹` by continuous functions with compact support. Their
convolutions with `b` are smooth, and the right derivatives of these converge uniformly on `G`, so
the limit is smooth (`IsLocalFrameOn.exists_contMDiff_tendstoUniformlyOn_frameDerivWord`).

## Main results

* `ContinuousLinearMap.contMDiff_integral_inv_mul_of_integrable`: the convolution is smooth.
* `ContinuousLinearMap.frameDerivWord_integral_inv_mul_of_integrable`: its right derivatives.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [FiniteDimensional ℝ E] [MeasurableSpace G] [BorelSpace G]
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
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  have := FiniteDimensional.completeSpace ℝ E
  have hb' := hb.frameDeriv contMDiff_mulInvariantVectorField_infty X
  funext x
  have h₁ := (hs.mdifferentiableAt (by simp)).hasDerivAt_apply_mul_mulInvariantExp_smul
    (X := X) (g := x) (t := 0)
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
      have h := (hb.mdifferentiableAt (by simp)).hasDerivAt_apply_mul_mulInvariantExp_smul
        (X := X) (g := y⁻¹ * x) (t := t)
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

/-- **Smoothness of a convolution without compact support.** If `a` is integrable and all iterated
right derivatives of the smooth function `b` are bounded, then the convolution
`x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ` is smooth, for every continuous bilinear map `L`. Only `b` is
differentiated. -/
theorem _root_.ContinuousLinearMap.contMDiff_integral_inv_mul_of_integrable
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
  -- Approximate `a` in `L¹` by continuous functions with compact support.
  choose a' ha'K ha'ε ha'c ha' using fun n : ℕ ↦
    ha.exists_hasCompactSupport_integral_sub_le (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hlim' : Tendsto (fun n ↦ ∫ y, ‖a y - a' n y‖ ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ integral_nonneg fun y ↦ norm_nonneg _) ha'ε
      tendsto_one_div_add_atTop_nhds_zero_nat
  let f (n : ℕ) (x : G) : F := ∫ y, L (a' n y) (b (y⁻¹ * x)) ∂μ
  have hf (n : ℕ) : ContMDiff I 𝓘(ℝ, F) ∞ (f n) :=
    L.contMDiff_integral_inv_mul (ha'c n) (ha'K n) (ha'K n).measure_lt_top.ne hb
  let V := Module.finBasis ℝ (GroupLieAlgebra I G)
  have hlim (w : List (Fin (Module.finrank ℝ (GroupLieAlgebra I G)))) (s : Set G) :
      TendstoUniformlyOn
        (fun n ↦ frameDerivWord I (fun j ↦ mulInvariantVectorField (V j)) w (f n))
        (fun x ↦ ∫ y, L (a y)
          (frameDerivWord I mulInvariantVectorField (w.map V) b (y⁻¹ * x)) ∂μ) atTop s := by
    obtain ⟨B, hB'⟩ := hB (w.map V)
    simp only [← frameDerivWord_map (V := mulInvariantVectorField) (b := V)]
    refine ((L.tendstoUniformly_integral_inv_mul ha' ha hlim'
      (hb.frameDerivWord contMDiff_mulInvariantVectorField_infty (w.map V)).continuous
      hB').tendstoUniformlyOn (s := s)).congr (.of_forall fun n x _ ↦ ?_)
    exact (congrFun (frameDerivWord_integral_inv_mul L (ha' n) hb hB (hf n) (w.map V)) x).symm
  obtain ⟨h, hh, hh'⟩ := (isLocalFrameOn_mulInvariantVectorField V)
    |>.exists_contMDiff_tendstoUniformlyOn_frameDerivWord (l := atTop) hf
      fun w s _ ↦ (hlim w s).uniformCauchySeqOn
  convert hh using 1
  funext x
  simpa using tendsto_nhds_unique ((hlim [] {x}).tendsto_at rfl)
    ((hh' [] {x} isCompact_singleton).tendsto_at rfl)

/-- **Right derivatives of a convolution without compact support** fall on the second factor:
`R_v (a * b) = a * R_v b`, if `a` is integrable and all iterated right derivatives of the smooth
function `b` are bounded. -/
theorem _root_.ContinuousLinearMap.frameDerivWord_integral_inv_mul_of_integrable
    (ha : Integrable a μ) (hb : ContMDiff I 𝓘(ℝ, E₂) ∞ b)
    (hB : ∀ v : List (GroupLieAlgebra I G), ∃ B : ℝ, ∀ x,
      ‖frameDerivWord I mulInvariantVectorField v b x‖ ≤ B) (v : List (GroupLieAlgebra I G)) :
    frameDerivWord I mulInvariantVectorField v (fun x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ) =
      fun x ↦ ∫ y, L (a y) (frameDerivWord I mulInvariantVectorField v b (y⁻¹ * x)) ∂μ :=
  frameDerivWord_integral_inv_mul L ha hb hB
    (L.contMDiff_integral_inv_mul_of_integrable ha hb hB) v

end TauCeti
