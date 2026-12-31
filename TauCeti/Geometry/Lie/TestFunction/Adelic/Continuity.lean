/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Adelic.Convolution
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Involution
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Topology
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.Geometry.Lie.TestFunction.Convolution.Continuity
import TauCeti.Geometry.Lie.TestFunction.RightDeriv.Continuity

/-!
# Continuity of the operations on adelic test functions

Let `G` be a real Lie group and `Gf` a Hausdorff topological group. The operations of the algebra
`C_c^∞(G) ⊗ C_c^∞(Gf)` are continuous for the topology of
`TauCeti.Geometry.Lie.TestFunction.Adelic.Topology`. A linear map out of the tensor product is
continuous as soon as its restrictions to the subspaces `C_c^∞(G) ⊗ f` are, so each statement
reduces to the corresponding one for the LF topology on `C_c^∞(G)`. As for `C_c^∞(G)` itself,
convolution is shown to be continuous in each variable separately.

## Main results

* `TauCeti.AdelicTestFunction.continuous_finiteConvolutionLeft`,
  `TauCeti.AdelicTestFunction.continuous_finiteConvolutionRight`: convolution with a fixed test
  function on `Gf` in the finite variable is continuous.
* `TauCeti.AdelicTestFunction.continuous_convolution_left`,
  `TauCeti.AdelicTestFunction.continuous_convolution_right`: convolution is separately continuous
  if the measure on `G` is left invariant.
* `TauCeti.AdelicTestFunction.continuous_involution`: the involution `F^* p = conj (F p⁻¹)` is
  continuous.

## References

* J. Getz, *An introduction to automorphic representations* (course notes), §§3.1–3.4.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §§2.3–2.5.
-/

public section

open LocallyConstant MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.AdelicTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Gf : Type*} [TopologicalSpace Gf] [Group Gf]

section Convolution

variable [IsTopologicalGroup Gf] [T2Space Gf] (ν : HaarMeasureWithValues ℂ Gf)

/-- Left convolution `F ↦ k * F` by a test function `k` on `Gf` is continuous. -/
@[fun_prop]
theorem continuous_finiteConvolutionLeft (k : compactlySupported ℂ Gf ℂ) :
    Continuous (finiteConvolutionLeft (I := I) (G := G) ν k) := by
  have h : finiteConvolutionLeft (I := I) (G := G) ν k = TensorProduct.map .id (ν.convolution k) :=
    TensorProduct.ext' fun a f ↦ by simp
  rw [h]
  exact continuous_map (by simpa using continuous_id) _

/-- Right convolution `F ↦ F * k` by a test function `k` on `Gf` is continuous. -/
@[fun_prop]
theorem continuous_finiteConvolutionRight (k : compactlySupported ℂ Gf ℂ) :
    Continuous (finiteConvolutionRight (I := I) (G := G) ν k) := by
  have h : finiteConvolutionRight (I := I) (G := G) ν k =
      TensorProduct.map .id (ν.convolution.flip k) := TensorProduct.ext' fun a f ↦ by simp
  rw [h]
  exact continuous_map (by simpa using continuous_id) _

variable [I.Boundaryless] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- With the second factor fixed, convolution of adelic test functions is continuous. -/
theorem continuous_convolution_left (F' : AdelicTestFunction I G Gf) :
    Continuous fun F ↦ convolution μ ν F F' := by
  obtain _ | _ := LieTestFunction.subsingleton_or_finiteDimensional I G
  · exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  induction F' using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simpa only [map_add, LinearMap.add_apply] using h₁.fun_add h₂
  | tmul b k =>
    refine (continuous_iff_continuous_tmul ((convolution μ ν).flip (b ⊗ₜ k))).2 fun f ↦ ?_
    simpa [Function.comp_def] using (continuous_tmul_const (ν.convolution f k)).comp
      (LieTestFunction.continuous_convolution_left μ b)

/-- With the first factor fixed, convolution of adelic test functions is continuous. -/
theorem continuous_convolution_right (F : AdelicTestFunction I G Gf) :
    Continuous (convolution μ ν F) := by
  obtain _ | _ := LieTestFunction.subsingleton_or_finiteDimensional I G
  · exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  refine (continuous_iff_continuous_tmul _).2 fun k ↦ ?_
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simpa only [map_add, LinearMap.add_apply] using h₁.fun_add h₂
  | tmul a f =>
    simpa [Function.comp_def] using (continuous_tmul_const (ν.convolution f k)).comp
      (LieTestFunction.continuous_convolution_right μ a)

end Convolution

/-- **The involution of adelic test functions is continuous.** -/
@[fun_prop]
theorem continuous_involution [ContinuousInv Gf] : Continuous (involution I G Gf) := by
  -- The involution is only real linear, so it is viewed as a real linear map.
  let T : AdelicTestFunction I G Gf →ₗ[ℝ] AdelicTestFunction I G Gf :=
    (involution I G Gf).restrictScalarsₛₗ Complex.conj_ofReal
  have hT : ⇑T = involution I G Gf := LinearMap.coe_restrictScalarsₛₗ _ _
  rw [← hT]
  refine (continuous_iff_continuous_tmul T).2 fun f ↦ ?_
  simpa [T, Function.comp_def] using
    (continuous_tmul_const (compactlySupported.involution ℂ Gf f)).comp
      LieTestFunction.continuous_involution

end TauCeti.AdelicTestFunction
