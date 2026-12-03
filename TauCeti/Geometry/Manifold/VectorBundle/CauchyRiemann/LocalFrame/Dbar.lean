/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import Mathlib.Geometry.Manifold.Notation

/-!
# The frame operator of a complex bundle as a chart Cauchy–Riemann derivative

For a complex vector bundle over a real manifold with an almost complex structure `j`, the flat
frame Cauchy–Riemann operator of a trivialization `e` is the Cauchy–Riemann derivative
`SmoothAlmostComplexStructure.dbarFunction` of the section's coefficient function in `e`,
returned to the fibre by `e.symmL`
(`TauCeti.Manifold.frameCauchyRiemannOperator_eq_symmL_comp_dbarFunction`). Nothing holomorphic
is assumed.
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### The frame operator of a complex bundle in a trivialization -/

section FrameDbar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {j : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℂ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]

local instance instVectorBundleRealFrameDbar : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle 1 F V I] {ι : Type*} [Fintype ι]
  {e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)} [MemTrivializationAtlas e]
  {x : M} {σ : Π x : M, V x}

/-- At a point of the base set where the section is differentiable, the flat frame operator of a
complex bundle is the Cauchy–Riemann derivative of the section's coefficient function in the
trivialization, returned to the fibre. -/
theorem Manifold.frameCauchyRiemannOperator_eq_symmL_comp_dbarFunction (b : Module.Basis ι ℝ F)
    (hx : x ∈ e.baseSet) (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) x) :
    Manifold.frameCauchyRiemannOperator j b e σ x =
      (e.symmL ℝ x).comp (j.dbarFunction (fun y ↦ (e ⟨y, σ y⟩).2) x) := by
  let f : M → F := fun y ↦ (e ⟨y, σ y⟩).2
  have hf : MDifferentiableAt I 𝓘(ℝ, F) f x := (e.mdifferentiableAt_section_iff I σ hx).1 hσ
  have hcoeff (i : ι) : (fun y ↦ e.localFrameCoeff I b i y (σ y)) =ᶠ[𝓝 x]
      fun y ↦ b.coord i (f y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [e.localFrameCoeff_eq_coeff hy, Module.Basis.coord_apply]
  rw [Manifold.frameCauchyRiemannOperator_apply,
    Manifold.frameCovariantDerivative_eq_symmL_comp b hf.hasMFDerivAt hcoeff hx]
  ext v
  let d : TangentSpace I x →L[ℝ] F := mfderiv I 𝓘(ℝ, F) f x
  have hd (w : TangentSpace I x) : mvfderiv I f x w = d w :=
    mvfderiv_apply_eq_mfderiv_apply f x w
  calc
    _ = (2⁻¹ : ℝ) • (e.symmL ℝ x (d v) + Complex.I • e.symmL ℝ x (d (j x v))) :=
      j.zeroOnePart_apply ((e.symmL ℝ x).comp d) v
    _ = e.symmL ℝ x (j.dbarFunction f x v) := by
      rw [j.dbarFunction_apply f x v, hd, hd, map_smul, map_add,
        e.symmL_smul_of_tower ℝ ℂ]
    _ = _ := ContinuousLinearMap.comp_apply _ _ _ |>.symm

end FrameDbar

end TauCeti
