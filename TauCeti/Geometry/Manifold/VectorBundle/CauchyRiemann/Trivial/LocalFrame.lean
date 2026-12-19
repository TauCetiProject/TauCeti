/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic

/-!
# The flat Cauchy–Riemann operator of a frame as `∂bar` on functions

Let `V` be a complex vector bundle over a manifold `M` with an almost complex structure `j`, and
let `e` be a trivialization of `V`. The flat real Cauchy–Riemann operator of the frame of `e`
(`TauCeti.Manifold.frameCauchyRiemannOperator`) is the operator `∂bar` on `F`-valued functions
applied to the coordinates `z ↦ (e ⟨z, σ z⟩).2` of a section `σ`, read back into the bundle:

`∂bar σ = e.symmL ∘ ∂bar (e σ)`.

In particular it does not depend on the real basis of the model fibre.

## Main results

* `TauCeti.Manifold.frameCauchyRiemannOperator_eq_symmL_comp_dbarFunction`: the flat real
  Cauchy–Riemann operator of the frame of a trivialization `e` is `e.symmL ∘ ∂bar (e σ)`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Appendix C.1.
-/

public section

open Bundle Filter Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

open SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {j : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle 1 F V I]
  {σ : Π x : M, V x} {x : M}

/-- On a complex vector bundle, the flat real Cauchy–Riemann operator of the frame of a
trivialization `e` is the operator `∂bar` on `F`-valued functions applied to the coordinates
`z ↦ (e ⟨z, σ z⟩).2` of the section, read back into the bundle by `e.symmL ℝ x`, at points of the
base set where the section is differentiable. In particular it does not depend on the real basis
of the model fibre. -/
theorem frameCauchyRiemannOperator_eq_symmL_comp_dbarFunction {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ F) (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (hx : x ∈ e.baseSet) (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) x) :
    frameCauchyRiemannOperator j b e σ x =
      (e.symmL ℝ x).comp (j.dbarFunction (fun z ↦ (e ⟨z, σ z⟩).2) x) := by
  have hg := (e.mdifferentiableAt_section_iff I σ hx).1 hσ
  have hcoeff (k : ι) : (fun z ↦ e.localFrameCoeff I b k z (σ z)) =ᶠ[𝓝 x]
      fun z ↦ b.coord k ((e ⟨z, σ z⟩).2) :=
    eventually_of_mem (e.open_baseSet.mem_nhds hx) fun z hz ↦ by
      simp only [e.localFrameCoeff_eq_coeff hz, Basis.coord_apply]
  rw [frameCauchyRiemannOperator_apply, frameCovariantDerivative_eq_symmL_comp b hg.hasMFDerivAt
    hcoeff, dbarFunction_eq_zeroOnePart]
  ext v
  simp only [zeroOnePart_apply, ContinuousLinearMap.comp_apply, map_add, e.symmL_apply_smul hx]
  -- `mvfderiv` of a map into `F` is its `mfderiv` read through `fromTangentSpace`, the identity.
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  -- The left side composes `e.symmL ℝ x` with `mfderiv` into `TangentSpace 𝓘(ℝ, F) _`, a type
  -- synonym of `F`, so `ContinuousLinearMap.comp_apply` does not match it syntactically.
  rfl

end TauCeti.Manifold
