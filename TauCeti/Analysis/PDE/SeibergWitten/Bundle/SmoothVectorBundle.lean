/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.HodgeStar
public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.HalfSpin
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor
import TauCeti.Geometry.Lie.Representation
import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic

/-!
# The bundles of a smooth `Spinᶜ` structure are smooth vector bundles

Let `s` be a `Spinᶜ` structure of rank four whose principal `Spinᶜ(4)`-bundle is smooth. Its
half-spinor bundles `W^ε` and its self-dual two-form bundle `Λ⁺_s` are associated to linear
actions of the Lie group `Spinᶜ(4)` on finite-dimensional vector spaces. A continuous such action
is smooth (`ContinuousSMul.contMDiffSMul`), and so the associated bundles are smooth real vector
bundles (`TauCeti.AssociatedBundle.contMDiffVectorBundle`).

The two results are theorems rather than instances, and can be made local instances where the
spaces of sections of these bundles are used, such as their Sobolev spaces.

## Main results

* `TauCeti.SpinCStructure.contMDiffVectorBundle_halfSpinorBundle`: `W^ε` is a smooth vector bundle.
* `TauCeti.SpinCStructure.contMDiffVectorBundle_selfDualTwoFormBundle`: `Λ⁺_s` is a smooth vector
  bundle.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §§3.1, 4.1.
-/

public section

open Bundle Module CliffordAlgebra TauCeti.CliffordAlgebra
open scoped Manifold ContDiff

universe w

namespace TauCeti.SpinCStructure

open TwoFormModel

local notation "SpinC" => spinCGroup (realCliffordForm 4 0)
  (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P IX IC]

/-- The half-spinor bundle `W^ε` of a smooth `Spinᶜ` structure is a smooth real vector bundle. -/
theorem contMDiffVectorBundle_halfSpinorBundle
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ} :
    ContMDiffVectorBundle ∞ (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε) IX :=
  AssociatedBundle.contMDiffVectorBundle IC

/-- The self-dual two-form bundle `Λ⁺_s` of a smooth `Spinᶜ` structure is a smooth real vector
bundle. -/
theorem contMDiffVectorBundle_selfDualTwoFormBundle :
    ContMDiffVectorBundle ∞ (selfDual o hQ b) (s.selfDualTwoFormBundle o hQ b) IX :=
  have : ContMDiffSMul IC 𝓘(ℝ, selfDual o hQ b) ∞ SpinC (selfDual o hQ b) :=
    ContinuousSMul.contMDiffSMul IC
  AssociatedBundle.contMDiffVectorBundle IC

end TauCeti.SpinCStructure
