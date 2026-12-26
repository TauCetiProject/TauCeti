/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor

/-!
# The half-spinor bundles and the determinant line of a smooth `Spinᶜ` structure are smooth

Let `s` be a `Spinᶜ` structure of rank four whose principal `Spinᶜ(4)`-bundle is of class `C^k`,
for `k ≤ ∞`. Its half-spinor bundles `W^ε` (`TauCeti.SpinCStructure.halfSpinorBundle`) are
associated to the half-spin representations, which are smooth
(`Orientation.HalfSpinModel.instContMDiffSMul`), and so they are `C^k` real vector bundles
(`TauCeti.AssociatedBundle.contMDiffVectorBundle`).

In the same way, for a `Spinᶜ` structure of any rank `n ≥ 1` whose principal `Spinᶜ(n)`-bundle is
of class `C^k`, the determinant line `L = P ×_det ℂ` (`TauCeti.SpinCStructure.determinantLine`) is
associated to the determinant model, on which `Spinᶜ(n)` acts smoothly
(`TauCeti.SpinCStructure.DeterminantModel.instContMDiffSMul`), so it is a `C^k` real vector bundle.

## Main results

* `TauCeti.SpinCStructure.contMDiffVectorBundle_halfSpinorBundle`: `W^ε` is a `C^k` vector bundle.
* `TauCeti.SpinCStructure.contMDiffVectorBundle_determinantLine`: the determinant line is a `C^k`
  vector bundle.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

open Bundle Module CliffordAlgebra TauCeti.CliffordAlgebra
open scoped Manifold ContDiff

universe w

namespace TauCeti.SpinCStructure

local notation "SpinC" => spinCGroup (realCliffordForm 4 0)
  (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-- The half-spinor bundle `W^ε` of a `C^k` `Spinᶜ` structure is a `C^k` real vector bundle. -/
instance contMDiffVectorBundle_halfSpinorBundle
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
    {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
    {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] {F : Type*} {E : X → Type w}
    [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    (s : SpinCStructure F E 4) {k : ℕ∞ω} [ENat.LEInfty k] [ContMDiffFiberBundle k SpinC s.P IX IC] :
    ContMDiffVectorBundle k (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε) IX :=
  AssociatedBundle.contMDiffVectorBundle IC

/-- **The determinant line of a `C^k` `Spinᶜ` structure is a `C^k` real vector bundle**, since
`Spinᶜ(n)` acts smoothly on its model fibre. -/
instance contMDiffVectorBundle_determinantLine
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] {F : Type*} {E : X → Type w}
    [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ} [NeZero n]
    (s : SpinCStructure F E n) {k : ℕ∞ω} [ENat.LEInfty k]
    [ContMDiffFiberBundle k (spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IX
      (ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1))] :
    ContMDiffVectorBundle k (DeterminantModel n) s.determinantLine IX :=
  AssociatedBundle.contMDiffVectorBundle (ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1))

end TauCeti.SpinCStructure
