/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Form
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.HalfSpinor
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth

/-!
# The `Spinᶜ` connection on a half-spinor bundle is smooth

Let `s` be a smooth `Spinᶜ` structure of rank four on a Riemannian vector bundle `E → B`, with
half-spinor bundles `W^ε` (`TauCeti.SpinCStructure.halfSpinorBundle`). A metric connection `∇` on
`E`, such as the Levi-Civita connection of a Riemannian four-manifold with `E = TB`, and a
connection form `A'` on the determinant circle bundle give the `Spinᶜ` connection form on the
principal bundle of `s` (`TauCeti.SpinCStructure.connectionForm`), which induces a covariant
derivative on `W^ε` (`TauCeti.AssociatedBundle.covariantDerivative`). This file records that this
covariant derivative is smooth when `∇` is.

## Main results

* `TauCeti.SpinCStructure.contMDiffCovariantDerivative_connectionForm`: the `Spinᶜ` connection on
  `W^ε` is smooth.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ F)]
  (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
  (cov : CovariantDerivative IB F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

variable (o hQ b ρ hρ ε) in
/-- **The `Spinᶜ` connection on a half-spinor bundle is smooth**: the covariant derivative that the
`Spinᶜ` connection form of a smooth metric connection `∇` on `E` and a connection form `A'` on the
determinant circle bundle induces on `W^ε`. -/
theorem contMDiffCovariantDerivative_connectionForm
    (hcov : cov.IsMetricCompatible) (hA' : IsConnectionForm A') :
    (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε)
      (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
        A')).ContMDiffCovariantDerivative ∞ :=
  AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ ε) (s.isConnectionForm_connectionForm hs _ A'
      (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA') ⊤

end TauCeti.SpinCStructure
