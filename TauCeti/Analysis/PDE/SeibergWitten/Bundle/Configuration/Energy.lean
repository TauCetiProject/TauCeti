/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.TwoVector
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Energy

/-!
# The energy bound for Seiberg–Witten configurations

Let `s` be a `Spinᶜ` structure of rank four over a closed connected oriented Riemannian
four-manifold `B`. The solutions `(A, ψ)` of the Seiberg–Witten equations with perturbation `η` have
curvature bounded in `L²` by a constant that depends only on a bound for `|η⁺|`, and not on the
solution. This is the bound of
`TauCeti.SpinCStructure.integral_inner_circleCurvature_self_le_of_halfSpinorDiracOperator_eq_zero`,
read for configurations and in the Hilbert space of `L²` forms. It involves no choice of gauge.

## Main results

* `TauCeti.SpinCStructure.MonopoleConfiguration.`
  `exists_forall_isSolution_norm_toL2Form_circleCurvature_le`:
  the uniform `L²` bound for the curvature of solutions.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.3.
-/

public section

noncomputable section

open Bundle Manifold Module Set CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open TauCeti.compactlySupportedForms (toL2Form ofCompactSpace)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold InnerProductSpace Real

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

namespace MonopoleConfiguration

variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [CompactSpace B] [ConnectedSpace B] [ChartedSpace EB B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

/-- The Riemannian volume, the `L²` metric and the Levi-Civita connection need only a continuous
metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceMonopoleEnergy :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- The Levi-Civita connection is compatible with a metric of class `C¹`. -/
local instance instIsContMDiffRiemannianBundleOneTangentSpaceMonopoleEnergy :
    IsContMDiffRiemannianBundle IB 1 EB (fun x : B ↦ TangentSpace IB x) :=
  .of_le (n := ∞) (by norm_num)

/-- The tangent spaces have the dimension of the model space. -/
local instance fact_finrank_tangentSpace_monopoleEnergy (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- The `L²` class of a smooth form on the compact manifold `B`. -/
local notation "⟦" α "⟧₂" => toL2Form IB B _ (ofCompactSpace IB B _ α)

include hs in
/-- **The curvature of solutions is bounded in `L²`**, uniformly over all solutions and over all
perturbations `η` with `|η⁺| ≤ N`. By `TauCeti.SpinCStructure.norm_selfDualPartForm_le` it suffices
that `|η| ≤ N`. -/
theorem exists_forall_isSolution_norm_toL2Form_circleCurvature_le
    (om : Manifold.Orientation IB B (Fin (2 + 2)))
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (N : ℝ) :
    ∃ R, ∀ η : SmoothForm IB B ℝ 2,
      (∀ x, ‖s.selfDualPartForm o hQ b x (η.val x)‖ ≤ N) →
      ∀ c : s.MonopoleConfiguration o hQ b ρ hρ IB,
        c.IsSolution hs (isMetricCompatible_leviCivitaConnection IB) η →
          ‖⟦c.connection.isConnectionForm.circleCurvature⟧₂‖ ≤ R := by
  obtain ⟨K, -, hK⟩ := (leviCivitaConnection IB B).exists_nonneg_forall_neg_le_scalarCurvature
  -- The energy bound; its right side does not involve the solution or the perturbation.
  have key (η : SmoothForm IB B ℝ 2)
      (hη : ∀ x, ‖s.selfDualPartForm o hQ b x (η.val x)‖ ≤ N)
      (c : s.MonopoleConfiguration o hQ b ρ hρ IB)
      (hc : c.IsSolution hs (isMetricCompatible_leviCivitaConnection IB) η) :=
    s.integral_inner_circleCurvature_self_le_of_halfSpinorDiracOperator_eq_zero hs om hom h₂
      c.connection.isConnectionForm c.spinor.contMDiff
      (η := fun x ↦ s.selfDualTwoVector o hQ b x (s.selfDualPartForm o hQ b x (η.val x)))
      (isSolution_iff.1 hc).2 (fun x ↦ by
        have h := congrArg (s.selfDualTwoVector o hQ b x) (sub_eq_iff_eq_add.1
          ((map_sub (s.selfDualPartForm o hQ b x) _ _).symm.trans ((isSolution_iff.1 hc).1 x)))
        rwa [map_add, selfDualTwoVector_selfDualPartForm, selfDualTwoVector_apply s
          (s.quadraticTwoFormSelfDual o hQ b ρ hρ (c.spinor x)),
          selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDual,
          LinearEquiv.symm_apply_apply] at h)
      (C := 2 * √2 * N + K) (N := N) (fun x ↦ by
        rw [LinearIsometry.norm_map]
        have h := mul_le_mul_of_nonneg_left (hη x) (show 0 ≤ 2 * √2 by positivity)
        linarith [hK x])
      fun x ↦ (LinearIsometry.norm_map _ _).trans_le (hη x)
  have hnorm (α : SmoothForm IB B ℝ 2) :=
    (real_inner_self_eq_norm_sq ⟦α⟧₂).symm.trans
      (compactlySupportedForms.inner_toL2Form_ofCompactSpace α α)
  exact ⟨√_, fun η hη c hc ↦ Real.le_sqrt_of_sq_le ((hnorm _).trans_le (key η hη c hc))⟩

end MonopoleConfiguration

end TauCeti.SpinCStructure
