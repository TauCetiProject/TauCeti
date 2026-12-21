/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Equivariant
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.ChargeConjugation

/-!
# Charge conjugation intertwines the `Spinᶜ` Dirac operators

Let `s` be a `Spinᶜ` structure on a Riemannian four-manifold `B`, with half-spinor bundles
`W^ε(s)`, and let `s' = s.chargeConj` be its charge conjugate. A conjugate-linear isometric
equivalence `j : W ≃ W'` of the model Hermitian Clifford modules commuting with Clifford
multiplication, such as the quaternionic structure of the spinors, gives charge conjugation of
spinors `Θ : W^ε(s) ≃ W'^ε'(s')`, `ψ ↦ j ψ`, with `ε' = conj ε`
(`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv`). In frames it is
`[p, ψ] ↦ [[p, 1], j ψ]`, the map of associated bundles of the canonical map
`ι_χ : p ↦ [p, 1]` (`TauCeti.SpinCStructure.chargeConjInl`) and the model map `j`, which is
equivariant along charge conjugation `χ` of `Spinᶜ(4)`.

Let `∇` be a metric connection on `TB`, `A'` a unitary connection on the determinant line of `s`,
and `A''` the conjugate connection on the determinant line of `s'`: its pullback along
`p ↦ [[p, 1], 1]` is minus the pullback of `A'` along `p ↦ [p, 1]`. The `Spinᶜ` connection form
of `s'` built from `∇` and `A''` is then related by `ι_χ` to the one of `s` built from `∇` and `A'`
(`TauCeti.SpinCStructure.mpullback_fiberwiseMap_chargeConjInl_connectionForm`), so the induced
covariant derivatives on the half-spinor bundles are intertwined by `Θ`
(`TauCeti.AssociatedBundle.covariantDerivative_comp_of_apply_mk_eq_mk`). Writing `∇^{A'}` and
`∇^{A''}` for the covariant derivatives of the `Spinᶜ` connections built from `∇` and `A'`, and from
`∇` and `A''`,

`∇^{A''}_v (Θ ψ) = Θ (∇^{A'}_v ψ)`

(`TauCeti.SpinCStructure.covariantDerivative_halfSpinorBundleChargeConjEquiv`). Since `Θ` also
commutes with Clifford multiplication
(`TauCeti.SpinCStructure.cliffordMul_halfSpinorBundleChargeConjEquiv`), it intertwines the chiral
Dirac operators, the Dirac intertwining law of charge conjugation `(A', ψ) ↦ (A'', j ψ)`:

`D_{A''} (Θ ψ) = Θ (D_{A'} ψ)`

(`TauCeti.SpinCStructure.halfSpinorDiracOperator_chargeConj_halfSpinorBundleChargeConjEquiv`).
With the pointwise identity `q(j ψ) = -q(ψ)`
(`TauCeti.SpinCStructure.quadraticTwoForm_halfSpinorBundleChargeConjEquiv`), this is what makes
`(A', ψ, η) ↦ (A'', j ψ, -η)` carry the Seiberg–Witten equations of `s` to those of `s'`.

## Main results

* `TauCeti.SpinCStructure.covariantDerivative_halfSpinorBundleChargeConjEquiv`:
  `∇^{A''}_v (Θ ψ) = Θ (∇^{A'}_v ψ)`.
* `TauCeti.SpinCStructure.halfSpinorDiracOperator_chargeConj_halfSpinorBundleChargeConjEquiv`:
  `D_{A''} (Θ ψ) = Θ (D_{A'} ψ)`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8 (charge
  conjugation `(A, ψ) ↦ (Ā, j ψ)` of Seiberg–Witten configurations).
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

/-- Charge conjugation of `Spinᶜ(4)` as a homomorphism. -/
local notation "χ" => MonoidHom.ofClass (spinCGroup.chargeConj (realCliffordForm 4 0) hpos)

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
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  {hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)}
  {j : W ≃ₗᵢ⋆[ℂ] W'} {hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)} {ε ε' : ℂ}

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] [ContMDiffFiberBundle ∞ SpinC s.chargeConj.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (hs' : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.chargeConj.frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
  (A'' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.chargeConj.P))
    (EuclideanSpace ℝ (Fin 1)) 1)
  (cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- **Charge conjugation intertwines the `Spinᶜ` connections.** Let `A''` be the connection on the
determinant line of the charge conjugate `s'` conjugate to the connection `A'` on that of `s`: its
pullback along `p ↦ [[p, 1], 1]` is minus the pullback of `A'` along `p ↦ [p, 1]`. Then charge
conjugation of spinors `Θ` carries the `Spinᶜ` connection of `A'` on `W^ε(s)` to that of `A''` on
`W'^ε'(s')`, for the same metric connection on `TB`: for a section `ψ` differentiable at `x`,

`∇^{A''}_v (Θ ψ) = Θ (∇^{A'}_v ψ)`. -/
theorem covariantDerivative_halfSpinorBundleChargeConjEquiv (hε : starRingEnd ℂ ε = ε')
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') (hA'' : IsConnectionForm A'')
    (hA'A'' : SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.chargeConj.P) 4 hpos).comp (s.contMDiff_fiberwiseMap_chargeConjInl)) A'' =
      -SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) 4 hpos)
        A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ' hρ' ε')
        (s.chargeConj.connectionForm hs'
          (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A'')
        (fun y ↦ s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε y (ψ y)) x v =
      s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε x
        (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε)
          (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
            A') ψ x v) := by
  -- `j`, as a real-linear map of the model half-spinors, is equivariant along `χ`.
  let L : o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] o.HalfSpinModel hQ b ρ' hρ' ε' :=
    LinearMap.toContinuousLinearMap ((Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε)
      |>.toLinearEquiv.restrictScalarsₛₗ ℝ).toLinearMap
  have hL : ∀ ψ, L ψ = Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε ψ := fun ψ ↦ by
    simp [L]
  refine AssociatedBundle.covariantDerivative_comp_of_apply_mk_eq_mk χ
    ((contMDiff_realChargeConj 4 hpos).mdifferentiableAt (by simp)) s.chargeConjInl
    s.contMDiff_fiberwiseMap_chargeConjInl L (fun g ψ ↦ ?_)
    (fun y ↦ s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε y) (fun _ p ψ ↦ ?_)
    (s.isConnectionForm_connectionForm hs _ A'
      (by apply CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm) hA')
    (s.chargeConj.isConnectionForm_connectionForm hs' _ A''
      (by apply CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm) hA'')
    (s.mpullback_fiberwiseMap_chargeConjInl_connectionForm hs _ A' hs' A'' hA'A'') hψ v
  · rw [hL, hL]
    exact Orientation.HalfSpinModel.conjEquiv_smul hρ hρ' j hj hε g ψ
  · rw [hL]
    exact s.halfSpinorBundleChargeConjEquiv_mk o hQ b hρ hρ' j hj hε p ψ

/-- **The Dirac intertwining law of charge conjugation.** Let `A''` be the connection on the
determinant line of the charge conjugate `s'` conjugate to the connection `A'` on that of `s`: its
pullback along `p ↦ [[p, 1], 1]` is minus the pullback of `A'` along `p ↦ [p, 1]`. Then charge
conjugation of spinors `Θ`, `ψ ↦ j ψ`, intertwines the chiral Dirac operator `D_{A'}` of `s` and
`A'` with the chiral Dirac operator `D_{A''}` of `s'` and `A''`, for the same metric connection on
`TB`:
for a section `ψ` of `W^ε(s)` differentiable at `x`,

`D_{A''} (Θ ψ) = Θ (D_{A'} ψ)`. -/
theorem halfSpinorDiracOperator_chargeConj_halfSpinorBundleChargeConjEquiv {δ δ' : ℂ}
    (hε : starRingEnd ℂ ε = ε') (hδ : δ = -ε) (hδ' : δ' = -ε')
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') (hA'' : IsConnectionForm A'')
    (hA'A'' : SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.chargeConj.P) 4 hpos).comp (s.contMDiff_fiberwiseMap_chargeConjInl)) A'' =
      -SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) 4 hpos)
        A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x) :
    s.chargeConj.halfSpinorDiracOperator o hQ b ρ' hρ' hs' A'' cov hδ' hcov
        (fun y ↦ s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj hε y (ψ y)) x =
      s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj
        (by rw [hδ, hδ', map_neg, hε]) x
        (s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hδ hcov ψ x) := by
  -- Read both operators in one orthonormal frame of `T_x B`.
  let e := stdOrthonormalBasis ℝ (TangentSpace IB x)
  rw [halfSpinorDiracOperator_eq_sum _ _ _ _ _ _ _ _ e,
    halfSpinorDiracOperator_eq_sum _ _ _ _ _ _ _ _ e, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [s.covariantDerivative_halfSpinorBundleChargeConjEquiv hs hs' A' A'' cov hε hcov hA' hA''
      hA'A'' hψ, cliffordMul_halfSpinorBundleChargeConjEquiv]

end TauCeti.SpinCStructure
