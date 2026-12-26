/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.QuadraticTwoForm
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Contraction.Volume
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Orientation
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Energy.Prod
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Curvature.Determinant

/-!
# Unperturbed Seiberg–Witten solutions along a parallel unit vector field

Let `X` be an oriented Riemannian four-manifold with a parallel unit vector field `T`, `s` a smooth
`Spinᶜ` structure on `TX` with half-spinor bundles `W⁺` and `W⁻`, and `A` a connection form on the
determinant circle bundle of `s`, with curvature `F_A = i F`. The Levi-Civita connection and `A`
give the `Spinᶜ` connection `∇_A` on `W⁺` and the Dirac operator `D_A⁺ : Γ(W⁺) → Γ(W⁻)`. This file
proves that a compactly supported smooth solution `(A, ψ)` of the unperturbed Seiberg–Witten
equations

`D_A⁺ ψ = 0`, `F⁺ = q(ψ)`

satisfies

`2 ∫ ‖∇_{A, T} ψ‖² dV + ∫ |ι_T F|² dV + (1 / 2) ∫_X F ∧ F = 0`

(`TauCeti.SpinCStructure.two_mul_integral_norm_covariantDerivative_sq_add_eq_zero`). So if
`∫_X F ∧ F ≥ 0`, then `ι_T F = 0` and `∫_X F ∧ F = 0`
(`TauCeti.SpinCStructure.interior_circleCurvature_eq_zero_of_halfSpinorDiracOperator_eq_zero`).

**The proof.** On the spinor bundle of a `Spinᶜ` structure a parallel field has
`R(T, v) ψ = (F(T, v) / 2) i ψ`, since the Riemannian part of the curvature vanishes along `T`
(`TauCeti.SpinCStructure.curvatureTensor_halfSpinorBundle_eq_circleCurvature_smul_of_cov_eq_zero`).
One integration by parts for the chiral Dirac operators turns `D_A⁺ ψ = 0` into

`2 ∫ ‖∇_{A, T} ψ‖² dV = -∫ Re⟪ψ, c(T) ∑ᵢ c(eᵢ) R(T, eᵢ) ψ⟫ dV`,

and the curvature equation turns the right side into `-2 ∫ ∑ᵢ F(T, eᵢ) ⟨T♭ ∧ eᵢ♭, F⁺⟩ dV`, which is
`-∫ |ι_T F|² dV - (1 / 2) ∫_X F ∧ F`.

The self-dual part `F⁺` is taken for any orientation `oX` of `X`. The Seiberg–Witten equations of
`s` are the case in which `oX` is the orientation of `X` induced by `s`
(`TauCeti.SpinCStructure.selfDualPart_eq_alternatingFormEquiv_iff`).

## Main results

* `TauCeti.SpinCStructure.two_mul_integral_norm_covariantDerivative_sq_add_eq_zero`: the integral
  identity of a solution.
* `TauCeti.SpinCStructure.interior_circleCurvature_eq_zero_of_halfSpinorDiracOperator_eq_zero`: if
  `∫_X F ∧ F ≥ 0`, the curvature of a solution has no component along `T`, and `∫_X F ∧ F = 0`.

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem A.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §5.2.
-/

public section

noncomputable section

open Bundle Manifold Module MeasureTheory CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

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

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The `Spinᶜ` connection `∇_A` on `W⁺`, over the Levi-Civita connection. -/
local notation "∇⁺" => AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
  (SpinCStructure.connectionForm s hs (CovariantDerivative.orthonormalFrameConnectionForm
    (EuclideanSpace ℝ (Fin 4)) (leviCivitaConnection IB B)
      (isMetricCompatible_leviCivitaConnection IB)) A')

/-- The integral identity of `D_A⁺ ψ = 0` along a parallel field, with the curvature of `W⁺` along
the field expressed by that of the determinant connection:
`2 ∫ ‖∇_{A, T} ψ‖² dV = -∫ ∑ᵢ (F(T, eᵢ) / 2) Re⟪ψ, c(T) c(eᵢ) (i ψ)⟫ dV`. -/
private theorem two_mul_integral_norm_covariantDerivative_sq_eq (hA' : IsConnectionForm A')
    {T : Π x : B, TangentSpace IB x} (hT : CMDiff ∞ (T% T))
    (hTpar : ∀ x, leviCivitaConnection IB B T x = 0)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)))
    (hψc : IsCompact (closure {x | ψ x ≠ 0}))
    (hD : ∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
      (isMetricCompatible_leviCivitaConnection IB) ψ x = 0)
    {κ : Type*} [Fintype κ] (e : ∀ x, OrthonormalBasis κ ℝ (TangentSpace IB x)) :
    2 * ∫ x, ‖(∇⁺) ψ x (T x)‖ ^ 2 ∂riemannianVolume IB B =
      -∫ x, ∑ i, hA'.circleCurvature.val x ![T x, e x i] / 2 *
        (⟪ψ x, s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x (T x)
          (s.cliffordMul o hQ b ρ hρ rfl x (e x i) (Complex.I • ψ x))⟫_ℂ).re
        ∂riemannianVolume IB B := by
  have hLC := isMetricCompatible_leviCivitaConnection IB (M := B)
  -- The real inner products of the half-spinors are the real parts of their Hermitian ones.
  let (δ : ℂ) : InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ δ) :=
    InnerProductSpace.complexToReal
  have hre {δ : ℂ} {x : B} (u v : s.halfSpinorBundle o hQ b ρ hρ δ x) :
      ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := inner_real_eq_re_inner ℂ u v
  have hω := s.isConnectionForm_connectionForm hs _ A'
    ((leviCivitaConnection IB B).isConnectionForm_orthonormalFrameConnectionForm hLC) hA'
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) hω ⊤
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ))) hω ⊤
  have hcomp := s.isCliffordCompatible_spinorCovariantDerivative (o := o) (hQ := hQ) (b := b)
    (ρ := ρ) (hρ := hρ) hs A' (leviCivitaConnection IB B) hLC hA'
  rw [spinorCovariantDerivative_def] at hcomp
  rw [hcomp.two_mul_integral_norm_sq_eq_neg_integral_curvatureTensor_of_prod
    (c₁ := s.cliffordMulL o hQ b ρ hρ (neg_neg (1 : ℂ)).symm) (c₂ := s.cliffordMulL o hQ b ρ hρ rfl)
    (fun y w φ ↦ by simp only [spinorCliffordMul_apply, cliffordMulL_apply_apply])
    (s.contMDiff_cliffordMulL hs _) (s.contMDiff_cliffordMulL hs _)
    (fun _ v φ ↦ s.spinorCliffordMul_spinorCliffordMul v φ)
    (fun x v φ χ ↦ by
      rw [hre, hre, cliffordMulL_apply_apply, cliffordMulL_apply_apply, inner_cliffordMul_left,
        Complex.neg_re])
    (AssociatedBundle.isMetricCompatible_covariantDerivative hω) hT hTpar hψ hψc
      (fun x ↦ (halfSpinorDiracOperator_def s hs A' _ rfl hLC ψ x).symm.trans (hD x)) e]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [s.curvatureTensor_halfSpinorBundle_eq_circleCurvature_smul_of_cov_eq_zero hs hA' isOpen_univ
      (Set.mem_univ x) hT.contMDiffOn (fun y _ ↦ hTpar y), _root_.map_smul, _root_.map_smul,
    real_inner_smul_right, hre, cliffordMulL_apply_apply, cliffordMulL_apply_apply]

/-- **The integral identity of an unperturbed Seiberg–Witten solution along a parallel unit
field.** Let `X` be an oriented Riemannian four-manifold without boundary, `T` a parallel unit
vector field, `s` a smooth `Spinᶜ` structure on `TX` and `A'` a connection form on its determinant
circle bundle with compactly supported curvature `F_{A'} = i F`. If a compactly supported smooth
positive half-spinor `ψ` satisfies `D_A⁺ ψ = 0` and `F⁺ = q(ψ)`, then

`2 ∫ ‖∇_{A, T} ψ‖² dV + (∫ |ι_T F|² dV + (∫_X F ∧ F) / 2) = 0`. -/
theorem two_mul_integral_norm_covariantDerivative_sq_add_eq_zero (hA' : IsConnectionForm A')
    {T : Π x : B, TangentSpace IB x} (hT : CMDiff ∞ (T% T))
    (hTpar : ∀ x, leviCivitaConnection IB B T x = 0) (hT1 : ∀ x, ‖T x‖ = 1)
    (oX : Manifold.Orientation IB B (Fin (2 + 2)))
    (hFc : hA'.circleCurvature ∈ compactlySupportedForms IB B 2)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)))
    (hψc : IsCompact (closure {x | ψ x ≠ 0}))
    (hD : ∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
      (isMetricCompatible_leviCivitaConnection IB) ψ x = 0)
    (hF : ∀ x, (SmoothForm.selfDualPart oX hA'.circleCurvature).val x =
      alternatingFormEquiv (TangentSpace IB x) 2 (s.quadraticTwoForm o hQ b ρ hρ x (ψ x))) :
    2 * ∫ x, ‖(∇⁺) ψ x (T x)‖ ^ 2 ∂riemannianVolume IB B +
      (∫ x, alternatingFormInner (TangentSpace IB x) 1
          (RoughForm.interior T hA'.circleCurvature.val x)
          (RoughForm.interior T hA'.circleCurvature.val x) ∂riemannianVolume IB B +
        integralTopForm oX (RoughForm.wedge hA'.circleCurvature.val hA'.circleCurvature.val) / 2) =
      0 := by
  let e (x : B) : OrthonormalBasis (Fin (finrank ℝ EB)) ℝ (TangentSpace IB x) :=
    stdOrthonormalBasis ℝ (TangentSpace IB x)
  -- `ℓ(v) = ⟨T♭ ∧ v♭, q(ψ)⟩ = Re⟪ψ, c(T) c(v) (i ψ)⟫ / 4`.
  let ℓ (x : B) : TangentSpace IB x →ₗ[ℝ] ℝ := (4 : ℝ)⁻¹ • (Complex.reLm ∘ₗ
    ((innerSL ℂ (ψ x)).restrictScalars ℝ).toLinearMap ∘ₗ
      (s.cliffordMulL o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x (T x)).toLinearMap ∘ₗ
        ((s.cliffordMulL o hQ b ρ hρ rfl x).flip (Complex.I • ψ x)).toLinearMap)
  have hℓ (x : B) (v : TangentSpace IB x) : ℓ x v =
      (⟪ψ x, s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x (T x)
        (s.cliffordMul o hQ b ρ hρ rfl x v (Complex.I • ψ x))⟫_ℂ).re / 4 := by
    simp [ℓ, div_eq_inv_mul]
  rw [← SmoothForm.two_mul_integral_sum_apply_mul_eq oX hT1 hT hFc (ℓ := ℓ) (fun x v _ ↦ by
      rw [hℓ, s.re_inner_cliffordMul_cliffordMul_I_smul, hF]
      ring) e,
    s.two_mul_integral_norm_covariantDerivative_sq_eq hs hA' hT hTpar hψ hψc hD e,
    ← integral_const_mul, neg_add_eq_zero]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [hℓ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The curvature of an unperturbed Seiberg–Witten solution has no component along a parallel unit
field.** Let `(A', ψ)` be a solution as in
`TauCeti.SpinCStructure.two_mul_integral_norm_covariantDerivative_sq_add_eq_zero`, with
`F_{A'} = i F`. If `∫_X F ∧ F ≥ 0`, then `ι_T F = 0` and `∫_X F ∧ F = 0`. Reducible solutions, with
`ψ = 0`, are included. -/
theorem interior_circleCurvature_eq_zero_of_halfSpinorDiracOperator_eq_zero
    (hA' : IsConnectionForm A')
    {T : Π x : B, TangentSpace IB x} (hT : CMDiff ∞ (T% T))
    (hTpar : ∀ x, leviCivitaConnection IB B T x = 0) (hT1 : ∀ x, ‖T x‖ = 1)
    (oX : Manifold.Orientation IB B (Fin (2 + 2)))
    (hFc : hA'.circleCurvature ∈ compactlySupportedForms IB B 2)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)))
    (hψc : IsCompact (closure {x | ψ x ≠ 0}))
    (hD : ∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
      (isMetricCompatible_leviCivitaConnection IB) ψ x = 0)
    (hF : ∀ x, (SmoothForm.selfDualPart oX hA'.circleCurvature).val x =
      alternatingFormEquiv (TangentSpace IB x) 2 (s.quadraticTwoForm o hQ b ρ hρ x (ψ x)))
    (hnonneg : 0 ≤ integralTopForm oX
      (RoughForm.wedge hA'.circleCurvature.val hA'.circleCurvature.val)) :
    RoughForm.interior T hA'.circleCurvature.val = 0 ∧
      integralTopForm oX (RoughForm.wedge hA'.circleCurvature.val hA'.circleCurvature.val) = 0 := by
  have h := s.two_mul_integral_norm_covariantDerivative_sq_add_eq_zero hs hA' hT hTpar hT1 oX hFc
    hψ hψc hD hF
  refine SmoothForm.interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integral_add_nonpos oX
    hT1 hT hFc ?_ hnonneg
  have hn : 0 ≤ ∫ x, ‖(∇⁺) ψ x (T x)‖ ^ 2 ∂riemannianVolume IB B :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

omit [IB.Boundaryless] [T2Space B] [SigmaCompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- **The curvature equation for the orientation of a `Spinᶜ` structure.** Let `oX` be the
orientation of `X` which `s` induces at `x` from an orientation `o'` of the model `ℝ⁴`. For a
two-form `η` and a two-vector `α` at `x`, the equation `η⁺ = α` for the self-dual part of `oX` is
the equation `(η♯ + ⋆η♯) / 2 = α` for the Hodge star of the orientation induced by `s`. With
`α = q(ψ)` this is the Seiberg–Witten curvature equation of `s`. -/
theorem selfDualPart_eq_alternatingFormEquiv_iff (oX : Manifold.Orientation IB B (Fin (2 + 2)))
    {x : B} [Fact (finrank ℝ (TangentSpace IB x) = 4)]
    {o' : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4)}
    (ho : oX.orientationAt x = s.fiberOrientation o' x)
    (η : SmoothForm IB B ℝ 2) (α : ⋀[ℝ]^2 (TangentSpace IB x)) :
    (SmoothForm.selfDualPart oX η).val x = alternatingFormEquiv (TangentSpace IB x) 2 α ↔
      (2 : ℝ)⁻¹ • ((alternatingFormEquiv (TangentSpace IB x) 2).symm (η.val x) +
        (s.fiberOrientation o' x).hodgeStar
          (Eq.symm (Fact.out : finrank ℝ (TangentSpace IB x) = 4) :
            2 + 2 = finrank ℝ (TangentSpace IB x))
          ((alternatingFormEquiv (TangentSpace IB x) 2).symm (η.val x))) = α := by
  rw [← LinearEquiv.symm_apply_eq, SmoothForm.alternatingFormEquiv_symm_selfDualPart, ho]

end TauCeti.SpinCStructure
