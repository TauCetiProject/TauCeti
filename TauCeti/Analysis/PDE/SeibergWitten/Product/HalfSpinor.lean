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
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Contraction.Bound
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Energy.Prod
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Curvature.Determinant

/-!
# Seiberg–Witten solutions along a parallel unit vector field

Let `X` be an oriented Riemannian four-manifold with a parallel unit vector field `T`, `s` a smooth
`Spinᶜ` structure on `TX` with half-spinor bundles `W⁺` and `W⁻`, and `A` a connection form on the
determinant circle bundle of `s`, with curvature `F_A = i F`. The Levi-Civita connection and `A`
give the `Spinᶜ` connection `∇_A` on `W⁺` and the Dirac operator `D_A⁺ : Γ(W⁺) → Γ(W⁻)`. This file
proves that a compactly supported smooth solution `(A, ψ)` of the Seiberg–Witten equations with
perturbation `η`,

`D_A⁺ ψ = 0`, `F⁺ = q(ψ) + η`,

satisfies

`2 ∫ ‖∇_{A, T} ψ‖² dV + ∫ |ι_T F|² dV + (1 / 2) ∫_X F ∧ F = 2 ∫_X ⟨T♭ ∧ ι_T F, η⟩ vol`

(`TauCeti.SpinCStructure.two_mul_integral_norm_covariantDerivative_sq_add_eq_two_mul`). Suppose that
`∫_X F ∧ F ≥ 0`.

* If `η = 0`, then `ι_T F = 0` and `∫_X F ∧ F = 0`.
* If `η` is compactly supported, then `∫ |ι_T F|² ≤ 4 ∫ |η|²`, so
  `(∫_X F ∧ α)² ≤ 16 ∫ |η|² * ∫ |α⁺|²` for every compactly supported two-form `α` with `ι_T α = 0`.
  When `∫_X F ∧ α` is a nonzero topological constant, this excludes solutions for small `η`.

**The proof.** On the spinor bundle of a `Spinᶜ` structure a parallel field has
`R(T, v) ψ = (F(T, v) / 2) i ψ`, since the Riemannian part of the curvature vanishes along `T`
(`TauCeti.SpinCStructure.curvatureTensor_halfSpinorBundle_eq_circleCurvature_smul_of_cov_eq_zero`).
One integration by parts for the chiral Dirac operators turns `D_A⁺ ψ = 0` into

`2 ∫ ‖∇_{A, T} ψ‖² dV = -∫ Re⟪ψ, c(T) ∑ᵢ c(eᵢ) R(T, eᵢ) ψ⟫ dV`,

and the curvature equation turns the right side into `-2 ∫ ∑ᵢ F(T, eᵢ) ⟨T♭ ∧ eᵢ♭, F⁺ - η⟩ dV`,
which is `-∫ |ι_T F|² dV - (1 / 2) ∫_X F ∧ F + 2 ∫_X ⟨T♭ ∧ ι_T F, η⟩ vol`. The estimates follow by
Cauchy–Schwarz.

The self-dual part `F⁺` is taken for any orientation `oX` of `X`. The bundle `W⁺` and the quadratic
form `q` depend on an orientation `o` of the four-dimensional model space `V` of the Clifford
module, which is read on `ℝ⁴` through the orthonormal basis `b` of `V`. The equations above are the
Seiberg–Witten equations of `s` when `oX` is the orientation which `s` induces on `X` from this
orientation of `ℝ⁴`: then the self-dual parts for the two orientations agree
(`TauCeti.SpinCStructure.selfDualProjCLM_twoFormBundleEquivAlternatingForm`). For the
opposite orientation `F⁺` is the anti-self-dual part for `s`. The results do not need the two
orientations to agree.

## Main results

* `TauCeti.SpinCStructure.two_mul_integral_norm_covariantDerivative_sq_add_eq_two_mul`: the integral
  identity of a solution, and
  `TauCeti.SpinCStructure.two_mul_integral_norm_covariantDerivative_sq_add_eq_zero`, the case
  `η = 0`.
* `TauCeti.SpinCStructure.`
  `interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_halfSpinorDiracOperator_eq_zero`: if
  `η = 0` and `∫_X F ∧ F ≥ 0`, the curvature of a solution has no component along `T`, and
  `∫_X F ∧ F = 0`.
* `TauCeti.SpinCStructure.integralTopForm_inner_interior_le_of_halfSpinorDiracOperator_eq_zero`: the
  bound for the component of the curvature along `T` by the perturbation.
* `TauCeti.SpinCStructure.sq_integralTopForm_wedge_le_of_halfSpinorDiracOperator_eq_zero`: the lower
  bound for the perturbation.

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
  rw [hcomp.two_mul_integral_norm_covariantDerivative_sq_eq_neg_integral_curvatureTensor_of_prod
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

/-- **The integral identity of a Seiberg–Witten solution along a parallel unit field.** Let `X`
be an oriented Riemannian four-manifold without boundary, `T` a parallel unit vector field, `s` a
smooth `Spinᶜ` structure on `TX` and `A'` a connection form on its determinant circle bundle with
compactly supported curvature `F_{A'} = i F`. If a compactly supported smooth positive half-spinor
`ψ` and a two-form `η` satisfy `D_A⁺ ψ = 0` and `F⁺ = q(ψ) + η`, then

`2 ∫ ‖∇_{A, T} ψ‖² dV + (∫ |ι_T F|² dV + (∫_X F ∧ F) / 2) = 2 ∫_X ⟨T♭ ∧ ι_T F, η⟩ vol`.

The perturbation enters the right side only, and without derivatives. -/
theorem two_mul_integral_norm_covariantDerivative_sq_add_eq_two_mul (hA' : IsConnectionForm A')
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
    {η : SmoothForm IB B ℝ 2}
    (hF : ∀ x, (SmoothForm.selfDualPart oX hA'.circleCurvature).val x =
      alternatingFormEquiv (TangentSpace IB x) 2 (s.quadraticTwoForm o hQ b ρ hρ x (ψ x)) +
        η.val x) :
    2 * ∫ x, ‖(∇⁺) ψ x (T x)‖ ^ 2 ∂riemannianVolume IB B +
      (∫ x, alternatingFormInner (TangentSpace IB x) 1
          (RoughForm.interior T hA'.circleCurvature.val x)
          (RoughForm.interior T hA'.circleCurvature.val x) ∂riemannianVolume IB B +
        integralTopForm oX (RoughForm.wedge hA'.circleCurvature.val hA'.circleCurvature.val) / 2) =
      2 * integralTopForm oX (fun x ↦ alternatingFormInner (TangentSpace IB x) 2
        ((RoughForm.wedge (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB x) ℝ 0
          (innerSL ℝ (T x))) (RoughForm.interior T hA'.circleCurvature.val)) x) (η.val x) •
            riemannianVolumeForm oX x) := by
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
  have hsub := SmoothForm.two_mul_integral_sum_apply_mul_eq_sub oX hT1 hT hFc η (ℓ := ℓ)
    (fun x v _ ↦ by
      have hx : (SmoothForm.selfDualPart oX hA'.circleCurvature - η).val x =
          alternatingFormEquiv (TangentSpace IB x) 2 (s.quadraticTwoForm o hQ b ρ hρ x (ψ x)) :=
        sub_eq_iff_eq_add.2 (hF x)
      rw [hℓ, s.re_inner_cliffordMul_cliffordMul_I_smul, hx]
      ring) e
  rw [← sub_eq_zero, add_sub_assoc, ← hsub,
    s.two_mul_integral_norm_covariantDerivative_sq_eq hs hA' hT hTpar hψ hψc hD e,
    ← integral_const_mul, neg_add_eq_zero]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [hℓ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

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
  have h := s.two_mul_integral_norm_covariantDerivative_sq_add_eq_two_mul hs hA' hT hTpar hT1 oX
    hFc hψ hψc hD (η := 0) (fun x ↦ (hF x).trans (add_zero _).symm)
  simpa [← Pi.zero_def] using h

/-- **The curvature of an unperturbed Seiberg–Witten solution has no component along a parallel unit
field.** Let `(A', ψ)` be a solution as in
`TauCeti.SpinCStructure.two_mul_integral_norm_covariantDerivative_sq_add_eq_zero`, with
`F_{A'} = i F`. If `∫_X F ∧ F ≥ 0`, then `ι_T F = 0` and `∫_X F ∧ F = 0`. Reducible solutions, with
`ψ = 0`, are included. -/
theorem interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_halfSpinorDiracOperator_eq_zero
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
    hT hFc ?_ hnonneg
  have hn : 0 ≤ ∫ x, ‖(∇⁺) ψ x (T x)‖ ^ 2 ∂riemannianVolume IB B :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- **The curvature of a Seiberg–Witten solution along a parallel unit field is bounded by the
perturbation.** Let `(A', ψ)` be a solution for the perturbation `η` as in
`TauCeti.SpinCStructure.two_mul_integral_norm_covariantDerivative_sq_add_eq_two_mul`, with
`F_{A'} = i F` and `η` compactly supported. If `∫_X F ∧ F ≥ 0`, then
`∫_X |ι_T F|² vol ≤ 4 ∫_X |η|² vol`. -/
theorem integralTopForm_inner_interior_le_of_halfSpinorDiracOperator_eq_zero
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
    {η : SmoothForm IB B ℝ 2} (hη : η ∈ compactlySupportedForms IB B 2)
    (hF : ∀ x, (SmoothForm.selfDualPart oX hA'.circleCurvature).val x =
      alternatingFormEquiv (TangentSpace IB x) 2 (s.quadraticTwoForm o hQ b ρ hρ x (ψ x)) +
        η.val x)
    (hnonneg : 0 ≤ integralTopForm oX
      (RoughForm.wedge hA'.circleCurvature.val hA'.circleCurvature.val)) :
    integralTopForm oX (fun x ↦ alternatingFormInner (TangentSpace IB x) 1
        (RoughForm.interior T hA'.circleCurvature.val x)
        (RoughForm.interior T hA'.circleCurvature.val x) • riemannianVolumeForm oX x) ≤
      4 * integralTopForm oX (fun x ↦ alternatingFormInner (TangentSpace IB x) 2
        (η.val x) (η.val x) • riemannianVolumeForm oX x) := by
  have h := s.two_mul_integral_norm_covariantDerivative_sq_add_eq_two_mul hs hA' hT hTpar hT1 oX
    hFc hψ hψc hD hF
  have hCS := SmoothForm.sq_integralTopForm_inner_wedge_interior_le oX hT1 hT (fun _ ↦ rfl) hFc hη
  have hn : 0 ≤ ∫ x, ‖(∇⁺) ψ x (T x)‖ ^ 2 ∂riemannianVolume IB B :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hιs : IsSmoothForm IB ∞ (RoughForm.interior T hA'.circleCurvature.val) :=
    hA'.circleCurvature.isSmoothForm.interior hT
  rw [← SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm oX
    (φ := ⟨RoughForm.interior T hA'.circleCurvature.val, hιs.mem_smoothBundleForms⟩)
    ((mem_compactlySupportedForms IB).mpr (RoughForm.isCompact_tsupport_interior T
      ((mem_compactlySupportedForms IB).mp hFc)))] at h
  -- With `E = ∫ |ι_T F|²`, `N = ∫ |η|²` and `S = ∫ ⟨T♭ ∧ ι_T F, η⟩`: `E ≤ 2 S` and `S² ≤ E N`.
  have hE := RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg oX
    (RoughForm.interior T hA'.circleCurvature.val)
  have hN := RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg oX η.val
  set E := integralTopForm oX (fun x ↦ alternatingFormInner (TangentSpace IB x) 1
    (RoughForm.interior T hA'.circleCurvature.val x)
    (RoughForm.interior T hA'.circleCurvature.val x) • riemannianVolumeForm oX x)
  rcases hE.eq_or_lt with h0 | hE0
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_left ?_ hE0
    nlinarith

/-- **A lower bound for the perturbation of a Seiberg–Witten solution.** Let `(A', ψ)` be a solution
for the perturbation `η` as in
`TauCeti.SpinCStructure.two_mul_integral_norm_covariantDerivative_sq_add_eq_two_mul`, with
`F_{A'} = i F`, `η` compactly supported and `∫_X F ∧ F ≥ 0`. Then

`(∫_X F ∧ α)² ≤ 16 ∫_X |η|² vol * ∫_X |α⁺|² vol`

for every compactly supported two-form `α` with `ι_T α = 0`. If `X` and `α` are closed, the left
side is determined by the first Chern class of the determinant line and the de Rham class of `α`. So
if it is not zero, the equations have no solution for small `η`. -/
theorem sq_integralTopForm_wedge_le_of_halfSpinorDiracOperator_eq_zero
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
    {η : SmoothForm IB B ℝ 2} (hη : η ∈ compactlySupportedForms IB B 2)
    (hF : ∀ x, (SmoothForm.selfDualPart oX hA'.circleCurvature).val x =
      alternatingFormEquiv (TangentSpace IB x) 2 (s.quadraticTwoForm o hQ b ρ hρ x (ψ x)) +
        η.val x)
    (hnonneg : 0 ≤ integralTopForm oX
      (RoughForm.wedge hA'.circleCurvature.val hA'.circleCurvature.val))
    {α : SmoothForm IB B ℝ 2} (hα : α ∈ compactlySupportedForms IB B 2)
    (hαT : RoughForm.interior T α.val = 0) :
    integralTopForm oX (RoughForm.wedge hA'.circleCurvature.val α.val) ^ 2 ≤
      16 * integralTopForm oX (fun x ↦ alternatingFormInner (TangentSpace IB x) 2
        (η.val x) (η.val x) • riemannianVolumeForm oX x) *
      integralTopForm oX (fun x ↦ alternatingFormInner (TangentSpace IB x) 2
        ((SmoothForm.selfDualPart oX α).val x) ((SmoothForm.selfDualPart oX α).val x) •
          riemannianVolumeForm oX x) := by
  have hE := s.integralTopForm_inner_interior_le_of_halfSpinorDiracOperator_eq_zero hs hA' hT hTpar
    hT1 oX hFc hψ hψc hD hη hF hnonneg
  have hA := RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg oX
    (SmoothForm.selfDualPart oX α).val
  refine (SmoothForm.sq_integralTopForm_wedge_le_of_interior_eq_zero oX hT1 hT hFc hα hαT).trans
    (mul_le_mul_of_nonneg_right ?_ hA)
  linarith

end TauCeti.SpinCStructure
