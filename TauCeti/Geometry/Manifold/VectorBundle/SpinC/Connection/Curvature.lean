/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Character
public import TauCeti.Geometry.Lie.Tangent.Bracket
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Determinant
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor
import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Trace

/-!
# The determinant part of the curvature of a `Spinᶜ` connection

Let `s` be a smooth `Spinᶜ(n)` structure on a Riemannian vector bundle `E → B`, `A` a connection
form on the orthonormal frame bundle of `E`, `A'` one on the determinant circle bundle of `s`, and
`ω` the `Spinᶜ` connection form they determine (`TauCeti.SpinCStructure.connectionForm`). Under
`spinᶜ(n) ≃ o(n) × u(1)` the second component of the curvature of `ω` is the pullback of the
curvature of `A'` (`TauCeti.SpinCStructure.mapCoeff_snd_comp_gaugeCurvature_connectionForm`), and it
is read off by the differential of the determinant character `det : Spinᶜ(n) → U(1)`. So the
central curvature form of `ω` for the real weight `ξ ↦ Im (ι_* (d det ξ))` of `det` is the curvature
two-form `F` of the determinant connection, `F_A = i F`
(`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`,
`TauCeti.SpinCStructure.curvaturePairing_connectionForm_det`).

For `n = 4` this identifies the trace of the curvature of a half-spinor bundle `W^ε` of complex rank
two. That curvature is the curvature of `ω` acting through the Lie algebra of `Spinᶜ(4)`, whose
elements act on the half-spinors with trace the differential of `det`
(`TauCeti.SpinCStructure.trace_eq_of_forall_eq_fundamentalLinearMap`), so its trace is `i F`
(`TauCeti.SpinCStructure.trace_eq_of_forall_eq_curvatureTensor_halfSpinorBundle`).

## Main results

* `TauCeti.SpinCStructure.curvaturePairing_connectionForm_det`: the central curvature form of the
  `Spinᶜ` connection for the weight of the determinant character is the curvature two-form of the
  determinant connection.
* `TauCeti.SpinCStructure.trace_eq_of_forall_eq_curvatureTensor_halfSpinorBundle`: the trace of the
  curvature of a half-spinor bundle.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle Manifold Module Module.End MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti.SpinCStructure

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The determinant part of the curvature -/

section Determinant

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

variable [IsManifold IB ∞ B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ F)]
  (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      (F' := EuclideanOrthogonal(n)) s.frameFiber))
  {A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1}
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) s.P))
    (EuclideanSpace ℝ (Fin 1)) 1}
  {βK : realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
    realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      realSpinLieModel n × EuclideanSpace ℝ (Fin 1)}

/-- **The determinant part of the curvature of a `Spinᶜ` connection.** The central curvature form
of the `Spinᶜ` connection form `ω` of `A` and `A'`, for the real weight `ξ ↦ Im (ι_* (d det ξ))` of
the determinant character `det : Spinᶜ(n) → U(1)`, is the curvature two-form `F` of the connection
`A'` on the determinant circle bundle, `F_A = i F`, for the identification `Im ∘ ι_*` of the Lie
algebra of the circle with `ℝ` (`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`). -/
theorem curvaturePairing_connectionForm_det
    (hβK : ∀ a b : GroupLieAlgebra IC(n) (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    (s.isConnectionForm_connectionForm hs A A' hA hA').curvaturePairing hβK
        ((detContinuousMonoidHom (realCliffordForm n 0)
          hQ).groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IC(n))) =
      hA'.circleCurvature := by
  rw [IsConnectionForm.circleCurvature_def]
  have hf := (contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs
  have hβ' := GroupLieAlgebra.bracketCLM_apply (𝓡 1) Circle
  refine .symm ((IsConnectionForm.eq_curvaturePairing_iff _).2 ?_)
  -- The weight of `det` is `Im ∘ ι_*` applied to the second component of `spinᶜ(n) ≃ o(n) × u(1)`.
  have hw (ξ : realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) :
      LinearMap.toContinuousLinearMap imCircleLieAlgebra
        ((ContinuousLinearMap.snd ℝ _ _).comp
          (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ).toContinuousLinearMap ξ) =
        (detContinuousMonoidHom (realCliffordForm n 0) hQ).groupLieAlgebraWeight IC(n) ξ := by
    have hdet : ((detContinuousMonoidHom (realCliffordForm n 0) hQ :
        spinCGroup (realCliffordForm n 0) hQ →ₜ* Circle) :
          spinCGroup (realCliffordForm n 0) hQ →* Circle) = det (realCliffordForm n 0) hQ :=
      MonoidHom.ext (detContinuousMonoidHom_apply _ hQ)
    have hmap := (congrArg (fun f : spinCGroup (realCliffordForm n 0) hQ →* Circle ↦
      f.groupLieAlgebraMap IC(n) (𝓡 1)) hdet).trans (groupLieAlgebraMap_det n hQ)
    exact (congrArg imCircleLieAlgebra (DFunLike.congr_fun hmap ξ).symm).trans
      (ContinuousMonoidHom.groupLieAlgebraWeight_apply _ ξ).symm
  have h := congrArg (SmoothForm.mapCoeff (F := EuclideanSpace ℝ (Fin 1))
      (LinearMap.toContinuousLinearMap imCircleLieAlgebra))
    (s.mapCoeff_snd_comp_gaugeCurvature_connectionForm hs A A' hβK hβ')
  rw [← SmoothForm.mpullback_mapCoeff, ← SmoothForm.mpullback_mapCoeff] at h
  -- Chained as terms: the model spaces are the Lie algebras only up to unfolding.
  refine Eq.trans ?_ ((congrArg (fun φ ↦ SmoothForm.mpullback _ hf
    (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_snd φ))
      (hA'.mpullback_proj_curvaturePairing (hβ := hβ') (hL := fun g ξ ↦
        congrArg (LinearMap.toContinuousLinearMap imCircleLieAlgebra)
          (Lie.adjointContinuousLinearMap_apply_of_isMulCommutative g ξ)))).trans
        (h.symm.trans (SmoothForm.mapCoeff_mapCoeff_eq_mapCoeff hw _)))
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  refine SmoothForm.mpullback_congr _ _ (funext fun y ↦ ?_) _
  simp only [ManifoldTotalSpace.proj, Function.comp_apply,
    ManifoldTotalSpace.homeomorph_symm_fiberwiseMap]

end Determinant

/-! ### The curvature of the half-spinor bundles -/

section HalfSpinor

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ F)]
  (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P IB IC(4)]
  (hs : ContMDiff (IB.prod IC(4)) (IB.prod IO(4)) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal(4)) s.frameFiber))
  {A : SmoothForm (IB.prod IO(4))
    (ManifoldTotalSpace EuclideanOrthogonal(4)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin 4))))
    OrthogonalLieAlgebra(4) 1}
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  [ContMDiffVectorBundle ∞ (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε) IB]

/-- **The trace of the curvature of a half-spinor bundle.** When `W^ε` has complex rank two, the
curvature `R(u, v)` of the connection induced on `W^ε` by a metric connection `A` and a determinant
connection `A'` has complex trace `i F(u, v)`, where `F_A = i F` is the curvature of `A'`. The
complex linear map `T` is `R(u, v)` with its complex linearity
(`TauCeti.AssociatedBundle.curvatureTensor_covariantDerivative_const_smul`). -/
theorem trace_eq_of_forall_eq_curvatureTensor_halfSpinorBundle [IB.Boundaryless]
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A')
    (x : B) (u v : TangentSpace IB x) (T : Module.End ℂ (s.halfSpinorBundle o hQ b ρ hρ ε x))
    (hT : ∀ φ, haveI := (AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
        (F := o.HalfSpinModel hQ b ρ hρ ε) (s.isConnectionForm_connectionForm hs A A' hA hA') ⊤)
      T φ = (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε)
        (s.connectionForm hs A A')).curvatureTensor x u v φ) :
    LinearMap.trace ℂ (s.halfSpinorBundle o hQ b ρ hρ ε x) T =
      hA'.circleCurvature.val x ![u, v] * Complex.I := by
  have (y : B) : Nonempty (s.P y) := nonempty_fiber_of_nonempty SpinC s.P y
  have hβ := GroupLieAlgebra.bracketCLM_apply IC(4) SpinC
  have hω := s.isConnectionForm_connectionForm hs A A' hA hA'
  set p := (trivializationAt SpinC s.P x).symm x 1
  have hsec : MDifferentiableAt IB (IB.prod IC(4)) (fun y ↦ ManifoldTotalSpace.homeomorph SpinC s.P
      ⟨y, (trivializationAt SpinC s.P x).symm y 1⟩) x :=
    (ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm
      (n := 1) x 1).mdifferentiableAt one_ne_zero
  -- In the frame `p` the curvature is the infinitesimal action of `s^* F_ω (u, v)`.
  let e := (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC (F := o.HalfSpinModel hQ b ρ hρ ε)
    p).toLinearEquiv
  rw [← LinearMap.trace_conj' T e.symm, ← s.curvaturePairing_connectionForm_det hs hβ hA hA',
    hω.curvaturePairing_apply_eq_mpullback hsec]
  refine trace_eq_of_forall_eq_fundamentalLinearMap h₂ _ _ fun φ ↦ ?_
  have he (ψ : o.HalfSpinModel hQ b ρ hρ ε) : e ψ = AssociatedBundle.mk SpinC p ψ :=
    AssociatedBundle.mkLinearIsometryEquiv_apply p ψ
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.symm_apply_eq, hT, he, he]
  exact AssociatedBundle.curvatureTensor_covariantDerivative_mk hβ hω x u v φ

end HalfSpinor

end TauCeti.SpinCStructure
