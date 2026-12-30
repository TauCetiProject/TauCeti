/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.MonopoleMap.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Weitzenbock

/-!
# Witten's bound for the zeros of the Seiberg–Witten map

Let `s` be a smooth `Spinᶜ` structure on the tangent bundle of a closed Riemannian four-manifold
`B`, and let `(A, ψ)` be a zero of the Seiberg–Witten map with perturbation `η`, a smooth section of
the bundle `Λ⁺` of self-dual two-forms, for the Levi-Civita connection:

`F_A⁺ = q(ψ) + η`, `D_A ψ = 0`.

Witten's pointwise bound on the spinor
(`TauCeti.SpinCStructure.norm_sq_le_max_of_halfSpinorDiracOperator_eq_zero`) is stated for the
curvature equation in two-vectors of the tangent spaces. This file states it for the equation in
`Λ⁺`, with the norm of `η` taken in the bundle `Λ²` of two-forms: if `2 √2 |η| - Scal ≤ C`, then
`|ψ|² ≤ max 0 C`.

## Main results

* `TauCeti.SpinCStructure.norm_sq_le_max_of_monopoleMap_eq_zero`: Witten's bound.

## References

* E. Witten, *Monopoles and four-manifolds*, Math. Res. Lett. 1 (1994), 769–796, §3.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §§5.1–5.2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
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
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [CompactSpace B]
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
local instance instIsContinuousRiemannianBundleTangentSpaceWittenBound :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

-- The tangent spaces have the dimension of the model space.
local instance (x : B) : Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- **Witten's bound for the zeros of the Seiberg–Witten map.** Let `(A, ψ)` be a smooth solution of
`F_A⁺ = q(ψ) + η`, `D_A ψ = 0` on a closed Riemannian four-manifold, for the Levi-Civita connection,
when the positive half-spinors have complex dimension two. If `2 √2 |η| - Scal ≤ C` everywhere, then
`|ψ|² ≤ max 0 C` everywhere. The norm of `η` is that of
its image in the bundle of two-forms. -/
theorem norm_sq_le_max_of_monopoleMap_eq_zero
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ 1, s.halfSpinorBundle o hQ b ρ hρ 1⟯}
    {η : Cₛ^∞⟮IB; TwoFormModel.selfDual o hQ b, s.selfDualTwoFormBundle o hQ b⟯}
    (h : s.monopoleMap o hQ b ρ hρ hs (leviCivitaConnection IB B) rfl
      (isMetricCompatible_leviCivitaConnection IB) hA' ψ η = 0)
    {C : ℝ} (hC : ∀ x, 2 * √2 * ‖s.selfDualTwoFormBundleInclusion o hQ b (η x)‖ -
      (leviCivitaConnection IB B).scalarCurvature x ≤ C)
    (x : B) : ‖ψ x‖ ^ 2 ≤ max 0 C := by
  rw [monopoleMap_eq_zero_iff] at h
  -- The two-vectors of the values of `η`.
  let η' (y : B) : ⋀[ℝ]^2 (TangentSpace IB y) :=
    (s.twoFormEquiv hQ b y).symm (s.selfDualTwoFormBundleInclusion o hQ b (η y))
  have hη' (y : B) : ‖η' y‖ = ‖s.selfDualTwoFormBundleInclusion o hQ b (η y)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← s.inner_twoFormEquiv_twoFormEquiv (hQ := hQ) (b := b),
      LinearEquiv.apply_symm_apply]
  refine s.norm_sq_le_max_of_halfSpinorDiracOperator_eq_zero hs h₂ hA' ψ.contMDiff (η := η') h.2
    (fun y ↦ ?_) (fun y ↦ (hη' y).symm ▸ hC y) x
  have hy := congrArg (s.selfDualTwoFormBundleInclusion o hQ b) (h.1 y)
  rw [selfDualCurvatureSection_apply, selfDualTwoFormBundleInclusion_selfDualPartForm, map_add,
    selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDual,
    twoFormBundleEquivAlternatingForm_symm_apply, selfDualPartTwoFormBundle_apply,
    hodgeStarTwoFormBundle_twoFormEquiv] at hy
  refine (s.twoFormEquiv hQ b y).injective ?_
  rw [_root_.map_smul, map_add, map_add, hy, LinearEquiv.apply_symm_apply]

end TauCeti.SpinCStructure
