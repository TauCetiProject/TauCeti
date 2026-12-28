/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.Determinant
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Conjugate

/-!
# The curvature of the determinant connection of a twisted `Spinᶜ` structure

Let `s` be a smooth `Spinᶜ` structure of rank `n` and `L` a smooth principal `U(1)`-bundle. Fix a
connection `A` on the orthonormal frames and a connection `A'` on the determinant circle bundle of
`s`. A connection `a` on `L` gives a connection `A' + 2 a` on the determinant circle bundle of the
twist `s.twist L`, the determinant part of the twist by `a` of the `Spinᶜ` connection of `A` and
`A'` (`TauCeti.SpinCStructure.twistConnectionForm_connectionForm`), and every connection on that
bundle arises from exactly one `a`
(`TauCeti.SpinCStructure.existsUnique_detConnectionForm_twistConnectionForm_eq`). This file shows
that the real curvature two-forms satisfy `F_{A' + 2 a} = F_{A'} + 2 F_a`.

So for a fixed `A'`, such as the canonical connection of an almost complex four-manifold, the
connection variable of the Seiberg–Witten equations on `s.twist L` may be taken to be a connection
on `L`, with curvature computed from that of `a`. The identity is proved after pullback to
`P ×_B L`, for the principal bundle `P` of `s`, where `A' + 2 a` is the sum of the pullbacks and
each curvature is the exterior derivative of the pulled-back connection form
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_proj_circleCurvature_eq_mextDerivₗ`).

## Main results

* `TauCeti.SpinCStructure.circleCurvature_detConnectionForm_twistConnectionForm`: the curvature.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 and §6.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hpos(" n ")" =>
  QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- The structure group `Spinᶜ(n)`. -/
local notation "SpinC(" n ")" => spinCGroup (realCliffordForm n 0) hpos(n)

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {L : B → Type} [TopologicalSpace (TotalSpace Circle L)] [∀ b, TopologicalSpace (L b)]
  [FiberBundle Circle L] [∀ b, MulAction Circleᵐᵒᵖ (L b)] [PrincipalBundle Circle L]
  {n : ℕ} [NeZero n] {s : SpinCStructure F E n}

variable [ContMDiffFiberBundle ∞ SpinC(n) s.P IB IC(n)]
  [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)]
-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := SpinC(n)) (F' := EuclideanOrthogonal(n)) s.frameFiber))
  {A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1}
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n hpos(n) s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  {a : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1}

/-- The determinant connection `A' + 2 a` of the twist, abbreviated in this file. -/
local notation "tw(" A ", " A' ", " a ")" => SpinCStructure.detConnectionForm
  (SpinCStructure.twist _ _)
  (SpinCStructure.twistConnectionForm _ (SpinCStructure.connectionForm _ hs A A') a)

/-- **The curvature of the determinant connection of the twist** is `F_{A' + 2 a} = F_{A'} + 2 F_a`,
as real two-forms on the base. -/
theorem circleCurvature_detConnectionForm_twistConnectionForm [IB.Boundaryless]
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') (ha : IsConnectionForm a)
    (hD : IsConnectionForm tw(A, A', a)) :
    hD.circleCurvature = hA'.circleCurvature + (2 : ℝ) • ha.circleCurvature := by
  have hsub := ManifoldTotalSpace.isSubmersion_proj ∞ (SpinC(n) × Circle) (FiberProd s.P L) IB
    (IC(n).prod (𝓡 1))
  refine SmoothForm.mpullback_injective_of_surjective hsub.contMDiff
    (ManifoldTotalSpace.proj_surjective _ (FiberProd s.P L))
    (hsub.surjective_mfderiv (by simp)) ?_
  -- On `P ×_B L` the curvature is the exterior derivative of the connection form.
  rw [map_add, _root_.map_smul,
    hD.mpullback_proj_circleCurvature_eq_mextDerivₗ
      ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := (s.twist L).P) n
        hpos(n)).fiberwiseMap_comp s.contMDiff_fiberwiseMap_twistInl),
    hA'.mpullback_proj_circleCurvature_eq_mextDerivₗ
      ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hpos(n)).fiberwiseMap_comp
        FiberProd.contMDiff_fiberwiseMap_fst),
    ha.mpullback_proj_circleCurvature_eq_mextDerivₗ FiberProd.contMDiff_fiberwiseMap_snd,
    mpullback_inl_comp_twistInl,
    mpullback_mpullback_detConnectionForm_twistConnectionForm_connectionForm ha hs hA hA',
    SmoothForm.mpullback_mpullback, map_add, map_add, _root_.map_smul, _root_.map_smul]
  congr 3
  exact SmoothForm.mpullback_congr _ _ (ManifoldTotalSpace.fiberwiseMap_comp _ _).symm A'

end TauCeti.SpinCStructure
