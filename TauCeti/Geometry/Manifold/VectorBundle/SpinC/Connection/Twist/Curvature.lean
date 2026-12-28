/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.Determinant
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Conjugate

/-!
# The determinant connections of a twisted `Spinᶜ` structure and their curvature

Let `s` be a smooth `Spinᶜ` structure of rank `n` and `L` a smooth principal `U(1)`-bundle. Fix a
connection `A` on the orthonormal frames and a connection `A'` on the determinant circle bundle of
`s`. A connection `a` on `L` gives a connection `A' + 2 a` on the determinant circle bundle of the
twist `s.twist L`, the determinant part of the twist by `a` of the `Spinᶜ` connection of `A` and
`A'` (`TauCeti.SpinCStructure.twistConnectionForm_connectionForm`). This file shows:

* translating `a` by a one-form `b` on the base translates `A' + 2 a` by `2 b`;
* so `a ↦ A' + 2 a` is a bijection from the connections on `L` to those on the determinant circle
  bundle of the twist, both spaces being affine over the one-forms on the base;
* the real curvature two-forms satisfy `F_{A' + 2 a} = F_{A'} + 2 F_a`.

So for a fixed `A'`, such as the canonical connection of an almost complex four-manifold, the
connection variable of the Seiberg–Witten equations on `s.twist L` may be taken to be a connection
on `L`. The identities are proved after pullback to `P ×_B L`, for the principal bundle `P` of `s`,
where `A' + 2 a` is the sum of the pullbacks.

## Main results

* `TauCeti.SpinCStructure.detConnectionForm_twistConnectionForm_add_mpullback_proj`: translation of
  the connection on `L`.
* `TauCeti.SpinCStructure.existsUnique_detConnectionForm_twistConnectionForm_eq`: every connection
  on the determinant circle bundle of the twist is `A' + 2 a` for a unique `a`.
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

omit [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F E IB] [IsContMDiffRiemannianBundle IB ∞ F E]
  [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)] in
/-- Pullback along `(p, q) ↦ [[(p, q), 1], 1]`, as one map of fibres and in two steps. -/
private theorem mpullback_inl_comp_twistInl
    (η : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle
      (spinCDetCircleBundle n hpos(n) (s.twist L).P)) (EuclideanSpace ℝ (Fin 1)) 1) :
    SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := (s.twist L).P) n hpos(n)).fiberwiseMap_comp s.contMDiff_fiberwiseMap_twistInl) η =
      SmoothForm.mpullback _ s.contMDiff_fiberwiseMap_twistInl (SmoothForm.mpullback _
        (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := (s.twist L).P) n hpos(n)) η) := by
  rw [SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _
    (ManifoldTotalSpace.fiberwiseMap_comp (E' := (s.twist L).P) _ (s.twistInl L)) _

/-- **Translating the connection on the line translates the determinant connection twice.** For a
`u(1)`-valued one-form `b` on the base, `A' + 2 (a + π^* b) = (A' + 2 a) + π^* (2 b)` on the
determinant circle bundle of the twist. -/
theorem detConnectionForm_twistConnectionForm_add_mpullback_proj (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (ha : IsConnectionForm a)
    (b : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1) :
    tw(A, A', a + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle L IB (𝓡 1)) b)
      = tw(A, A', a) + SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) ((2 : ℝ) • b) := by
  have hC := s.isConnectionForm_connectionForm hs A A' hA hA'
  refine (isConnectionForm_detConnectionForm (isConnectionForm_twistConnectionForm hC
    (ha.add_mpullback_proj b))).eq_of_mpullback_fiberwiseMap_eq
    ((isConnectionForm_detConnectionForm (isConnectionForm_twistConnectionForm hC
      ha)).add_mpullback_proj _)
    ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := (s.twist L).P) n
      hpos(n)).fiberwiseMap_comp s.contMDiff_fiberwiseMap_twistInl) ?_
  -- On `P ×_B L` both sides are `pr₁^* ι^* A' + 2 pr₂^* a + 2 π^* b`.
  rw [map_add, mpullback_fiberwiseMap_mpullback_proj, mpullback_inl_comp_twistInl,
    mpullback_inl_comp_twistInl,
    mpullback_mpullback_detConnectionForm_twistConnectionForm_connectionForm
      (ha.add_mpullback_proj b) hs hA hA',
    mpullback_mpullback_detConnectionForm_twistConnectionForm_connectionForm ha hs hA hA',
    map_add, mpullback_fiberwiseMap_mpullback_proj, smul_add,
    _root_.map_smul, add_assoc]

/-- **Every connection on the determinant line of the twist is `A' + 2 a` for a unique `a`.** Fix a
connection `A` on the orthonormal frames and a connection `A'` on the determinant circle bundle of
`s`. For every connection form `D` on the determinant circle bundle of `s.twist L` there is exactly
one connection form `a` on `L` such that `D` is the determinant connection of the twist by `a` of
the `Spinᶜ` connection of `A` and `A'`. -/
theorem existsUnique_detConnectionForm_twistConnectionForm_eq [IB.Boundaryless]
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    {D : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle
      (spinCDetCircleBundle n hpos(n) (s.twist L).P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hD : IsConnectionForm D) :
    ∃! a : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1,
      IsConnectionForm a ∧ tw(A, A', a) = D := by
  have hC := s.isConnectionForm_connectionForm hs A A' hA hA'
  obtain ⟨a₀, ha₀⟩ := exists_isConnectionForm (IB := IB) (IG := 𝓡 1) (G := Circle) (P := L)
  have h₀ := isConnectionForm_detConnectionForm (isConnectionForm_twistConnectionForm hC ha₀)
  obtain ⟨b, hb, huniq⟩ := h₀.existsUnique_eq_add_mpullback_proj hD
  have hb₂ : (2 : ℝ) • (2 : ℝ)⁻¹ • b = b := smul_inv_smul₀ two_ne_zero b
  refine ⟨a₀ + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle L IB (𝓡 1))
    ((2 : ℝ)⁻¹ • b), ⟨ha₀.add_mpullback_proj _, ?_⟩, fun a ⟨ha, haD⟩ ↦ ?_⟩
  · rw [detConnectionForm_twistConnectionForm_add_mpullback_proj hs hA hA' ha₀, hb₂, ← hb]
  · obtain ⟨c, rfl, -⟩ := ha₀.existsUnique_eq_add_mpullback_proj ha
    rw [detConnectionForm_twistConnectionForm_add_mpullback_proj hs hA hA' ha₀] at haD
    rw [← huniq _ haD.symm, inv_smul_smul₀ two_ne_zero]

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
  have key {P : B → Type _} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
      [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
      [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] {f : ∀ b, FiberProd s.P L b → P b}
      (hf : ContMDiff (IB.prod (IC(n).prod (𝓡 1))) (IB.prod (𝓡 1)) ∞
        (fiberwiseMap (F := SpinC(n) × Circle) (F' := Circle) f))
      {η : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}
      (hη : IsConnectionForm η) :
      SmoothForm.mpullback _ hsub.contMDiff hη.circleCurvature =
        mextDerivₗ _ 1 (SmoothForm.mapCoeff
          ((ContinuousMonoidHom.id Circle).groupLieAlgebraWeight (𝓡 1))
          (SmoothForm.mpullback _ hf η)) := by
    rw [← mpullback_fiberwiseMap_mpullback_proj hf, hη.circleCurvature_def,
      hη.mpullback_proj_curvaturePairing_eq_mextDerivₗ, ← SmoothForm.mextDerivₗ_mpullback,
      SmoothForm.mpullback_mapCoeff]
  rw [map_add, _root_.map_smul,
    key ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := (s.twist L).P) n
      hpos(n)).fiberwiseMap_comp s.contMDiff_fiberwiseMap_twistInl) hD,
    key ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hpos(n)).fiberwiseMap_comp
      FiberProd.contMDiff_fiberwiseMap_fst) hA',
    key FiberProd.contMDiff_fiberwiseMap_snd ha, mpullback_inl_comp_twistInl,
    mpullback_mpullback_detConnectionForm_twistConnectionForm_connectionForm ha hs hA hA',
    SmoothForm.mpullback_mpullback, map_add, map_add, _root_.map_smul, _root_.map_smul]
  congr 3
  exact SmoothForm.mpullback_congr _ _ (ManifoldTotalSpace.fiberwiseMap_comp _ _).symm A'

end TauCeti.SpinCStructure
