/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Flow
public import TauCeti.Geometry.Manifold.Flow.FlowOut
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Flow.LevelProduct
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

/-!
# Potential translation along unit-gradient flows

A complete unit gradient translates its potential, and a Killing gradient preserves level pairings.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)] {f : M → ℝ}

/-- A unit gradient translates its potential at unit speed along its complete `C¹` flow. -/
theorem apply_globalFlow_mgradient_eq_add
    (hv : ContMDiff I I.tangent 1 (T% (mgradient I f)))
    (hc : IsCompleteVectorField (mgradient I f))
    (hunit : ∀ x, inner ℝ (mgradient I f x) (mgradient I f x) = 1)
    (t : ℝ) (x : M) :
    f (globalFlow (mgradient I f) hv hc t x) = f x + t := by
  let φ := globalFlow (mgradient I f) hv hc
  have hd (s : ℝ) : HasDerivAt (fun r ↦ f (φ r x) - r) 0 s := by
    have hf : MDifferentiableAt I 𝓘(ℝ) f (φ s x) :=
      mdifferentiableAt_of_mvfderiv_apply_ne_zero
        (v := mgradient I f (φ s x)) (by rw [mvfderiv_apply_mgradient, hunit]; exact one_ne_zero)
    have h := hasDerivAt_comp_curve hf (isMIntegralCurve_globalFlow hv hc x s)
    rw [mvfderiv_apply_mgradient, hunit] at h
    have h' := h.sub (hasDerivAt_id s)
    -- A scalar derivative subtracts in ℝ; the identity derivative is one.
    change HasDerivAt (fun r ↦ f (φ r x) - r) (1 - 1) s at h'
    simpa only [sub_self] using h'
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simpa only [φ, Flow.map_zero_apply, sub_zero] using (sub_eq_iff_eq_add.mp hconst)

end Flow

section FlowMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] {f : M → ℝ}

/-- The flow-out of a level by a Killing gradient has the product metric at each point where
the trajectory exists and the initial gradient has unit length. -/
theorem inner_mfderiv_flowOf_mgradient_comp
    {F K S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} [TopologicalSpace S] [ChartedSpace K S]
    {ι : S → M} (hkill : IsKillingField I (mgradient I f))
    (p : ℝ × S) (ht : (p.1, ι p.2) ∈ flowDomain (mgradient I f))
    (hunit : inner ℝ (mgradient I f (ι p.2)) (mgradient I f (ι p.2)) = 1)
    (hι : MDifferentiableAt J I ι p.2)
    {c : ℝ} (hlevel : f ∘ ι =ᶠ[𝓝 p.2] fun _ ↦ c)
    (a b : ℝ) (v w : TangentSpace J p.2) :
    let φ := flowOf (mgradient I f)
    inner ℝ
        (mfderiv (𝓘(ℝ).prod J) I (fun z : ℝ × S ↦ φ z.1 (ι z.2)) p
          ((tangentSpaceProdEquiv p).symm (a, v)))
        (mfderiv (𝓘(ℝ).prod J) I (fun z : ℝ × S ↦ φ z.1 (ι z.2)) p
          ((tangentSpaceProdEquiv p).symm (b, w))) =
      a * b + inner ℝ (mfderiv J I ι p.2 v) (mfderiv J I ι p.2 w) := by
  dsimp only
  have hd := mfderiv_flowOf_comp_apply_eq_mfderiv_flowOf (hkill.contMDiff.of_le (by simp))
    (p := p) ht hι
  rw [hd, hd, hkill.inner_mfderiv_flowOf ht, tangentSpaceProdEquiv_symm_apply,
    tangentSpaceProdEquiv_symm_apply]
  have hv := inner_mgradient_mfderiv_eq_zero_of_eventuallyEq_const
    (I := I) (J := J) (ι := ι) p.2 v hlevel
  have hw := inner_mgradient_mfderiv_eq_zero_of_eventuallyEq_const
    (I := I) (J := J) (ι := ι) p.2 w hlevel
  have hv' : inner ℝ (mfderiv J I ι p.2 v) (mgradient I f (ι p.2)) = 0 := by
    rw [real_inner_comm]
    exact hv
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hunit, hv', hw]
  ring

/-- The product diffeomorphism of a complete Killing unit gradient pulls the ambient metric back
to the product of the real-line metric and the induced metric on the zero level. -/
theorem inner_mfderiv_zeroLevelProductDiffeomorph
    {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} [ChartedSpace K {x : M // f x = 0}]
    [IsManifold J 1 {x : M // f x = 0}]
    (hc : IsCompleteVectorField (mgradient I f))
    (hkill : IsKillingField I (mgradient I f))
    (hunit : ∀ x, inner ℝ (mgradient I f x) (mgradient I f x) = 1)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hι : Manifold.IsSmoothEmbedding J I ∞ (Subtype.val : {x : M // f x = 0} → M))
    (gL : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : {x : M // f x = 0} → Type _))
    (hL : ∀ z (v w : TangentSpace J z), gL.inner z v w =
      inner ℝ (mfderiv J I (Subtype.val : {x : M // f x = 0} → M) z v)
        (mfderiv J I (Subtype.val : {x : M // f x = 0} → M) z w))
    (p : ℝ × {x : M // f x = 0}) (v w : TangentSpace (𝓘(ℝ).prod J) p) :
    let φ := globalFlow (mgradient I f) (hkill.contMDiff.of_le (by simp)) hc
    let e := φ.zeroLevelProductDiffeomorph
      (contMDiff_globalFlow_uncurry hc le_top hkill.contMDiff) hf hι
      (apply_globalFlow_mgradient_eq_add _ hc hunit)
    let gR := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := (TangentSpace 𝓘(ℝ) : ℝ → Type _))
    inner ℝ (mfderiv (𝓘(ℝ).prod J) I e p v) (mfderiv (𝓘(ℝ).prod J) I e p w) =
      (gR.prodTangentSpace gL).inner p v w := by
  dsimp only
  rw [ContMDiffRiemannianMetric.prodTangentSpace_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner_real]
  obtain ⟨⟨a, v⟩, rfl⟩ := (tangentSpaceProdEquiv p).symm.surjective v
  obtain ⟨⟨b, w⟩, rfl⟩ := (tangentSpaceProdEquiv p).symm.surjective w
  simp only [ContinuousLinearEquiv.apply_symm_apply, hL]
  rw [Flow.coe_zeroLevelProductDiffeomorph, ← flowOf_eq_globalFlow]
  exact inner_mfderiv_flowOf_mgradient_comp hkill p (hc.mem_flowDomain _ _) (hunit _)
    (hι.contMDiff.mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall fun z ↦ z.property) a b v w

end FlowMetric

end TauCeti.Manifold
