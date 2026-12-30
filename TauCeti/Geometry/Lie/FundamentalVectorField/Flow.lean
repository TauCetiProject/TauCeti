/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Flows of fundamental vector fields

For a Lie group acting on `M`, the orbit `t ↦ exp(t ξ) • x` solves the equation of the fundamental
vector field `ξ_M` as soon as the orbit maps are differentiable at the identity. This proves
`TauCeti.isCompleteVectorField_fundamentalVectorField`. When the bundled global flow is defined,
`GroupLieAlgebra.globalFlow_fundamentalVectorField` identifies it with these orbits.

For the maximal flow on a possibly non-Hausdorff C¹ manifold with corners, differentiability of
the action at the pairs `(exp(t ξ), y)` suffices. Along any solution `γ` on an open interval,
`t ↦ exp(-t ξ) • γ t` has zero derivative, so it is constant. This proves
`GroupLieAlgebra.flowOf_fundamentalVectorField` without differentiating the vector field.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]

/-- If every orbit map is differentiable at the identity, all fundamental vector fields are
complete. The orbit `t ↦ exp(t ξ) • x` is a global solution through `x`. -/
theorem isCompleteVectorField_fundamentalVectorField
    (horbit : ∀ y : M, MDifferentiableAt I I' (fun g : G ↦ g • y) 1) (ξ : GroupLieAlgebra I G) :
    IsCompleteVectorField (fundamentalVectorField I' (M := M) ξ) := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := minSmoothness ℝ 3) (by simp)
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  have : T2Space G := I.t2Space_of_lieGroup (minSmoothness ℝ 3)
  exact isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨_, by simp, ξ.isMIntegralCurve_mulInvariantExp_smul_smul x (fun _ ↦ horbit _)⟩

variable [T2Space G] [BoundarylessManifold I G] [IsManifold I' 1 M]

/-- The bundled global flow of a complete C¹ fundamental vector field through `x` is the
exponential orbit at time `t` if the orbit maps along the segment between `0` and `t` are
differentiable at the identity. -/
theorem _root_.GroupLieAlgebra.globalFlow_fundamentalVectorField [CompleteSpace E'] [T2Space M]
    [BoundarylessManifold I' M] (ξ : GroupLieAlgebra I G)
    (hv : ContMDiff I' I'.tangent 1
      (fun x ↦ (⟨x, fundamentalVectorField I' ξ x⟩ : TangentBundle I' M)))
    (hc : IsCompleteVectorField (fundamentalVectorField I' (M := M) ξ)) (t : ℝ) (x : M)
    (horbit : ∀ s ∈ uIcc 0 t,
      MDifferentiableAt I I' (fun k : G ↦ k • mulInvariantExp (s • ξ) • x) 1) :
    globalFlow (fundamentalVectorField I' ξ) hv hc t x = mulInvariantExp (t • ξ) • x := by
  have hγ : IsMIntegralCurveOn (fun s : ℝ ↦ mulInvariantExp (s • ξ) • x)
      (fundamentalVectorField I' ξ) (uIcc 0 t) :=
    fun s hs ↦ (ξ.hasMFDerivAt_mulInvariantExp_smul_smul x s (horbit s hs)).hasMFDerivWithinAt
  simpa using (eqOn_globalFlow_of_isMIntegralCurveOn hv hc hγ isPreconnected_uIcc
    left_mem_uIcc right_mem_uIcc).symm

/-- The maximal flow of `ξ_M` is the action of `exp(t ξ)` if the action is differentiable at every
pair `(exp(t ξ), y)`. The manifold may have corners and need not be Hausdorff. -/
theorem _root_.GroupLieAlgebra.flowOf_fundamentalVectorField (ξ : GroupLieAlgebra I G)
    (ha : ∀ (t : ℝ) (y : M), MDifferentiableAt (I.prod I') I' (fun p : G × M ↦ p.1 • p.2)
      (mulInvariantExp (t • ξ), y)) (t : ℝ) (x : M) :
    flowOf (fundamentalVectorField I' ξ) t x = mulInvariantExp (t • ξ) • x := by
  have horbit (y : M) : MDifferentiableAt I I' (fun k : G ↦ k • y) 1 := by
    have h := ha 0 y
    rw [zero_smul, mulInvariantExp_zero] at h
    exact MDifferentiableAt.curry_left (f := fun g : G ↦ fun z : M ↦ g • z) h
  have hc := isCompleteVectorField_fundamentalVectorField horbit ξ
  have ht := hc.mem_maximalIntegralCurveInterval x t
  obtain ⟨γ, a, b, hγ, hγ0, h0, htab, heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  rw [flowOf_apply, heq]
  let F : ℝ × M → M := fun p ↦ mulInvariantExp (-(p.1) • ξ) • p.2
  have hF : MDifferentiable (𝓘(ℝ, ℝ).prod I') I' F := by
    have hline : MDifferentiable 𝓘(ℝ) I (fun t : ℝ ↦ mulInvariantExp (t • ξ)) :=
      fun r ↦ (hasMFDerivAt_mulInvariantExp_smul ξ r).mdifferentiableAt
    exact fun p ↦ (ha (-p.1) p.2).comp p
      (((hline.comp (differentiable_neg.mdifferentiable.comp mdifferentiable_fst)).prodMk
        mdifferentiable_snd) p)
  have hcomp (r : ℝ) (δ : ℝ → M) (hδ : HasMFDerivAt 𝓘(ℝ, ℝ) I' δ r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (fundamentalVectorField I' ξ (δ r)))) :=
    (hF (r, δ r)).hasMFDerivAt.comp r ((hasMFDerivAt_id r).prodMk hδ)
  have hh (r : ℝ) (hr : r ∈ Ioo a b) :=
    hcomp r γ ((hγ r hr).hasMFDerivAt (isOpen_Ioo.mem_nhds hr))
  -- At each time the solution has the same velocity as the exponential orbit through it.
  -- Applying F to that orbit gives the constant curve.
  have hconst : mulInvariantExp (-(0 : ℝ) • ξ) • γ 0 = mulInvariantExp (-t • ξ) • γ t := by
    refine MDifferentiableOn.apply_eq_of_mfderiv_eq_zero
      (fun r hr ↦ (hh r hr).mdifferentiableAt.mdifferentiableWithinAt) isOpen_Ioo
      isPreconnected_Ioo ?_ h0 htab
    intro r hr
    let y := mulInvariantExp (-r • ξ) • γ r
    have hδ := ξ.hasMFDerivAt_mulInvariantExp_smul_smul y r (horbit _)
    have hz := (hcomp r _ hδ).mfderiv
    have eq : (F ∘ fun t : ℝ ↦ (id t, mulInvariantExp (t • ξ) • y)) = fun _ ↦ y := by
      funext t
      simp [F, ← mul_smul]
    rw [eq, mfderiv_const] at hz
    rw [(hh r hr).mfderiv]
    have hy : mulInvariantExp (r • ξ) • y = γ r := by simp [y, ← mul_smul]
    beta_reduce at hz
    rw [hy] at hz
    exact hz.symm
  rw [hγ0, neg_zero, zero_smul, mulInvariantExp_zero, one_smul] at hconst
  simp [hconst, ← mul_smul]

end TauCeti
