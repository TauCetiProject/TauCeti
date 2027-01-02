/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap

/-!
# Sections parallel at a point

In any specified direction a prescribed vector extends to a local test section whose
covariant derivative vanishes at the given point. Evaluating an alternating map on such
sections leaves only the target connection in the covariant product rule. We also show that
pulling back all arguments by an endomorphism parallel in that direction commutes with
covariant differentiation.
-/

public noncomputable section

open Bundle FiberBundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- Extend a fibre vector to a section differentiable at the point, with vanishing
covariant derivative in one prescribed tangent direction. -/
theorem exists_section_covariantDerivative_eq_zero [SeparatingDual 𝕜 E]
    (cov : CovariantDerivative I F V) (x : M) (u : TangentSpace I x) (w : V x) :
    ∃ S : Π y, V y, MDiffAt (T% S) x ∧ S x = w ∧ cov S x u = 0 := by
  let S := extend F w
  have hs : MDiffAt (T% S) x := mdifferentiableAt_extend I F w
  have hx : S x = w := by simp [S]
  by_cases hu : u = 0
  · exact ⟨S, hs, hx, by rw [hu, map_zero]⟩
  obtain ⟨g, hg, hgu⟩ := TauCeti.exists_contMDiffAt_mvfderiv_eq_one (I := I) hu 1
  let f y := g y - g x
  have hd := hg.mdifferentiableAt one_ne_zero
  have hf : f x = 0 := sub_self _
  have hdf : MDiffAt f x := hd.sub mdifferentiableAt_const
  have hunit : mvfderiv I f x u = 1 := by
    unfold f
    rw [mvfderiv_fun_sub hd mdifferentiableAt_const, mvfderiv_const,
      sub_zero, hgu]
  let W := extend F (cov S x u)
  have hw : MDiffAt (T% W) x := mdifferentiableAt_extend I F _
  have hwx : W x = cov S x u := by simp [W]
  have ht := hdf.smul_section hw
  refine ⟨S - f • W, mdifferentiableAt_sub_section hs ht, ?_, ?_⟩
  · simp [hx, hf]
  rw [cov.isCovariantDerivativeOnUniv.sub hs ht, sub_apply,
    cov.isCovariantDerivativeOnUniv.leibniz_apply hw hdf, hf, hwx, hunit,
    zero_smul, one_smul, zero_add, sub_self]

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  {ι : Type*} [Fintype ι]

/-- On sections parallel in direction `u` at `x`, the induced covariant derivative
of an alternating map evaluates to the covariant derivative of its evaluation. -/
theorem continuousAlternatingMap_apply_of_parallel
    (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
    {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x)
    {s : ι → Π x : M, V x} (hs : ∀ i, MDiffAt (T% (s i)) x)
    {u : TangentSpace I x} (hz : ∀ i, covV (s i) x u = 0) :
    covV.continuousAlternatingMap ι covW A x u (fun i ↦ s i x) =
      covW (fun y ↦ A y (fun i ↦ s i y)) x u := by
  classical
  rw [covV.continuousAlternatingMap_apply covW hA hs u, Finset.sum_eq_zero, sub_zero]
  intro i _
  rw [hz i]
  exact (A x).map_coord_zero i (Function.update_self ..)

/-- If `B` is the pullback of `A` by an endomorphism `J` near `x` and `∇_u J = 0`,
then `∇_u B` is the pullback of `∇_u A` by `J x`. -/
theorem continuousAlternatingMap_comp_of_parallel [IsManifold I 1 M]
    (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
    {A B : Π x : M, V x [⋀^ι]→L[𝕜] W x} {J : Π x : M, V x →L[𝕜] V x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x)
    (hJ : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ V z →L[𝕜] V z) y (J y)) x)
    (heq : ∀ᶠ y in nhds x, ∀ w : ι → V y, B y w = A y (fun i ↦ J y (w i)))
    {u : TangentSpace I x} (hp : covV.hom covV J x u = 0) (v : ι → V x) :
    covV.continuousAlternatingMap ι covW B x u v =
      covV.continuousAlternatingMap ι covW A x u (fun i ↦ J x (v i)) := by
  classical
  -- In local coordinates, precomposition is differentiable in the form and the endomorphism.
  have hB : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (B y)) x := by
    rw [mdifferentiableAt_continuousAlternatingMap_bundle] at hA ⊢
    rw [mdifferentiableAt_hom_bundle] at hJ
    have hpre := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
      (𝕜 := 𝕜) (E := F) (F := F) (G := G) (ι := ι) 1
    have h := (hpre.differentiable (by simp) _).comp_mdifferentiableAt hJ.2
    refine ⟨mdifferentiableAt_id, (h.clm_apply hA.2).congr_of_eventuallyEq ?_⟩
    filter_upwards [heq, (trivializationAt F V x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x)] with y hy hy'
    have hBy : B y = (A y).compContinuousLinearMap (J y) :=
      ContinuousAlternatingMap.ext (hy ·)
    simp only [hBy, Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
    exact ContinuousAlternatingMap.inCoordinates_compContinuousLinearMap
      (F₁ := F) (F₂ := F) (F₃ := G) (A y) (J y) hy'
  let S (i : ι) := extend F (v i)
  have hs (i) : MDiffAt (T% (S i)) x := mdifferentiableAt_extend ..
  let T (i : ι) (y : M) := J y (S i y)
  have ht (i) : MDiffAt (T% (T i)) x := hJ.clm_bundle_apply (hs i)
  have hcov (i) : covV (T i) x u = J x (covV (S i) x u) := by
    unfold T
    rw [covV.covariantDerivative_clm_apply covV hJ (hs i) u, hp, zero_apply, zero_add]
  have hv : v = fun i ↦ S i x := by simp [S]
  rw [hv, covV.continuousAlternatingMap_apply covW hB hs u,
    covV.continuousAlternatingMap_apply covW hA ht u,
    covW.isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem
      (hB.continuousAlternatingMap_bundle_apply hs) (heq.mono fun y hy ↦ hy (S · y))]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [heq.self_of_nhds, hcov]
  exact congrArg (A x) (Function.comp_update (J x) (fun j ↦ S j x) i (covV (S i) x u))

end CovariantDerivative
