/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Symplectic.PolarCompatible
public import TauCeti.Topology.VectorBundle.Complex.Structure
import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Compatible complex structures on symplectic vector bundles

Let `V → M` be a real vector bundle of finite rank over a manifold, carrying a smooth field `σ` of
symplectic forms on its fibres: a symplectic vector bundle, such as the tangent bundle of a
symplectic manifold or the normal bundle of a symplectic submanifold. Give `V` a smooth bundle
metric `g`. At each point `x`, the polar normalization
`TauCeti.SymplecticForm.polarComplexStructure` of `σ_x` on the inner product space `(V_x, g_x)`
is a complex structure on `V_x` compatible with `σ_x` and orthogonal for `g_x`: if `A` is the
operator with `g(A u, v) = σ(u, v)`, it is the polar factor `J = A (-A²)^(-1/2)`. This file
shows that these complex structures depend smoothly on `x`
(`TauCeti.Bundle.contMDiff_polarComplexStructure`): they form a smooth section of the
endomorphism bundle of `V`.

Since every smooth vector bundle of finite rank over a σ-compact Hausdorff manifold carries a smooth
bundle metric, every smooth symplectic vector bundle over such a base carries a smooth complex
structure compatible with its symplectic form
(`TauCeti.Bundle.exists_compatible_contMDiff`). For the tangent bundle this gives the compatible
almost complex structures of a symplectic manifold
(`TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure`); for the normal bundle of a
symplectic submanifold it gives the complex structure entering the local model of a neighbourhood
of the submanifold.

Smoothness is checked in a trivialization of `V`. There `g` and `σ` become smooth families of
bilinear forms on a model fibre, and the polar normalization becomes the expression of
`TauCeti.SymplecticForm.conjContinuousAlgEquiv_toContinuousLinearMap_polarComplexStructure`,
built from the metric change transport, the square root of the continuous functional calculus and
inversion, each of which depends smoothly on its argument.

## Main results

* `TauCeti.Bundle.contMDiff_polarComplexStructure`: for a smooth bundle metric, the polar
  normalizations of a smooth field of symplectic forms form a smooth section of the endomorphism
  bundle.
* `TauCeti.Bundle.exists_compatible_contMDiff`: a smooth symplectic vector bundle of finite rank
  over a σ-compact Hausdorff manifold carries a smooth compatible complex structure.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.5 (polar normalization of a symplectic form against an inner
  product) and Section 2.6 (compatible complex structures on symplectic vector bundles).
-/

public section

noncomputable section

open Bundle Module Filter InnerProductSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.Bundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M]

local postfix:1024 "♯" => continuousLinearMapOfBilin (𝕜 := ℝ)

/-- Smooth dependence of polar normalization in coordinates: if `g` and `s` are families of
bilinear forms on `F` which are smooth at `x₀`, with `g♯` and `-A²` strictly positive near `x₀`,
where `R = (g♯)^(-1/2)` is the metric change transport and `A = R s♯ R`, then
`R A (√(-A²))⁻¹ √(g♯)` is smooth at `x₀`. -/
private theorem contMDiffAt_metricChangeTransport_mul_mul_sqrt {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {g s : M → F →L[ℝ] F →L[ℝ] ℝ} {x₀ : M} {U : Set M} (hU : U ∈ 𝓝 x₀)
    (hg : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ g x₀)
    (hs : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ s x₀)
    (hgpos : ∀ y ∈ U, IsStrictlyPositive (g y)♯)
    (hApos : ∀ y ∈ U, IsStrictlyPositive (-((g y).metricChangeTransport * (s y)♯ *
      (g y).metricChangeTransport * ((g y).metricChangeTransport * (s y)♯ *
        (g y).metricChangeTransport)))) :
    ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F) ∞ (fun y ↦ (g y).metricChangeTransport *
      ((g y).metricChangeTransport * (s y)♯ * (g y).metricChangeTransport *
        Ring.inverse (CFC.sqrt (-((g y).metricChangeTransport * (s y)♯ *
          (g y).metricChangeTransport * ((g y).metricChangeTransport * (s y)♯ *
            (g y).metricChangeTransport))))) * CFC.sqrt (g y)♯) x₀ := by
  set R : M → F →L[ℝ] F := fun y ↦ (g y).metricChangeTransport
  set A : M → F →L[ℝ] F := fun y ↦ R y * (s y)♯ * R y
  have hx₀ := mem_of_mem_nhds hU
  -- The transport, its inverse `√(g♯)` and `√(-A²)` are smooth on the strictly positive
  -- operators, inversion is smooth at units, and products are smooth.
  have hR : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F) ∞ R x₀ :=
    ((ContinuousLinearMap.contDiffOn_metricChangeTransport.contDiffWithinAt
      (hgpos x₀ hx₀)).comp_contMDiffWithinAt hg.contMDiffWithinAt hgpos).contMDiffAt hU
  have hQ : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F) ∞ (fun y ↦ CFC.sqrt (g y)♯) x₀ :=
    ((ContinuousLinearMap.contDiffOn_sqrt_continuousLinearMapOfBilin.contDiffWithinAt
      (hgpos x₀ hx₀)).comp_contMDiffWithinAt hg.contMDiffWithinAt hgpos).contMDiffAt hU
  have hA : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F) ∞ A x₀ :=
    (hR.clm_comp (contDiff_continuousLinearMapOfBilin.comp_contMDiffAt hs)).clm_comp hR
  have hAA : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F) ∞ (fun y ↦ -(A y * A y)) x₀ := (hA.clm_comp hA).neg
  -- The point is named explicitly: the strictly positive value `-(A x₀ * A x₀)` alone does not
  -- determine the function it is a value of.
  have hsqrt : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F) ∞ (fun y ↦ CFC.sqrt (-(A y * A y))) x₀ :=
    (ContDiffWithinAt.comp_contMDiffWithinAt (f := fun y ↦ -(A y * A y)) (x := x₀)
      (ContinuousLinearMap.contDiffOn_sqrt.contDiffWithinAt (hApos x₀ hx₀))
      hAA.contMDiffWithinAt hApos).contMDiffAt hU
  obtain ⟨u, hu⟩ := (CFC.isUnit_sqrt_iff _ (hApos x₀ hx₀).nonneg).2 (hApos x₀ hx₀).isUnit
  have hinv := contDiffAt_ringInverse ℝ (n := ∞) u
  rw [hu] at hinv
  exact (hR.clm_comp ((hA.clm_comp (ContDiffAt.comp_contMDiffAt
    (f := fun y ↦ CFC.sqrt (-(A y * A y))) (x := x₀) hinv hsqrt)))).clm_comp hQ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, FiniteDimensional ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- **The polar normalizations of a smooth symplectic vector bundle are smooth.** Let `V` carry a
smooth bundle metric and a field `σ` of symplectic forms on its fibres, smooth in the sense that
the continuous bilinear forms `Ω` with `Ω x u v = σ x u v` form a smooth section of the bundle of
bilinear forms. Then the polar normalizations of the `σ x` for the metric form a smooth section of
the endomorphism bundle of `V`. -/
theorem contMDiff_polarComplexStructure [RiemannianBundle V]
    [IsContMDiffRiemannianBundle IB ∞ F V] {Ω : Π x, V x →L[ℝ] V x →L[ℝ] ℝ}
    (hΩ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) x (Ω x)))
    (σ : Π x, SymplecticForm (V x)) (hσ : ∀ x u v, Ω x u v = σ x u v) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ (fun x ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun x ↦ V x →L[ℝ] V x) x
        (LinearMap.toContinuousLinearMap (σ x).polarComplexStructure.toLinearMap)) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  set e := trivializationAt F V x₀
  have hU : e.baseSet ∈ 𝓝 x₀ := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀)
  -- Read the metric and the form in the trivialization `e`, then on an inner product space `W`
  -- through an isomorphism `T : F ≃ W`, where the functional calculus is available.
  obtain ⟨g, hg, hgi⟩ := (inferInstance : IsContMDiffRiemannianBundle IB ∞ F V).exists_contMDiff
  obtain ⟨gc, hgc, hgc_apply⟩ := TauCeti.Manifold.exists_contMDiffAt_apply_eq_apply_symm (hg x₀)
  obtain ⟨sc, hsc, hsc_apply⟩ := TauCeti.Manifold.exists_contMDiffAt_apply_eq_apply_symm (hΩ x₀)
  obtain ⟨W, _, _, _, ⟨T⟩⟩ : ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W), Nonempty (F ≃L[ℝ] W) :=
    ⟨EuclideanSpace ℝ (Fin (finrank ℝ F)), inferInstance, inferInstance, inferInstance,
      ⟨ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm⟩⟩
  let Ts : W →L[ℝ] F := T.symm
  let pull : (F →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ W F ℝ).flip Ts
  let gW (y : M) : W →L[ℝ] W →L[ℝ] ℝ := pull.comp ((gc y).comp Ts)
  let sW (y : M) : W →L[ℝ] W →L[ℝ] ℝ := pull.comp ((sc y).comp Ts)
  -- Over the base set, `gW` and `sW` are the metric and the form read through `K y : V y ≃ W`.
  let K (y : M) (hy : y ∈ e.baseSet) : V y ≃L[ℝ] W := (e.continuousLinearEquivAt ℝ y hy).trans T
  have hgW_apply (y : M) (hy : y ∈ e.baseSet) (c d : W) :
      gW y c d = ⟪(K y hy).symm c, (K y hy).symm d⟫_ℝ := by
    rw [hgi]
    exact hgc_apply y hy _ _
  have hsW_apply (y : M) (hy : y ∈ e.baseSet) (c d : W) :
      sW y c d = σ y ((K y hy).symm c) ((K y hy).symm d) := by
    rw [← hσ]
    exact hsc_apply y hy _ _
  have hgpos (y : M) (hy : y ∈ e.baseSet) : IsStrictlyPositive (gW y)♯ :=
    isStrictlyPositive_continuousLinearMapOfBilin_of_injective
      (K := (K y hy).symm.toLinearEquiv.toLinearMap) (K y hy).symm.injective (hgW_apply y hy)
  have hApos (y : M) (hy : y ∈ e.baseSet) := ((σ y).transport (K y hy).toLinearEquiv)
    |>.isStrictlyPositive_neg_mul_self_metricChangeTransport (hgpos y hy) fun c d ↦ by
      rw [hsW_apply y hy, SymplecticForm.transport_apply, (K y hy).coe_symm_toLinearEquiv]
  -- In these coordinates the polar normalization is the smooth expression in `gW` and `sW`.
  refine (((contMDiffAt_const (c := Ts)).clm_comp (contMDiffAt_metricChangeTransport_mul_mul_sqrt
    hU (contMDiffAt_const.clm_comp (hgc.clm_comp contMDiffAt_const))
    (contMDiffAt_const.clm_comp (hsc.clm_comp contMDiffAt_const)) hgpos hApos)).clm_comp
      (contMDiffAt_const (c := (T : F →L[ℝ] W)))).congr_of_eventuallyEq ?_
  filter_upwards [hU] with y hy
  rw [ContinuousLinearMap.inCoordinates_eq hy hy,
    ← SymplecticForm.conjContinuousAlgEquiv_toContinuousLinearMap_polarComplexStructure _
      (K y hy) (hgW_apply y hy) (hsW_apply y hy)]
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Trivialization.continuousLinearEquivAt_symm_apply, LinearMap.coe_toContinuousLinearMap',
    Trivialization.continuousLinearEquivAt_apply,
    ContinuousLinearEquiv.conjContinuousAlgEquiv_apply,
    ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.trans_apply, Ts, K, e]

/-- **Existence of compatible complex structures on symplectic vector bundles.** A smooth vector
bundle of finite rank over a σ-compact Hausdorff manifold, with a smooth field `σ` of symplectic
forms on its fibres, carries a smooth complex structure compatible with `σ`: a continuous complex
structure `J`, smooth as a section of the endomorphism bundle, with `σ x` compatible with `J x` at
every point. It is the polar normalization of `σ` for any smooth bundle metric. -/
theorem exists_compatible_contMDiff [FiniteDimensional ℝ EB] [T2Space M] [SigmaCompactSpace M]
    [IsManifold IB ∞ M] [ContMDiffVectorBundle ∞ F V IB]
    {Ω : Π x, V x →L[ℝ] V x →L[ℝ] ℝ}
    (hΩ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) x (Ω x)))
    (σ : Π x, SymplecticForm (V x)) (hσ : ∀ x u v, Ω x u v = σ x u v) :
    ∃ J : ContinuousComplexStructure F V, (∀ x, (σ x).Compatible (J.almostComplexStructureAt x)) ∧
      ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ V x →L[ℝ] V x) x (J x)) := by
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := IB) (n := ⊤) (F := F) (E := V)
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle IB ∞ F V := Bundle.instIsContMDiffRiemannianBundle g
  have hJ := contMDiff_polarComplexStructure hΩ σ hσ
  let J : ContinuousComplexStructure F V :=
    { toFun x := LinearMap.toContinuousLinearMap (σ x).polarComplexStructure.toLinearMap
      comp_self x := ContinuousLinearMap.ext fun v ↦ by simp
      continuous := hJ.continuous }
  have hJx (x : M) : J.almostComplexStructureAt x = (σ x).polarComplexStructure :=
    AlmostComplexStructure.ext fun v ↦ by simp [J]
  exact ⟨J, fun x ↦ hJx x ▸ (σ x).compatible_polarComplexStructure, hJ⟩

end TauCeti.Bundle
