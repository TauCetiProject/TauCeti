/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.AdjointBundle

/-!
# Parallel sections of the adjoint bundle

Over a preconnected base a parallel equivariant function is determined by its value
over one base point. More generally, vanishing at a point propagates through its
connected component. On a preconnected noncompact base this eliminates compactly
supported parallel parameters. The support here is measured on the base.
-/

public section

open Bundle Manifold MulOpposite Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (homeomorph proj proj_homeomorph)

noncomputable section

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [IG.Boundaryless]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

namespace IsConnectionForm

variable {ξ : adTensorialForms G P IB IG 0}

omit [T2Space G] [IG.Boundaryless] in
private theorem adjoint_apply_eq_zero_iff {b : B} (p : P b) :
    (adTensorialFormsEquivAdjointBundleForms G P IB IG 0 ξ).val b = 0 ↔
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val
        (homeomorph G P ⟨b, p⟩) 0 = 0 := by
  rw [coe_adTensorialFormsEquivAdjointBundleForms]
  have h := adjointBundleForm_apply_mfderiv (mem_adTensorialForms.mp ξ.property) p 0
  constructor
  · intro hz
    rw [hz] at h
    exact (Lie.AdjointModule.of (I := IG) (G := G)).map_eq_zero_iff.mp
      ((AssociatedBundle.mk_eq_zero_iff (G := G) p _).mp h.symm)
  · intro hz
    have h₀ := (Lie.AdjointModule.of (I := IG) (G := G)).map_eq_zero_iff.mpr hz
    have he := h.trans ((AssociatedBundle.mk_eq_zero_iff (G := G) p _).mpr h₀)
    exact ContinuousAlternatingMap.ext fun v ↦
      (congrArg _ (Subsingleton.elim v _)).trans he

/-- A parallel adjoint section that vanishes at `b` vanishes throughout its connected
component. The base itself may be disconnected. -/
theorem apply_eq_zero_of_adCovariantDeriv_eq_zero_of_mem_connectedComponent
    (hA : IsConnectionForm A) (hξ : adCovariantDeriv hβ hA ξ = 0) {b c : B}
    (hbc : b ∈ connectedComponent c)
    (hb : (adTensorialFormsEquivAdjointBundleForms G P IB IG 0 ξ).val b = 0) :
    (adTensorialFormsEquivAdjointBundleForms G P IB IG 0 ξ).val c = 0 := by
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P b
  obtain ⟨q⟩ := nonempty_fiber_of_nonempty G P c
  obtain ⟨γ, hγ, h₀, h₁⟩ :=
    isPreconnected_connectedComponent.exists_contMDiff_curve (I := IB) (n := 2)
      hbc mem_connectedComponent
  let x := homeomorph G P ⟨b, p⟩
  have hx : proj G P x = γ 0 := (proj_homeomorph G b p).trans (h₀ 0 le_rfl).symm
  have he : proj G P (horizontalLift A γ 0 x 1) = proj G P (homeomorph G P ⟨c, q⟩) :=
    ((hA.proj_horizontalLift hγ hx 1).trans (h₁ 1 le_rfl)).trans (proj_homeomorph G c q).symm
  obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq he
  have hd := (mem_ker_adCovariantDeriv_iff hβ hA).mp hξ
  have ht := mem_adTensorialForms.mp ξ.property
  apply (adjoint_apply_eq_zero_iff q).mpr
  rw [← hg, ht.apply_op_smul_zero, hA.apply_horizontalLift_of_gaugeCovariantDeriv_eq_zero hd hγ hx,
    (adjoint_apply_eq_zero_iff p).mp hb]
  exact map_zero _

variable [PreconnectedSpace B]

/-- Over a preconnected base, a parallel adjoint section vanishing at one point is zero. -/
theorem eq_zero_of_adCovariantDeriv_eq_zero_of_apply_eq_zero (hA : IsConnectionForm A)
    (hξ : adCovariantDeriv hβ hA ξ = 0) {b : B}
    (hb : (adTensorialFormsEquivAdjointBundleForms G P IB IG 0 ξ).val b = 0) :
    ξ = 0 := by
  apply (adTensorialFormsEquivAdjointBundleForms G P IB IG 0).map_eq_zero_iff.mp
  refine Subtype.ext (funext fun c ↦ ?_)
  exact hA.apply_eq_zero_of_adCovariantDeriv_eq_zero_of_mem_connectedComponent hβ hξ
    (b := b) (c := c) (by simp [PreconnectedSpace.connectedComponent_eq_univ]) hb

/-- A compactly supported infinitesimal stabilizer vanishes on a preconnected noncompact
base, without any compactness assumption on the structure group. -/
theorem eq_zero_of_adCovariantDeriv_eq_zero_of_isCompact_tsupport [NoncompactSpace B]
    (hA : IsConnectionForm A) (hξ : adCovariantDeriv hβ hA ξ = 0)
    (hc : IsCompact
      (adTensorialFormsEquivAdjointBundleForms G P IB IG 0 ξ).toContMDiffSection.tsupport) :
    ξ = 0 := by
  obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem _).mp hc.ne_univ
  apply hA.eq_zero_of_adCovariantDeriv_eq_zero_of_apply_eq_zero hβ hξ (b := b)
  rw [← SmoothBundleForm.toContMDiffSection_apply]
  exact ContMDiffSection.eq_zero_of_notMem_tsupport _ hb

end IsConnectionForm

end TauCeti.PrincipalBundle
