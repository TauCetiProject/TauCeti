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

For a connection form on a principal bundle, parallel equivariant functions are determined
by their value over one base point. On a preconnected noncompact base this eliminates
compactly supported parallel parameters. The support here is measured on the base.
-/

public section

open Bundle Manifold MulOpposite Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (homeomorph)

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

variable [PreconnectedSpace B] {ξ : adTensorialForms G P IB IG 0}

/-- Over a preconnected base, a parallel adjoint section vanishing at one point is zero. -/
theorem eq_zero_of_adCovariantDeriv_eq_zero_of_apply_eq_zero (hA : IsConnectionForm A)
    (hξ : adCovariantDeriv hβ hA ξ = 0) {b : B}
    (hb : (adTensorialFormsEquivAdjointBundleForms G P IB IG 0 ξ).val b = 0) :
    ξ = 0 := by
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P b
  refine Subtype.ext (hA.eq_zero_of_gaugeCovariantDeriv_eq_zero_of_apply_eq_zero
    (mem_adTensorialForms.mp ξ.property) ((mem_ker_adCovariantDeriv_iff hβ hA).mp hξ)
    (x₀ := homeomorph G P ⟨b, p⟩) ?_)
  rw [coe_adTensorialFormsEquivAdjointBundleForms] at hb
  have h := adjointBundleForm_apply_mfderiv (mem_adTensorialForms.mp ξ.property) p 0
  rw [hb] at h
  -- Here the projection of ⟨b, p⟩ reduces to b. The zero alternating map on that
  -- fibre evaluates to the zero vector by definition, even on the empty tuple.
  exact (Lie.AdjointModule.of (I := IG) (G := G)).map_eq_zero_iff.mp
    ((AssociatedBundle.mk_eq_zero_iff (G := G) p _).mp h.symm)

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
