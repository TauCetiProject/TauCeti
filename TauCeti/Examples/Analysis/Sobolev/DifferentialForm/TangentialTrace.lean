/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.TangentialTrace
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Planar
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry

/-!
# Tangential trace on the unit square

The vertical coordinate form is tangential along the left edge and normal along the bottom
edge. This gives two different traces of the same constant one-form on a Lipschitz boundary.
-/

public section

open Filter MeasureTheory Module Set
open scoped RealInnerProductSpace Topology

namespace TauCeti.Examples

/-- The trace of `dx₂` is `dx₂` on the open left edge and zero on the open bottom edge,
up to sets of length zero. -/
theorem tangentialTrace_openUnitSquare :
    let dy := Covector.ofVector (WithLp 2 (ℝ × ℝ)) (WithLp.toLp 2 (0, 1))
    ∀ᵐ x ∂μHE[1],
      (x.fst = 0 → x.snd ∈ Ioo 0 1 → openUnitSquare.tangentialTrace (fun _ ↦ dy) x = dy) ∧
      (x.snd = 0 → x.fst ∈ Ioo 0 1 → openUnitSquare.tangentialTrace (fun _ ↦ dy) x = 0) := by
  have hΩ := isLipschitzDomainWith_openUnitSquare.isLipschitzDomain
  have hred := (hΩ.frontier_inter_ae_eq_reducedBoundary (μ := volume) ⊤).mem_iff
  rw [← (LinearIsometryEquiv.refl ℝ (WithLp 2 (ℝ × ℝ))).finrank_snd, finrank_self] at hred
  filter_upwards [hred] with x hx
  have hf : Continuous fun y : WithLp 2 (ℝ × ℝ) ↦ y.fst := by fun_prop
  have hs : Continuous fun y : WithLp 2 (ℝ × ℝ) ↦ y.snd := by fun_prop
  constructor
  · intro h₁ h₂
    have hν : outerNormal volume ⊤ openUnitSquare x = WithLp.toLp 2 (-1, 0) := by
      refine outerNormal_eq_of_eventually_mem_iff_inner_sub_lt
        (by simp)
        (hx.mp ⟨mem_frontier_openUnitSquare_of_fst_eq_zero h₁ (Ioo_subset_Icc_self h₂),
          mem_univ x⟩) ?_
      filter_upwards [hf.continuousAt.eventually (gt_mem_nhds (h₁.trans_lt zero_lt_one)),
        hs.continuousAt.eventually (isOpen_Ioo.mem_nhds h₂)] with y hy hy'
      simp [mem_openUnitSquare, hy', mem_Ioo, hy, WithLp.prod_inner_apply, h₁]
    rw [Set.tangentialTrace_ofVector, hν, Submodule.starProjection_eq_self_iff.mpr]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [WithLp.prod_inner_apply]
  · intro h₂ h₁
    have hν : outerNormal volume ⊤ openUnitSquare x = WithLp.toLp 2 (0, -1) := by
      refine outerNormal_eq_of_eventually_mem_iff_inner_sub_lt
        (by simp)
        (hx.mp ⟨mem_frontier_openUnitSquare.mpr
          (.inl ⟨Ioo_subset_Icc_self h₁, .inl h₂⟩), mem_univ x⟩) ?_
      filter_upwards [hs.continuousAt.eventually (gt_mem_nhds (h₂.trans_lt zero_lt_one)),
        hf.continuousAt.eventually (isOpen_Ioo.mem_nhds h₁)] with y hy hy'
      simp [mem_openUnitSquare, hy', mem_Ioo, hy, WithLp.prod_inner_apply, h₂]
    rw [Set.tangentialTrace_ofVector, hν, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ (by simp)]
    simp [-Covector.ofVector_apply, WithLp.prod_inner_apply, ← WithLp.toLp_neg]

end TauCeti.Examples
