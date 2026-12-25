/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Submersion.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.ConstantDirection
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Vertical derivatives of pullbacks through submersions

The differential of an arbitrary vector-valued pullback through a submersion `π` vanishes
on the kernel of `dπ`, including at boundary points. No differentiability of the base function
is required. In symplectic geometry this gives verticality of the Hamiltonian vector field of
a pullback wherever that kernel is coisotropic.
-/

public section

open Manifold
open scoped Manifold

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {M H B H' : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace B] [ChartedSpace H' B]

/-- For a submersion, the differential of an arbitrary pullback annihilates vertical
vectors, including at boundary points. -/
theorem Manifold.IsSubmersionAt.mvfderiv_comp_eq_zero {π : M → B} {x : M}
    (h : IsSubmersionAt I J 1 π x) (g : B → G) {v : TangentSpace I x}
    (hv : mfderiv I J π x v = 0) :
    mvfderiv I (g ∘ π) x v = 0 := by
  by_cases hg : MDifferentiableAt I 𝓘(ℝ, G) (g ∘ π) x
  · -- Compare segments in the convex model range of a submersion chart.
    let a := h.isSubmersionAtOfComplement_complement
    let e := a.domChart.extend I
    have hx : x ∈ e.source := by
      rw [show e.source = a.domChart.source from a.domChart.extend_source]
      exact a.mem_domChart_source
    have hd := mdifferentiableWithinAt_extend_symm a.domChart_mem_maximalAtlas (e.map_source hx)
    have hg' : MDifferentiableAt I 𝓘(ℝ, G) (g ∘ π) (e.symm (e x)) := by rwa [e.left_inv hx]
    have hw := hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp
      (hg'.hasMFDerivAt.comp_hasMFDerivWithinAt _ hd.hasMFDerivWithinAt)
    let w := mvfderiv I e x v
    have hwv : w = NormedSpace.fromTangentSpace (e x) (mfderiv I 𝓘(ℝ, E) e x v) :=
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply e x v
    rw [NormedSpace.fromTangentSpace_apply] at hwv
    have hp : a.projection w = 0 := by
      rw [a.projection_apply, hwv]
      exact (a.mfderiv_eq_zero_iff one_ne_zero a.mem_domChart_source v).mp hv
    have he (y) (hy : y ∈ e.target) (z) (hz : z ∈ e.target) (he : a.projection y = a.projection z) :
        (g ∘ π ∘ e.symm) y = (g ∘ π ∘ e.symm) z := by
      apply congrArg g
      apply (a.apply_eq_iff_equiv_fst_eq
        (by simpa only [e, OpenPartialHomeomorph.extend_source] using e.map_target hy)
        (by simpa only [e, OpenPartialHomeomorph.extend_source] using e.map_target hz)).mpr
      rwa [e.right_inv hy, e.right_inv hz, ← a.projection_apply, ← a.projection_apply]
    have hr := hw.apply_eq_zero_of_add_smul_eq (v := w)
      (I.convex_range.starConvex (a.domChart.extend_target_subset_range (e.map_source hx)))
      I.nonempty_interior (a.domChart.extend_target_mem_nhdsWithin a.mem_domChart_source)
      (fun y hy r hr ↦ he _ hr _ hy (by rw [map_add, map_smul, hp, smul_zero, add_zero]))
    have hid := DFunLike.congr_fun
      (mfderivWithin_extend_symm_comp_mfderiv_extend' a.domChart_mem_maximalAtlas
        a.mem_domChart_source) v
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
    rw [hwv] at hr
    have hbase := DFunLike.congr_fun (mfderiv_congr_point (I := I) (I' := 𝓘(ℝ, G))
      (f := g ∘ π) (e.left_inv hx).symm) v
    exact hbase.trans ((congrArg (mfderiv I 𝓘(ℝ, G) (g ∘ π) (e.symm (e x))) hid.symm).trans hr)
  · simp [mvfderiv_zero_of_not_mdifferentiableAt hg]
