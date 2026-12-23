/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Lagrangian.Mostly
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LagrangianEmbedding
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Checks: mostly Lagrangian subsets

* The union of the two coordinate axes of `ℂ` is mostly Lagrangian: off the origin it is a
  Lagrangian submanifold, and the origin is a point.
* A closed disc of positive radius in `ℂ` is not mostly Lagrangian: its interior is two-dimensional.
* In the cotangent bundle of a finite-dimensional manifold whose model has no boundary, the union of
  the zero section and one fibre is mostly Lagrangian.

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), Definition 1.7 and Example 1.9.
-/

public noncomputable section

open Bundle Manifold Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Examples.MostlyLagrangian

/-! ### Subsets of the complex plane -/

section Plane

variable {σ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ} (hσ : σ.IsNondegenerate)

/-- A real line through the origin of `ℂ` is mostly Lagrangian. -/
theorem isMostlyLagrangian_range_smul {v : ℂ} (hv : v ≠ 0) :
    hσ.IsMostlyLagrangian (range fun t : ℝ ↦ t • v) := by
  have hL : ⇑(ContinuousLinearMap.toSpanSingleton ℝ v) = fun t : ℝ ↦ t • v :=
    funext (ContinuousLinearMap.toSpanSingleton_apply ℝ v)
  have hf := (ContinuousLinearMap.toSpanSingleton ℝ v).isSmoothEmbedding_of_injective (n := ∞)
    (hL ▸ smul_left_injective ℝ hv)
  rw [hL] at hf
  exact (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_of_finrank_eq_one hf (finrank_self ℝ)
    Complex.finrank_real_complex).isMostlyLagrangian_range
      (isClosedEmbedding_smul_left hv).isClosed_range

/-- **The union of the two axes of `ℂ` is mostly Lagrangian**, although it is not a submanifold at
the origin. -/
theorem isMostlyLagrangian_axes : hσ.IsMostlyLagrangian {z : ℂ | z.im = 0 ∨ z.re = 0} := by
  have h : {z : ℂ | z.im = 0 ∨ z.re = 0} =
      range (fun t : ℝ ↦ t • (1 : ℂ)) ∪ range (fun t : ℝ ↦ t • Complex.I) := by
    ext z
    simp [Complex.ext_iff, eq_comm]
  rw [h]
  refine (isMostlyLagrangian_range_smul hσ one_ne_zero).union
    (isMostlyLagrangian_range_smul hσ Complex.I_ne_zero)
    (((countable_singleton (0 : ℂ)).mono ?_).isLowerDimensional
      (by rw [Complex.finrank_real_complex]; norm_num))
  rintro _ ⟨⟨s, rfl⟩, t, ht⟩
  have hs : s = 0 ∧ t = 0 := by simpa [Complex.ext_iff, eq_comm] using ht
  simp [hs.1]

/-- **A closed disc is not mostly Lagrangian**: it has nonempty interior. -/
theorem not_isMostlyLagrangian_closedBall (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ¬ hσ.IsMostlyLagrangian (Metric.closedBall c r) := by
  intro h
  have hint := h.interior_eq_empty (by rw [Complex.finrank_real_complex]; norm_num)
  rw [interior_closedBall c hr.ne'] at hint
  exact (Metric.nonempty_ball.2 hr).ne_empty hint

end Plane

/-! ### The zero section and a fibre of a cotangent bundle -/

section Cotangent

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The union of the zero section and a fibre of a cotangent bundle is mostly Lagrangian.** -/
theorem isMostlyLagrangian_zeroSection_union_fiber (q : M) :
    (CotangentBundle.isSymplectic_symplecticForm
      (I := I) (M := M)).isNondegenerate.IsMostlyLagrangian
      (range (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) ∪
        range fun p : E →L[ℝ] ℝ ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) q p : CotangentBundle I M)) := by
  have hzero := CotangentBundle.isLagrangianEmbedding_zeroSection (I := I) (M := M)
  have hclosed :
      IsClosed (range (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))) := by
    rw [← isOpen_compl_iff, ← zeroSectionCompl_eq_compl_range]
    exact isOpen_zeroSectionCompl _ _
  have : T1Space M := I.t1Space M
  have hfiber := CotangentBundle.isLagrangianEmbedding_fiber (I := I) q
  have hclosed' := (FiberBundle.totalSpaceMk_isClosedEmbedding (F := E →L[ℝ] ℝ)
    (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q).isClosed_range
  obtain hE | hE := subsingleton_or_nontrivial E
  · -- Over a manifold of dimension zero the fibre is a point of the zero section.
    rw [union_eq_self_of_subset_right]
    · exact hzero.isMostlyLagrangian_range hclosed
    · rintro _ ⟨p, rfl⟩
      exact ⟨q, by
        rw [Subsingleton.elim p 0]
        exact TotalSpace.ext (zeroSection_proj _ _ q) (heq_of_eq (zeroSection_snd _ _ q))⟩
  -- The zero section meets the fibre in one point.
  refine (hzero.isMostlyLagrangian_range hclosed).union
    (hfiber.isMostlyLagrangian_range hclosed')
    (((countable_singleton (zeroSection (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q)).mono ?_).isLowerDimensional ?_)
  · rintro _ ⟨⟨x, rfl⟩, p, hp⟩
    obtain rfl : q = x := (congrArg TotalSpace.proj hp).trans (zeroSection_proj _ _ x)
    exact mem_singleton _
  · have := finrank_pos (R := ℝ) (M := E)
    rw [finrank_prod, ContinuousLinearMap.dual_finrank_eq]
    omega

end Cotangent

end TauCeti.Examples.MostlyLagrangian
