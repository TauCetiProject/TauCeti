/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Contact.Legendrian.Mostly
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Lagrangian.Mostly
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LagrangianEmbedding
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Checks: mostly Lagrangian and mostly Legendrian subsets

* The union of the two coordinate axes of `ℂ` is mostly Lagrangian: off the origin it is a
  Lagrangian submanifold, and the origin is a point.
* A closed disc of positive radius in `ℂ` is not mostly Lagrangian: its interior is two-dimensional.
* In the cotangent bundle of a manifold, the union of the zero section and one fibre is mostly
  Lagrangian.
* On a contact manifold of dimension one, such as the line, a mostly Legendrian subset is closed
  and discrete, so `{0} ∪ {1 / (k + 1) | k : ℕ}` is closed but not mostly Legendrian.

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), Definition 1.7 and Example 1.9.
-/

public noncomputable section

open Bundle Filter Manifold Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Examples.MostlyLagrangian

/-! ### Subsets of the complex plane -/

section Plane

variable {σ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ} (hσ : σ.IsNondegenerate)

/-- A real line through the origin of `ℂ` is mostly Lagrangian. -/
theorem isMostlyLagrangian_range_smul {v : ℂ} (hv : v ≠ 0) :
    hσ.IsMostlyLagrangian (range fun t : ℝ ↦ t • v) := by
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hL : Function.Injective L := smul_left_injective ℝ hv
  exact (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_of_finrank_eq_one
    (L.isSmoothEmbedding_of_injective hL) (finrank_self ℝ)
    Complex.finrank_real_complex).isMostlyLagrangian_range (LinearMap.isClosedEmbedding_of_injective
      (f := L.toLinearMap) (LinearMap.ker_eq_bot.2 hL)).isClosed_range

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
      exact ⟨q, by rw [Subsingleton.elim p 0]; rfl⟩
  -- The zero section meets the fibre in one point.
  refine (hzero.isMostlyLagrangian_range hclosed).union
    (hfiber.isMostlyLagrangian_range hclosed')
    (((countable_singleton (zeroSection (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q)).mono ?_).isLowerDimensional ?_)
  · rintro _ ⟨⟨x, rfl⟩, p, hp⟩
    obtain rfl : q = x := congrArg TotalSpace.proj hp
    rfl
  · have := finrank_pos (R := ℝ) (M := E)
    rw [finrank_prod, ContinuousLinearMap.dual_finrank_eq]
    omega

end Cotangent

/-! ### Subsets of a contact line -/

/-- **A convergent sequence with its limit is not mostly Legendrian on a line.** The set
`{0} ∪ {1 / (k + 1) | k : ℕ}` is closed, but it is not discrete at `0`. -/
theorem not_isMostlyLegendrian_insert_zero_range
    (D : Π x : ℝ, Submodule ℝ (TangentSpace 𝓘(ℝ) x)) :
    ¬ IsMostlyLegendrian D (insert 0 (range fun k : ℕ ↦ 1 / ((k : ℝ) + 1))) := by
  rw [isMostlyLegendrian_iff_of_finrank_eq_one (finrank_self ℝ)]
  rintro ⟨-, h⟩
  obtain ⟨U, hU, hUA⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 h 0 (mem_insert _ _)
  have h0 : (0 : ℝ) ∈ U := (hUA.superset (mem_singleton 0)).1
  obtain ⟨k, hk⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_mem
    (hU.mem_nhds h0)).exists
  exact (Nat.one_div_pos_of_nat (α := ℝ) (n := k)).ne'
    (hUA.subset ⟨hk, mem_insert_of_mem _ (mem_range_self k)⟩)

end TauCeti.Examples.MostlyLagrangian
