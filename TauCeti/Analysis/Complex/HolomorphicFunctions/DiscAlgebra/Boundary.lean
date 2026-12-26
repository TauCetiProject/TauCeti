/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.DiscAlgebra
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Analysis.Complex.AbsMax

/-!
# The disc algebra on the boundary circle

By the maximum modulus principle, restricting the elements of the disc algebra `A(closedBall c R)`
to the circle `sphere c R` is isometric. The disc algebra is therefore a closed subalgebra of the
C⋆-algebra `C(sphere c R)`. For `0 < R` this subalgebra is not self-adjoint: it contains `z`, but
not its complex conjugate.

## Main declarations

* `TauCeti.DiscAlgebra.boundary`: restriction to the circle, with
  `TauCeti.DiscAlgebra.norm_boundary`.
* `TauCeti.boundaryDiscAlgebra`: the disc algebra as a subalgebra of `C(sphere c R)`, with
  `TauCeti.isClosed_boundaryDiscAlgebra`.
* `TauCeti.star_boundary_coord_notMem`, `TauCeti.not_isSelfAdjoint_boundaryDiscAlgebra`: it is not
  self-adjoint for `0 < R`.
-/

public section

namespace TauCeti

open Metric Set

variable {c : ℂ} {R : ℝ}

namespace DiscAlgebra

variable (c R) in
/-- Restriction of the elements of the disc algebra to the circle `sphere c R`. -/
noncomputable def boundary : discAlgebra c R →ₐ[ℂ] C(sphere c R, ℂ) :=
  (ContinuousMap.compRightAlgHom ℂ ℂ (ContinuousMap.inclusion sphere_subset_closedBall)).comp
    (discAlgebra c R).val

@[simp]
theorem boundary_apply (f : discAlgebra c R) (z : sphere c R) :
    boundary c R f z = (f : C(closedBall c R, ℂ)) ⟨z, sphere_subset_closedBall z.property⟩ :=
  (rfl)

/-- **Maximum modulus principle for the disc algebra**: the norm of an element is the supremum of
its absolute value on the circle. -/
@[simp]
theorem norm_boundary (f : discAlgebra c R) : ‖boundary c R f‖ = ‖f‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun z ↦ ?_)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun z ↦ ?_)
  · exact ContinuousMap.norm_coe_le_norm (f : C(closedBall c R, ℂ)) _
  have hb {w : ℂ} (hw : w ∈ sphere c R) : ‖extend f w‖ ≤ ‖boundary c R f‖ := by
    rw [extend_apply f ⟨w, sphere_subset_closedBall hw⟩]
    exact ContinuousMap.norm_coe_le_norm (boundary c R f) ⟨w, hw⟩
  refine (congrArg _ (extend_apply f z).symm).trans_le ?_
  rcases (mem_closedBall.1 z.property).eq_or_lt with hz | hz
  · exact hb hz
  · have hR : R ≠ 0 := (dist_nonneg.trans_lt hz).ne'
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨differentiableOn_extend f, ?_⟩ (fun w hw ↦ hb (frontier_ball c hR ▸ hw))
      (subset_closure (mem_ball.2 hz))
    exact (continuousOn_extend f).mono closure_ball_subset_closedBall

variable (c R) in
theorem isometry_boundary : Isometry (boundary c R) :=
  AddMonoidHomClass.isometry_of_norm _ norm_boundary

end DiscAlgebra

open DiscAlgebra

variable (c R) in
/-- The disc algebra as a subalgebra of `C(sphere c R)`: the functions on the circle that extend to
continuous functions on the closed disc, holomorphic on the open disc. -/
noncomputable def boundaryDiscAlgebra : Subalgebra ℂ C(sphere c R, ℂ) :=
  (boundary c R).range

@[simp]
theorem mem_boundaryDiscAlgebra {g : C(sphere c R, ℂ)} :
    g ∈ boundaryDiscAlgebra c R ↔ ∃ f, boundary c R f = g :=
  (Iff.rfl)

variable (c R) in
/-- The disc algebra is closed in the C⋆-algebra `C(sphere c R)`. -/
theorem isClosed_boundaryDiscAlgebra : IsClosed (boundaryDiscAlgebra c R : Set C(sphere c R, ℂ)) :=
  (isometry_boundary c R).isClosedEmbedding.isClosed_range

/-- The complex conjugate of the coordinate function on the circle does not extend to an element of
the disc algebra. -/
theorem star_boundary_coord_notMem (hR : 0 < R) :
    star (boundary c R (coord c R)) ∉ boundaryDiscAlgebra c R := by
  rintro ⟨f, hf⟩
  -- If `f = conj z` on the circle, then `(z - c) (f - conj c) - R²` vanishes there, so everywhere.
  let g : discAlgebra c R := (coord c R - algebraMap ℂ _ c) * (f - algebraMap ℂ _ (star c)) -
    algebraMap ℂ _ ((R : ℂ) ^ 2)
  have hg : g = 0 := (isometry_boundary c R).injective <| by
    ext z
    have hz : (z - c) * star (z - c : ℂ) = (R : ℂ) ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        mem_sphere_iff_norm.1 z.property]
      norm_cast
    have hfz : boundary c R f z = star (z : ℂ) := by simpa using congr($hf z)
    rw [map_zero, zero_apply, ← sub_eq_zero.2 hz, star_sub, ← hfz]
    simp [g]
  have h0 := congr(($hg : C(closedBall c R, ℂ)) ⟨c, mem_closedBall_self hR.le⟩)
  simp [g, hR.ne'] at h0

/-- The disc algebra is not a self-adjoint subalgebra of `C(sphere c R)`: its conjugate is a
different subspace. -/
theorem not_isSelfAdjoint_boundaryDiscAlgebra (hR : 0 < R) :
    ¬ IsSelfAdjoint (boundaryDiscAlgebra c R) := fun h ↦ by
  refine star_boundary_coord_notMem (c := c) hR ?_
  rw [← Subalgebra.mem_star_iff, h.star_eq]
  exact ⟨coord c R, rfl⟩

end TauCeti
