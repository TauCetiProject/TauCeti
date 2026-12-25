/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Tactic.Linarith

/-!
# Self-dual and symmetric cones

The inner product identifies the dual cone in the same space. Self-duality makes the
setwise stabilizer stable under the adjoint. See Faraut and Korányi, Chapter I.
-/

public section

noncomputable section

open scoped Pointwise
open MulAction

namespace Set

variable {V : Type*} [NormedAddCommGroup V]

section Duality

variable [InnerProductSpace ℝ V] {C : Set V}

/-- A set equal to its dual for the real inner product. The algebraic dual cone also
works in an incomplete space. -/
def IsSelfDualCone (C : Set V) : Prop :=
  (PointedCone.dual (innerₗ V) C : Set V) = C

/-- Self-duality characterizes membership by nonnegative pairings with the whole cone. -/
theorem isSelfDualCone_iff :
    IsSelfDualCone C ↔ ∀ x : V, x ∈ C ↔ ∀ y ∈ C, 0 ≤ inner ℝ x y := by
  rw [IsSelfDualCone, Set.ext_iff]
  exact forall_congr' fun x ↦ by
    rw [SetLike.mem_coe, PointedCone.mem_dual]
    simp only [innerₗ_apply_apply, real_inner_comm x]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

theorem isSelfDualCone_iff_innerDual_eq [CompleteSpace V] :
    IsSelfDualCone C ↔ (ProperCone.innerDual C : Set V) = C :=
  Iff.rfl

theorem IsSelfDualCone.isClosed (hC : IsSelfDualCone C) : IsClosed C :=
  hC ▸ PointedCone.isClosed_dual (p := innerₗ V) (s := C)
    (fun _ ↦ continuous_const.inner continuous_id)

theorem IsSelfDualCone.convex (hC : IsSelfDualCone C) : Convex ℝ C :=
  hC ▸ (PointedCone.dual (innerₗ V) C).convex

theorem IsSelfDualCone.zero_mem (hC : IsSelfDualCone C) : (0 : V) ∈ C :=
  hC ▸ (PointedCone.dual (innerₗ V) C).zero_mem

theorem IsSelfDualCone.add_mem (hC : IsSelfDualCone C) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) : x + y ∈ C := by
  rw [← (hC : (PointedCone.dual (innerₗ V) C : Set V) = C)] at hx hy ⊢
  exact (PointedCone.dual (innerₗ V) C).add_mem hx hy

theorem IsSelfDualCone.smul_mem (hC : IsSelfDualCone C) {r : ℝ} (hr : 0 ≤ r)
    {x : V} (hx : x ∈ C) : r • x ∈ C := by
  rw [← (hC : (PointedCone.dual (innerₗ V) C : Set V) = C)] at hx ⊢
  exact (PointedCone.dual (innerₗ V) C).smul_mem hr hx

theorem IsSelfDualCone.eq_zero_of_mem_of_neg_mem (hC : IsSelfDualCone C) {x : V}
    (hx : x ∈ C) (hnx : -x ∈ C) : x = 0 := by
  have h := (isSelfDualCone_iff.mp hC x).mp hx (-x) hnx
  rwa [inner_neg_right, neg_nonneg, real_inner_self_nonpos] at h

/-- A self-dual cone with nonempty interior on which the linear automorphisms
act transitively. -/
structure IsSymmetricCone (C : Set V) : Prop where
  /-- Self-duality for the given inner product. -/
  selfDual : C.IsSelfDualCone
  /-- The interior has a base point. -/
  nonempty_interior : (interior C).Nonempty
  /-- Every two interior points are related by an automorphism. -/
  transitive : ∀ x ∈ interior C, ∀ y ∈ interior C,
    ∃ g ∈ stabilizer (V →L[ℝ] V)ˣ C, (g : V →L[ℝ] V) x = y

/-- In finite dimension transitivity may equivalently be tested with linear equivalences. -/
theorem isSymmetricCone_iff_linearEquiv [FiniteDimensional ℝ V] :
    C.IsSymmetricCone ↔ C.IsSelfDualCone ∧ (interior C).Nonempty ∧
      ∀ x ∈ interior C, ∀ y ∈ interior C, ∃ g : V ≃ₗ[ℝ] V, g '' C = C ∧ g x = y := by
  let e := ContinuousLinearEquiv.unitsEquiv ℝ V
  constructor
  · intro h
    refine ⟨h.selfDual, h.nonempty_interior, fun x hx y hy ↦ ?_⟩
    obtain ⟨g, hg, hxy⟩ := h.transitive x hx y hy
    exact ⟨(e g).toLinearEquiv, mem_stabilizer_iff.mp hg, hxy⟩
  · rintro ⟨hs, hn, ht⟩
    refine ⟨hs, hn, fun x hx y hy ↦ ?_⟩
    obtain ⟨g, hg, hxy⟩ := ht x hx y hy
    exact ⟨e.symm g.toContinuousLinearEquiv, mem_stabilizer_iff.mpr hg, hxy⟩

/-- Taking the Hilbert adjoint preserves the automorphism group of a self-dual cone. -/
theorem IsSelfDualCone.star_mem_stabilizer [CompleteSpace V] (hC : IsSelfDualCone C)
    {g : (V →L[ℝ] V)ˣ} (hg : g ∈ stabilizer (V →L[ℝ] V)ˣ C) :
    star g ∈ stabilizer (V →L[ℝ] V)ˣ C := by
  have hs (u : (V →L[ℝ] V)ˣ) (hu : u ∈ stabilizer (V →L[ℝ] V)ˣ C) :
      star u • C ⊆ C := by
    refine smul_set_subset_iff.mpr fun x hx ↦ (isSelfDualCone_iff.mp hC _).mpr fun y hy ↦ ?_
    rw [Units.smul_def, Units.coe_star, ContinuousLinearMap.smul_def,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    exact (isSelfDualCone_iff.mp hC _).mp hx _
      (smul_set_subset_iff.mp (mem_stabilizer_iff.mp hu).subset hy)
  rw [mem_stabilizer_iff, Set.Subset.antisymm_iff, subset_smul_set_iff, ← star_inv]
  exact ⟨hs g hg, hs _ ((stabilizer _ C).inv_mem hg)⟩


/-- A segment in a self-dual cone has half-length at most the norm of its midpoint. -/
theorem IsSelfDualCone.norm_le_of_add_mem_of_sub_mem (hC : IsSelfDualCone C)
    {e z : V}
    (ha : e + z ∈ C) (hs : e - z ∈ C) : ‖z‖ ≤ ‖e‖ := by
  have h := (isSelfDualCone_iff.mp hC _).mp ha _ hs
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm z e,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg e]

end Duality

end Set
