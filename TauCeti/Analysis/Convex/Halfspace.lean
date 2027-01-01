/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.AffineSpace.Ordered

/-!
# Affine half-space cuts of convex sets

A nonempty cut of a closed convex set by continuous strict affine inequalities
has closure equal to the corresponding weak cut. The inequalities may form an
infinite family. This computes closures of locally closed polyhedra. The coordinate half-space
`Σ_i s_i < c` of `β^ι` is convex (`convex_setOf_sum_lt`), and so are the set of weights under which
one weighted sum exceeds another by at most `c` (`convex_setOf_sum_mul_le_sum_mul_add`) and the
solution set of a system `A *ᵥ x ≤ b`, `E *ᵥ x = d` (`Matrix.convex_setOf_mulVec_le_and_mulVec_eq`).

A weak affine half-space cut that contains a strictly feasible point of a convex set retains the
affine span of the set (`AffineMap.affineSpan_inter_le_eq`), without any topological or continuity
assumption.

In a convex set, the segment from a point strictly above `c` to a point strictly below `c` for
an affine functional meets the set's slice at level `c` in an interior point
(`Convex.exists_lineMap_mem_inter_hyperplane`).

Adapted from `Mei/Analysis/Convex/Halfspace.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commits
`a79c57178cc83666fc244ca6e6eeaa722e9b8bc7` and
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0, original copyright 2026 Mei contributors,
original author Codex).
-/

public section

open Set AffineSubspace

/-- A nonempty cut of a closed convex set by strict continuous affine inequalities has
as closure the cut by the weakened inequalities. Nonemptiness is essential: in `ℝ`, the
cut of `{x | x ≤ 0}` by `-x < 0` is empty, while the weak cut is `{0}`. -/
theorem Convex.closure_inter_setOf_forall_neg {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {P : Set V}
    (hP : Convex ℝ P) (hPc : IsClosed P) (g : ι → V →ᴬ[ℝ] ℝ)
    (hne : (P ∩ {x | ∀ k, g k x < 0}).Nonempty) :
    closure (P ∩ {x | ∀ k, g k x < 0}) = P ∩ {x | ∀ k, g k x ≤ 0} := by
  have hclosed : IsClosed (P ∩ {x | ∀ k, g k x ≤ 0}) := by
    rw [Set.ofPred_forall]
    exact hPc.inter (isClosed_iInter fun k => isClosed_Iic.preimage (g k).continuous)
  apply Subset.antisymm
  · exact closure_minimal (inter_subset_inter_right _ fun x hx k => (hx k).le) hclosed
  · obtain ⟨p, hpP, hpg⟩ := hne
    rintro x ⟨hxP, hxg⟩
    have hs : openSegment ℝ x p ⊆ P ∩ {x | ∀ k, g k x < 0} := by
      rintro y ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨hP hxP hpP ha.le hb.le hab, fun k => ?_⟩
      have he : g k (a • x + b • p) = a * g k x + b * g k p :=
        Convex.combo_affine_apply (f := (g k).toAffineMap) hab
      rw [he]
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha.le (hxg k))
        (mul_neg_of_pos_of_neg hb (hpg k))
    exact closure_mono hs (segment_subset_closure_openSegment (left_mem_segment ℝ x p))

/-- The coordinate half-space `Σ_i s_i < c` of `β^ι` is convex. -/
theorem convex_setOf_sum_lt {𝕜 β ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid β]
    [PartialOrder β] [IsOrderedCancelAddMonoid β] [Module 𝕜 β] [PosSMulStrictMono 𝕜 β]
    [Fintype ι] (c : β) : Convex 𝕜 {s : ι → β | ∑ i, s i < c} :=
  convex_halfSpace_lt ⟨fun a b ↦ by simp [Finset.sum_add_distrib],
    fun a s ↦ by simp [Finset.smul_sum]⟩ c

/-- The weights `x` for which the weighted sum of `v` exceeds that of `w` by at most `c` form a
convex set. -/
theorem convex_setOf_sum_mul_le_sum_mul_add {𝕜 ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [Fintype ι] (v w : ι → 𝕜) (c : 𝕜) :
    Convex 𝕜 {x : ι → 𝕜 | ∑ i, x i * v i ≤ ∑ i, x i * w i + c} := by
  intro x hx y hy a b ha hb hab
  have h := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  rw [mul_add, mul_add, add_add_add_comm, ← add_mul, hab, one_mul] at h
  simpa only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum] using h

open Matrix in
/-- The solution set of a system `A *ᵥ x ≤ b`, `E *ᵥ x = d` of linear inequalities and equations is
convex. -/
theorem Matrix.convex_setOf_mulVec_le_and_mulVec_eq {𝕜 ι I J : Type*} [CommSemiring 𝕜]
    [PartialOrder 𝕜] [IsOrderedRing 𝕜] [Fintype ι] (A : Matrix I ι 𝕜) (b : I → 𝕜)
    (E : Matrix J ι 𝕜) (d : J → 𝕜) : Convex 𝕜 {x | A *ᵥ x ≤ b ∧ E *ᵥ x = d} :=
  ((convex_Iic b).linear_preimage A.mulVecLin).inter
    ((convex_singleton d).linear_preimage E.mulVecLin)

namespace AffineMap

/-- A weak affine half-space cut containing a strictly feasible point of a convex set preserves
its affine span. No topology or continuity of the affine functional is needed. -/
theorem affineSpan_inter_le_eq {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (g : V →ᵃ[𝕜] 𝕜) {P : Set V} (hP : Convex 𝕜 P)
    (hg : ∃ x ∈ P, g x < 0) :
    affineSpan 𝕜 (P ∩ {x | g x ≤ 0}) = affineSpan 𝕜 P := by
  obtain ⟨x, hx, hgx⟩ := hg
  apply le_antisymm (affineSpan_mono 𝕜 inter_subset_left)
  apply affineSpan_le.mpr
  intro y hy
  let A := affineSpan 𝕜 (P ∩ {z | g z ≤ 0})
  have hxA : x ∈ A := subset_affineSpan 𝕜 _ ⟨hx, hgx.le⟩
  by_cases hgy : g y ≤ 0
  · exact subset_affineSpan 𝕜 _ ⟨hy, hgy⟩
  · obtain ⟨t, ht, hgt⟩ := g.exists_lineMap_eq_of_lt hgx (lt_of_not_ge hgy)
    have hty : lineMap x y t ∈ A :=
      subset_affineSpan 𝕜 _ ⟨hP.lineMap_mem hx hy ⟨ht.1.le, ht.2.le⟩, hgt.le⟩
    simpa [AffineMap.lineMap_lineMap_right, ht.1.ne'] using AffineMap.lineMap_mem t⁻¹ hxA hty

end AffineMap

namespace Convex

/-- In a convex set `S`, the segment from a point where an affine functional is strictly above
`c` to a point where it is strictly below `c` meets `S ∩ {z | f z = c}` at an interior
parameter. -/
theorem exists_lineMap_mem_inter_hyperplane {k V : Type*} [Field k] [LinearOrder k]
    [IsStrictOrderedRing k] [AddCommGroup V] [Module k V] {S : Set V} (hS : Convex k S)
    (f : V →ᵃ[k] k) {x y : V} {c : k} (hx : x ∈ S) (hy : y ∈ S) (hfx : c < f x)
    (hfy : f y < c) :
    ∃ t ∈ Ioo (0 : k) 1, AffineMap.lineMap x y t ∈ S ∩ {z | f z = c} := by
  obtain ⟨t, ht, hft⟩ := f.exists_lineMap_eq_of_gt hfx hfy
  exact ⟨t, ht, hS.lineMap_mem hx hy ⟨ht.1.le, ht.2.le⟩, hft⟩

end Convex
