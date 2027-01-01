/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Ray
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Topology.Algebra.Module.HalfLine
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.NormedSpace

/-!
# Crossing lines and half-lines as singular sets

In a real normed space, the union of finitely many half-lines from `0` in pairwise different
directions, two of them linearly independent, is for `r ≥ 1` a `C^r` curve near each of its points
other than `0`, and is not one near `0`. The same holds for the union of two different lines through
`0`, which consists of four such half-lines.

## Main results

* `TauCeti.singularLocus_iUnion_halfLine`: finitely many half-lines from `0` in pairwise different
  directions, two of them linearly independent, are singular exactly at `0`.
* `TauCeti.isEmbeddedSubmanifoldAt_span_singleton_union_span_singleton`: the union of two lines
  through `0` is a `C^r` curve near each of its points other than `0`, for every class `r`.
* `TauCeti.singularLocus_span_singleton_union_span_singleton`: two crossing lines are
  singular exactly at the crossing point.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ∞ω} {A C : Set E} {a b u x : E}

/-- A set that agrees with the line `ℝu` off a closed set `C` is a curve near the points of the line
outside `C`. -/
private theorem isEmbeddedSubmanifoldAt_of_forall_notMem (hu : u ≠ 0) (hC : IsClosed C)
    (hA : ∀ y ∉ C, y ∈ A ↔ y ∈ ℝ ∙ u) (hx : x ∈ ℝ ∙ u) (hxC : x ∉ C) :
    IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r 1 A x :=
  (isEmbeddedSubmanifoldAt_span_singleton hu r hx).congr <|
    mem_of_superset (hC.isOpen_compl.mem_nhds hxC) fun y hy ↦ (hA y hy).symm

/-- **Finitely many half-lines** from `0` in pairwise different directions, two of them linearly
independent, form a set that is singular exactly at `0`. -/
theorem singularLocus_iUnion_halfLine {ι : Type*} [Finite ι] {u : ι → E} (hr : 1 ≤ r)
    (hray : Pairwise fun i j ↦ ¬ SameRay ℝ (u i) (u j)) {i j : ι}
    (hij : LinearIndependent ℝ ![u i, u j]) :
    singularLocus 𝓘(ℝ, E) r 1 (⋃ i, halfLine 0 (u i)) = {0} := by
  have hne : i ≠ j := by
    rintro rfl
    exact zero_ne_one (hij.injective (a₁ := 0) (a₂ := 1) rfl)
  -- Every vector is on the same ray as `0`, so none of the directions vanishes.
  have hu (l : ι) : u l ≠ 0 := fun hl ↦ by
    have : Nontrivial ι := ⟨i, j, hne⟩
    obtain ⟨m, hm⟩ := exists_ne l
    exact hray hm (hl ▸ SameRay.zero_right (u m))
  have h0 : (0 : E) ∈ ⋃ i, halfLine 0 (u i) := mem_iUnion.2 ⟨i, left_mem_halfLine 0 (u i)⟩
  have hev (l : ι) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 + t • u l ∈ ⋃ i, halfLine 0 (u i) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mem_iUnion.2 ⟨l, add_smul_mem_halfLine 0 (u l) (mem_Ioi.1 ht).le⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 (mem_singularLocus.2
    ⟨h0, not_isEmbeddedSubmanifoldAt_of_linearIndependent hr h0 hij (hev i) (hev j)⟩))
  obtain ⟨hxA, hxr⟩ := mem_singularLocus.1 hx
  by_contra hx0
  obtain ⟨m, hm⟩ := mem_iUnion.1 hxA
  obtain ⟨t, ht, rfl⟩ := mem_halfLine.1 hm
  rw [zero_add] at hx0 hxr
  have ht0 : 0 < t := ht.lt_of_ne fun h ↦ hx0 (by simp [← h])
  -- The other half-lines and the opposite half-line form a closed set that misses the point.
  refine hxr (isEmbeddedSubmanifoldAt_of_forall_notMem (hu m)
    (C := (⋃ l ∈ {l | l ≠ m}, halfLine 0 (u l)) ∪ halfLine 0 (-u m))
    (((toFinite _).isClosed_biUnion fun l _ ↦ isClosed_halfLine 0 (u l)).union
      (isClosed_halfLine 0 (-u m))) (fun y hy ↦ ?_)
    (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)) ?_)
  · rw [mem_union, not_or, mem_iUnion₂] at hy
    constructor
    · intro hyA
      obtain ⟨l, hl⟩ := mem_iUnion.1 hyA
      obtain rfl : l = m := by_contra fun hlm ↦ hy.1 ⟨l, hlm, hl⟩
      rw [← SetLike.mem_coe, ← halfLine_zero_union_halfLine_zero_neg]
      exact .inl hl
    · intro hyu
      rw [← SetLike.mem_coe, ← halfLine_zero_union_halfLine_zero_neg] at hyu
      exact mem_iUnion.2 ⟨m, hyu.resolve_right hy.2⟩
  · rintro (h | h)
    · obtain ⟨l, hl, h⟩ := mem_iUnion₂.1 h
      obtain ⟨s, hs, hst⟩ := mem_halfLine.1 h
      rw [zero_add] at hst
      refine hray hl ?_
      have : u m = (t⁻¹ * s) • u l := by
        rw [mul_smul, hst, inv_smul_smul₀ ht0.ne']
      rw [this]
      exact SameRay.sameRay_nonneg_smul_right _ (mul_nonneg (inv_nonneg.2 ht) hs)
    · obtain ⟨s, hs, hst⟩ := mem_halfLine.1 h
      rw [zero_add, smul_neg, ← neg_smul] at hst
      exact ht0.not_ge (smul_left_injective ℝ (hu m) hst ▸ neg_nonpos.2 hs)

/-- The union of two lines `ℝa` and `ℝb` through `0`, which may be equal, is a `C^r` curve near each
point of `ℝa` other than `0`, for every class `r`. -/
theorem isEmbeddedSubmanifoldAt_span_singleton_union_span_singleton (hx : x ∈ ℝ ∙ a)
    (hx0 : x ≠ 0) :
    IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r 1 ((ℝ ∙ a : Set E) ∪ (ℝ ∙ b)) x := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx0 (by simpa using hx)
  by_cases hxb : x ∈ ℝ ∙ b
  · -- The two lines share the point `x ≠ 0`, so they are equal.
    have hspan {v : E} (hv : x ∈ ℝ ∙ v) : ℝ ∙ x = ℝ ∙ v := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c (left_ne_zero_of_smul hx0)) v
    rw [← hspan hxb, hspan hx, union_self]
    exact isEmbeddedSubmanifoldAt_span_singleton ha r hx
  · exact isEmbeddedSubmanifoldAt_of_forall_notMem ha (ℝ ∙ b).isClosed_of_finiteDimensional
      (fun y hy ↦ ⟨fun h ↦ h.resolve_right hy, .inl⟩) hx hxb

/-- **Two crossing lines** are singular exactly at the crossing point. -/
theorem singularLocus_span_singleton_union_span_singleton (hr : 1 ≤ r)
    (hab : LinearIndependent ℝ ![a, b]) :
    singularLocus 𝓘(ℝ, E) r 1 ((ℝ ∙ a : Set E) ∪ (ℝ ∙ b)) = {0} := by
  have ha : ¬ SameRay ℝ a (-a) := fun h ↦ hab.ne_zero 0 (eq_zero_of_sameRay_self_neg h)
  have hb : ¬ SameRay ℝ b (-b) := fun h ↦ hab.ne_zero 1 (eq_zero_of_sameRay_self_neg h)
  obtain ⟨h1, h2⟩ : ¬ SameRay ℝ a b ∧ ¬ SameRay ℝ a (-b) :=
    not_or.1 fun h ↦ sameRay_or_sameRay_neg_iff_not_linearIndependent.1 h hab
  have h1' : ¬ SameRay ℝ b a := fun h ↦ h1 h.symm
  have h2' : ¬ SameRay ℝ b (-a) := fun h ↦ h2 (sameRay_neg_swap.1 h.symm)
  -- The two lines are four half-lines in pairwise different directions.
  have hU : (ℝ ∙ a : Set E) ∪ (ℝ ∙ b) = ⋃ i, halfLine 0 (![a, -a, b, -b] i) := by
    rw [← halfLine_zero_union_halfLine_zero_neg, ← halfLine_zero_union_halfLine_zero_neg]
    ext x
    simp [Fin.exists_fin_succ, or_assoc]
  rw [hU]
  refine singularLocus_iUnion_halfLine hr (fun i j hij ↦ ?_) (i := 0) (j := 2) hab
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | simp [sameRay_neg_swap, ha, hb, h1, h2, h1', h2']

end TauCeti
