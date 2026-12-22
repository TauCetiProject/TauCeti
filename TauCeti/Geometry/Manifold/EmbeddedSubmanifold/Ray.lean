/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Ray
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.NormedSpace

/-!
# Crossing lines and half-lines as singular sets

In a real normed space, a union of lines through `0` or of half-lines from `0` is a curve away from
`0`, and it is not a `C^1` curve near `0` as soon as two of the directions are linearly independent.

## Main definitions

* `TauCeti.ray u`: the closed half-line from `0` in the direction `u`.

## Main results

* `TauCeti.singularLocus_span_union_span`: two crossing lines are singular exactly at the crossing
  point.
* `TauCeti.singularLocus_iUnion_ray`: finitely many half-lines from `0` in pairwise different
  directions, two of them linearly independent, are singular exactly at `0`.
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

/-- The half-line from `0` in the direction `u`. -/
def ray (u : E) : Set E :=
  (fun t : ℝ ↦ t • u) '' Ici 0

/-- The defining formula of `TauCeti.ray`. -/
theorem ray_def (u : E) : ray u = (fun t : ℝ ↦ t • u) '' Ici 0 := by
  rw [ray]

/-- A point is on the half-line from `0` in the direction `u` when it is `t • u` with `0 ≤ t`. -/
@[simp]
theorem mem_ray : x ∈ ray u ↔ ∃ t : ℝ, 0 ≤ t ∧ t • u = x :=
  Iff.rfl

/-- A half-line is closed. -/
theorem isClosed_ray (hu : u ≠ 0) : IsClosed (ray u) :=
  (isClosedEmbedding_smul_left hu).isClosedMap _ isClosed_Ici

/-- **Two crossing lines** are singular exactly at the crossing point. -/
theorem singularLocus_span_union_span (hr : 1 ≤ r) (hab : LinearIndependent ℝ ![a, b]) :
    singularLocus 𝓘(ℝ, E) r 1 ((ℝ ∙ a : Set E) ∪ (ℝ ∙ b)) = {0} := by
  have ha : a ≠ 0 := hab.ne_zero 0
  have hb : b ≠ 0 := hab.ne_zero 1
  have hd {y : E} (hya : y ∈ ℝ ∙ a) (hyb : y ∈ ℝ ∙ b) : y = 0 := by
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hya
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hyb
    rw [(LinearIndependent.pair_iff.1 hab s (-t) (by rw [neg_smul, ht, add_neg_cancel])).1,
      zero_smul]
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 (mem_singularLocus.2
    ⟨.inl (zero_mem _), not_isEmbeddedSubmanifoldAt_one_of_linearIndependent hr
      (.inl (zero_mem _)) hab
      (.of_forall fun t ↦ .inl (by simp [Submodule.mem_span_singleton]))
      (.of_forall fun t ↦ .inr (by simp [Submodule.mem_span_singleton]))⟩))
  obtain ⟨hxA, hxr⟩ := mem_singularLocus.1 hx
  by_contra hx0
  rcases hxA with hxa | hxb
  · exact hxr (isEmbeddedSubmanifoldAt_of_forall_notMem ha
      (Submodule.isClosed_of_finiteDimensional (ℝ ∙ b)) (fun y hy ↦ or_iff_left hy) hxa
      fun hxb ↦ hx0 (hd hxa hxb))
  · exact hxr (isEmbeddedSubmanifoldAt_of_forall_notMem hb
      (Submodule.isClosed_of_finiteDimensional (ℝ ∙ a)) (fun y hy ↦ or_iff_right hy) hxb
      fun hxa ↦ hx0 (hd hxa hxb))

/-- **Finitely many half-lines** from `0` in pairwise different directions, two of them linearly
independent, form a set that is singular exactly at `0`. -/
theorem singularLocus_iUnion_ray {ι : Type*} [Finite ι] {u : ι → E} (hr : 1 ≤ r)
    (hray : Pairwise fun i j ↦ ¬ SameRay ℝ (u i) (u j)) {i j : ι}
    (hij : LinearIndependent ℝ ![u i, u j]) :
    singularLocus 𝓘(ℝ, E) r 1 (⋃ i, ray (u i)) = {0} := by
  have hne : i ≠ j := by
    rintro rfl
    exact zero_ne_one (hij.injective (a₁ := 0) (a₂ := 1) rfl)
  -- Every vector is on the same ray as `0`, so none of the directions vanishes.
  have hu (l : ι) : u l ≠ 0 := fun hl ↦ by
    have : Nontrivial ι := ⟨i, j, hne⟩
    obtain ⟨m, hm⟩ := exists_ne l
    exact hray hm (hl ▸ SameRay.zero_right (u m))
  have hmem (l : ι) (t : ℝ) (ht : 0 ≤ t) : t • u l ∈ ⋃ i, ray (u i) :=
    mem_iUnion.2 ⟨l, t, ht, rfl⟩
  have h0 : (0 : E) ∈ ⋃ i, ray (u i) := by simpa using hmem i 0 le_rfl
  have hev (l : ι) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 + t • u l ∈ ⋃ i, ray (u i) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using hmem l t (mem_Ioi.1 ht).le
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 (mem_singularLocus.2
    ⟨h0, not_isEmbeddedSubmanifoldAt_one_of_linearIndependent hr h0 hij (hev i) (hev j)⟩))
  obtain ⟨hxA, hxr⟩ := mem_singularLocus.1 hx
  by_contra hx0
  obtain ⟨m, t, ht, rfl⟩ := mem_iUnion.1 hxA
  have ht0 : 0 < t := (mem_Ici.1 ht).lt_of_ne fun h ↦ hx0 (by simp [← h])
  -- The other half-lines and the opposite half-line form a closed set that misses the point.
  refine hxr (isEmbeddedSubmanifoldAt_of_forall_notMem (hu m)
    (C := (⋃ l ∈ {l | l ≠ m}, ray (u l)) ∪ (fun s : ℝ ↦ s • u m) '' Iic 0)
    (((toFinite _).isClosed_biUnion fun l _ ↦ isClosed_ray (hu l)).union
      ((isClosedEmbedding_smul_left (hu m)).isClosedMap _ isClosed_Iic)) (fun y hy ↦ ?_)
    (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)) ?_)
  · rw [mem_union, not_or, mem_iUnion₂] at hy
    constructor
    · intro hyA
      obtain ⟨l, hl⟩ := mem_iUnion.1 hyA
      obtain rfl : l = m := by_contra fun hlm ↦ hy.1 ⟨l, hlm, hl⟩
      obtain ⟨s, -, rfl⟩ := hl
      exact Submodule.smul_mem _ s (Submodule.mem_span_singleton_self _)
    · intro hyu
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hyu
      exact hmem m s (le_of_not_ge fun hs ↦ hy.2 ⟨s, hs, rfl⟩)
  · rintro (h | ⟨s, hs, hst⟩)
    · obtain ⟨l, hl, s, hs, hst⟩ := mem_iUnion₂.1 h
      refine hray hl ?_
      have : u m = (t⁻¹ * s) • u l := by
        rw [mul_smul, show s • u l = t • u m from hst, inv_smul_smul₀ ht0.ne']
      rw [this]
      exact SameRay.sameRay_nonneg_smul_right _ (mul_nonneg (inv_nonneg.2 ht) hs)
    · exact ht0.not_ge ((smul_left_injective ℝ (hu m) hst) ▸ mem_Iic.1 hs)

end TauCeti
