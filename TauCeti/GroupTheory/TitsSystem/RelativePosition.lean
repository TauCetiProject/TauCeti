/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Bruhat.Length

/-!
# Relative position of two flags in a Tits system

For a Tits system with Borel subgroup `B` and Weyl group `W`, the points of `G ⧸ B` play the role
of flags. A pair of flags `(gB, hB)` is in relative position `w ∈ W` when `g⁻¹ h ∈ B w B`. The
Bruhat decomposition says that each pair has exactly one relative position.

For a simple reflection `s`, this file describes the flags `z` between `x` and `y`, that is, with
`(x, z)` in relative position `s` and `(z, y)` in relative position `w`. These are the fibres of
the two-step correspondence which defines the Hecke operators on a flag variety.

## Main definitions

* `TauCeti.TitsSystem.relativePositionSet`: the pairs of flags in relative position `w`.

## Main results

* `TauCeti.TitsSystem.existsUnique_mem_relativePositionSet`: each pair of flags has exactly one
  relative position.
* `TauCeti.TitsSystem.existsUnique_middle_of_wordLength_le`: if `ℓ w ≤ ℓ (s w)` and `(x, y)` is in
  relative position `s w`, there is exactly one middle flag.
* `TauCeti.TitsSystem.mem_relativePositionSet_of_wordLength_lt`: if `ℓ (s w) < ℓ w` and `(x, y)`
  is in relative position `s w`, every `z` with `(x, z)` in position `s` is a middle flag.
* `TauCeti.TitsSystem.exists_setOf_middle_eq_diff_of_wordLength_lt`: if `ℓ (s w) < ℓ w` and
  `(x, y)` is in relative position `w`, the middle flags are all `z` with `(x, z)` in position `s`
  except one.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter IV, §2.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, §5, for the two-step
  correspondences.
-/

public section

open scoped Pointwise

namespace TauCeti.TitsSystem

universe u

variable {G : Type u} [Group G] (T : TitsSystem G)

local prefix:100 "ℓ " => T.simpleGenerators.wordLength

/-- The pairs of flags `(gB, hB)` in relative position `w`, that is, with `g⁻¹ h ∈ B w B`. -/
def relativePositionSet (w : T.WeylGroup) : Set ((G ⧸ T.subgroupB) × (G ⧸ T.subgroupB)) :=
  {p | ∃ g h : G, (g : G ⧸ T.subgroupB) = p.1 ∧ (h : G ⧸ T.subgroupB) = p.2 ∧
    g⁻¹ * h ∈ T.bruhatCell w}

variable {T}

/-- On representatives, relative position `w` means that `g⁻¹ h` lies in the cell of `w`. -/
@[simp]
theorem mk_mem_relativePositionSet {w : T.WeylGroup} {g h : G} :
    ((g : G ⧸ T.subgroupB), (h : G ⧸ T.subgroupB)) ∈ T.relativePositionSet w ↔
      g⁻¹ * h ∈ T.bruhatCell w := by
  refine ⟨?_, fun hgh ↦ ⟨g, h, rfl, rfl, hgh⟩⟩
  rintro ⟨g', h', hg, hh, hmem⟩
  have hg' : g⁻¹ * g' ∈ T.subgroupB := QuotientGroup.eq.mp hg.symm
  have hh' : h'⁻¹ * h ∈ T.subgroupB := QuotientGroup.eq.mp hh
  have h₁ : g⁻¹ * g' * (g'⁻¹ * h') ∈ T.bruhatCell w := by
    rw [← T.subgroupB_mul_bruhatCell w]
    exact Set.mul_mem_mul hg' hmem
  have h₂ : g⁻¹ * g' * (g'⁻¹ * h') * (h'⁻¹ * h) ∈ T.bruhatCell w := by
    rw [← T.bruhatCell_mul_subgroupB w]
    exact Set.mul_mem_mul h₁ hh'
  simpa only [mul_assoc, mul_inv_cancel_left] using h₂

/-- Relative position is invariant under the diagonal action of the group. -/
@[simp]
theorem smul_mem_relativePositionSet_iff {w : T.WeylGroup} (g : G) {x y : G ⧸ T.subgroupB} :
    (g • x, g • y) ∈ T.relativePositionSet w ↔ (x, y) ∈ T.relativePositionSet w := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  simp only [MulAction.Quotient.smul_coe, smul_eq_mul, mk_mem_relativePositionSet, mul_inv_rev,
    mul_assoc, inv_mul_cancel_left]

/-- Exchanging the two flags inverts the relative position. -/
theorem swap_mem_relativePositionSet_iff {w : T.WeylGroup} {x y : G ⧸ T.subgroupB} :
    (y, x) ∈ T.relativePositionSet w ↔ (x, y) ∈ T.relativePositionSet w⁻¹ := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [mk_mem_relativePositionSet, mk_mem_relativePositionSet, ← T.inv_bruhatCell w, Set.mem_inv,
    mul_inv_rev, inv_inv]

/-- Two flags are in relative position `1` exactly when they are equal. -/
@[simp]
theorem mem_relativePositionSet_one_iff {x y : G ⧸ T.subgroupB} :
    (x, y) ∈ T.relativePositionSet 1 ↔ x = y := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [mk_mem_relativePositionSet, T.bruhatCell_one, SetLike.mem_coe, QuotientGroup.eq]

/-- Each pair of flags has exactly one relative position. -/
theorem existsUnique_mem_relativePositionSet (x y : G ⧸ T.subgroupB) :
    ∃! w : T.WeylGroup, (x, y) ∈ T.relativePositionSet w := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  simp only [mk_mem_relativePositionSet]
  obtain ⟨n, hn⟩ := T.exists_mem_doubleCoset (a⁻¹ * b)
  rw [← T.bruhatCell_mk] at hn
  refine ⟨_, hn, fun v hv ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (T.disjoint_bruhatCell_iff.mpr hne) hv hn

/-- The flags in relative position `w` to `gB` are the translate by `g` of `B w B / B`. -/
theorem setOf_mk_mem_relativePositionSet (w : T.WeylGroup) (g : G) :
    {z : G ⧸ T.subgroupB | ((g : G ⧸ T.subgroupB), z) ∈ T.relativePositionSet w} =
      g • (QuotientGroup.mk '' T.bruhatCell w) := by
  ext z
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective z
  rw [Set.mem_ofPred_eq, mk_mem_relativePositionSet, Set.mem_smul_set_iff_inv_smul_mem,
    MulAction.Quotient.smul_coe, smul_eq_mul]
  refine ⟨Set.mem_image_of_mem _, ?_⟩
  rintro ⟨c, hc, hcb⟩
  rw [← T.bruhatCell_mul_subgroupB w]
  simpa only [mul_inv_cancel_left] using Set.mul_mem_mul hc (QuotientGroup.eq.mp hcb)

/-- A step in position `s` followed by one in position `w` ends in position `s w` or `w`. -/
theorem mem_relativePositionSet_simple_mul_or {s w : T.WeylGroup} (hs : s ∈ T.simple)
    {x y z : G ⧸ T.subgroupB} (hxz : (x, z) ∈ T.relativePositionSet s)
    (hzy : (z, y) ∈ T.relativePositionSet w) :
    (x, y) ∈ T.relativePositionSet (s * w) ∨ (x, y) ∈ T.relativePositionSet w := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective z
  simp only [mk_mem_relativePositionSet] at *
  have h := T.bruhatCell_mul_subset_union_of_mem_simple hs w (Set.mul_mem_mul hxz hzy)
  simpa only [mul_assoc, mul_inv_cancel_left, Set.mem_union] using h

/-- If `ℓ w ≤ ℓ (s w)`, a step in position `s` followed by one in position `w` ends in position
`s w`. -/
theorem mem_relativePositionSet_simple_mul {s w : T.WeylGroup} (hs : s ∈ T.simple)
    (hw : ℓ w ≤ ℓ (s * w)) {x y z : G ⧸ T.subgroupB}
    (hxz : (x, z) ∈ T.relativePositionSet s) (hzy : (z, y) ∈ T.relativePositionSet w) :
    (x, y) ∈ T.relativePositionSet (s * w) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective z
  simp only [mk_mem_relativePositionSet] at *
  rw [← T.bruhatCell_mul_eq_of_wordLength_le hs hw]
  simpa only [mul_assoc, mul_inv_cancel_left] using Set.mul_mem_mul hxz hzy

/-- If `ℓ w ≤ ℓ (s w)` and `(x, y)` is in relative position `s w`, there is exactly one flag `z`
with `(x, z)` in position `s` and `(z, y)` in position `w`. -/
theorem existsUnique_middle_of_wordLength_le {s w : T.WeylGroup} (hs : s ∈ T.simple)
    (hw : ℓ w ≤ ℓ (s * w)) {x y : G ⧸ T.subgroupB}
    (hxy : (x, y) ∈ T.relativePositionSet (s * w)) :
    ∃! z, (x, z) ∈ T.relativePositionSet s ∧ (z, y) ∈ T.relativePositionSet w := by
  have hne : w ≠ s * w := fun h ↦ T.simple_ne_one hs (mul_eq_right.mp h.symm)
  -- Existence: factor `g⁻¹ h ∈ B (s w) B` through the two cells.
  have hex : ∃ z, (x, z) ∈ T.relativePositionSet s ∧ (z, y) ∈ T.relativePositionSet w := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [mk_mem_relativePositionSet] at hxy
    obtain ⟨p, hp, q, hq, hpq⟩ := T.subset_bruhatCell_mul_of_mem_simple hs w hxy
    refine ⟨(a * p : G), by simpa using hp, ?_⟩
    rw [mk_mem_relativePositionSet, mul_inv_rev, mul_assoc, ← hpq, inv_mul_cancel_left]
    exact hq
  obtain ⟨z, hxz, hzy⟩ := hex
  refine ⟨z, ⟨hxz, hzy⟩, fun z' ⟨hxz', hz'y⟩ ↦ ?_⟩
  -- Uniqueness: two middle flags are in position `1` or `s`, and `s` would move `y`.
  have hz'x : (z', x) ∈ T.relativePositionSet s := by
    rwa [swap_mem_relativePositionSet_iff, T.inv_simple hs]
  rcases mem_relativePositionSet_simple_mul_or hs hz'x hxz with h | h
  · rwa [T.simple_mul_simple_self hs, mem_relativePositionSet_one_iff] at h
  · have h' := mem_relativePositionSet_simple_mul hs hw h hzy
    exact absurd ((existsUnique_mem_relativePositionSet z' y).unique hz'y h') hne

/-- If `ℓ (s w) < ℓ w` and `(x, y)` is in relative position `s w`, then `(z, y)` is in position
`w` for each `z` with `(x, z)` in position `s`. -/
theorem mem_relativePositionSet_of_wordLength_lt {s w : T.WeylGroup} (hs : s ∈ T.simple)
    (hw : ℓ (s * w) < ℓ w) {x y z : G ⧸ T.subgroupB}
    (hxy : (x, y) ∈ T.relativePositionSet (s * w))
    (hxz : (x, z) ∈ T.relativePositionSet s) : (z, y) ∈ T.relativePositionSet w := by
  have hzx : (z, x) ∈ T.relativePositionSet s := by
    rwa [swap_mem_relativePositionSet_iff, T.inv_simple hs]
  have h := mem_relativePositionSet_simple_mul hs
    (by rw [T.simple_mul_simple_cancel_left hs]; exact hw.le) hzx hxy
  rwa [T.simple_mul_simple_cancel_left hs] at h

/-- If `ℓ (s w) < ℓ w` and `(x, y)` is in relative position `w`, the middle flags are all flags in
position `s` to `x` except one, which is in position `s w` to `y`. -/
theorem exists_setOf_middle_eq_diff_of_wordLength_lt {s w : T.WeylGroup} (hs : s ∈ T.simple)
    (hw : ℓ (s * w) < ℓ w) {x y : G ⧸ T.subgroupB}
    (hxy : (x, y) ∈ T.relativePositionSet w) :
    ∃ z₀, (x, z₀) ∈ T.relativePositionSet s ∧ (z₀, y) ∈ T.relativePositionSet (s * w) ∧
      {z | (x, z) ∈ T.relativePositionSet s ∧ (z, y) ∈ T.relativePositionSet w} =
        {z | (x, z) ∈ T.relativePositionSet s} \ {z₀} := by
  have hsw : s * (s * w) = w := T.simple_mul_simple_cancel_left hs w
  have hne : s * w ≠ w := fun h ↦ T.simple_ne_one hs (mul_eq_right.mp h)
  obtain ⟨z₀, ⟨hxz₀, hz₀y⟩, _⟩ := existsUnique_middle_of_wordLength_le hs (w := s * w)
    (by rw [hsw]; exact hw.le) (by rwa [hsw])
  refine ⟨z₀, hxz₀, hz₀y, Set.ext fun z ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hxz, hzy⟩
    refine ⟨hxz, fun h ↦ hne ?_⟩
    rw [Set.mem_singleton_iff] at h
    exact (existsUnique_mem_relativePositionSet z₀ y).unique hz₀y (h ▸ hzy)
  · rintro ⟨hxz, hz⟩
    refine ⟨hxz, ?_⟩
    have hzx : (z, x) ∈ T.relativePositionSet s := by
      rwa [swap_mem_relativePositionSet_iff, T.inv_simple hs]
    rcases mem_relativePositionSet_simple_mul_or hs hzx hxz₀ with h | h
    · rw [T.simple_mul_simple_self hs, mem_relativePositionSet_one_iff] at h
      exact absurd h hz
    · have h' := mem_relativePositionSet_simple_mul hs (w := s * w)
        (by rw [hsw]; exact hw.le) h hz₀y
      rwa [hsw] at h'

end TauCeti.TitsSystem
