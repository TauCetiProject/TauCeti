/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Subdivision

/-!
# Sampling the continuous realization of an admissible polygonal path

The realization of a chain with `n` edges is affine between its dyadic breakpoints
`1/2^(k+1)` for `k < n`. The breakpoint values are off the walls, and the times meeting
a countable wall family form a countable set. A mesh through the breakpoints that misses
the wall encounters therefore samples the path along admissible straight segments.

Adapted from `Mei/Geometry/Convex/Polyhedron/Path/Realization.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors.
-/

public section

open TauCeti (WallComplement AdmissiblePLPath singularSupport singularSupport_subset_iUnion)

open Set
open scoped unitInterval

namespace Quiver.Path

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V} {x y z : WallComplement W}

/-- On the first half of the parameter interval, the realization of `p.cons e` is the
realization of `p` at double speed. -/
theorem toContinuousPath_cons_apply_of_le (p : AdmissiblePLPath x y) (e : y ⟶ z)
    {s : I} (hs : (s : ℝ) ≤ 1 / 2) :
    toContinuousPath (p.cons e) s =
      toContinuousPath p
        ⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.property.1, hs⟩⟩ := by
  rw [toContinuousPath_cons, Path.trans_apply]
  simp only [hs, ↓reduceDIte]

/-- On the second half of the parameter interval, the realization of `p.cons e` runs along
the last edge. -/
theorem toContinuousPath_cons_apply_of_ge (p : AdmissiblePLPath x y) (e : y ⟶ z)
    {s : I} (hs : 1 / 2 ≤ (s : ℝ)) :
    toContinuousPath (p.cons e) s = AffineMap.lineMap y.val z.val (2 * (s : ℝ) - 1) := by
  rcases hs.lt_or_eq with hs | hs
  · rw [toContinuousPath_cons, Path.trans_apply]
    simp only [not_le.mpr hs, ↓reduceDIte, Path.segment_apply]
  · rw [toContinuousPath_cons_apply_of_le p e hs.ge]
    have h1 :
        (⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.property.1, hs.ge⟩⟩ : I) = 1 :=
      Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)
    rw [h1, Path.target, ← hs]
    norm_num

/-- At every dyadic time `1/2^(k+1)` the realization of an admissible chain is at an allowed
point: a vertex of the chain, or its initial point on the constant initial piece. -/
theorem toContinuousPath_notMem_of_eq_half_pow (p : AdmissiblePLPath x y) (k : ℕ) {s : I}
    (hs : (s : ℝ) = 1 / 2 ^ (k + 1)) (i : ι) : toContinuousPath p s ∉ W i := by
  induction p generalizing k s with
  | nil =>
    rw [toContinuousPath_nil, Path.refl_apply]
    exact x.notMem i
  | @cons u v p e ih =>
    rcases k with _ | k
    · rw [toContinuousPath_cons_apply_of_ge p e (by rw [hs]; norm_num)]
      have h0 : 2 * (s : ℝ) - 1 = 0 := by rw [hs]; norm_num
      rw [h0, AffineMap.lineMap_apply_zero]
      exact u.notMem i
    · have hle : (s : ℝ) ≤ 1 / 2 := by
        rw [hs]
        have hk : 1 ≤ k + 1 + 1 := by omega
        exact one_div_le_one_div_of_le (by norm_num) (by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
      rw [toContinuousPath_cons_apply_of_le p e hle]
      exact ih k (by simp only [hs, pow_succ]; field_simp)

/-- An admissible chain for countably many walls meets them at only countably many
parameters of its realization. -/
theorem countable_setOf_toContinuousPath_mem [Countable ι] (p : AdmissiblePLPath x y) :
    {s : ℝ | ∃ hs : s ∈ Icc (0 : ℝ) 1, ∃ i, toContinuousPath p ⟨s, hs⟩ ∈ W i}.Countable := by
  induction p with
  | nil =>
    refine Set.countable_empty.mono fun s ⟨hs, i, hi⟩ => ?_
    rw [toContinuousPath_nil, Path.refl_apply] at hi
    exact x.notMem i hi
  | @cons u v p e ih =>
    -- Parameters on the first half come from `p`, the others from crossings of `e`.
    refine ((ih.image fun s => s / 2).union
      (e.down.countable_crossings.image fun a => (a.2 + 1) / 2)).mono ?_
    rintro s ⟨hs, i, hi⟩
    by_cases hle : s ≤ 1 / 2
    · rw [toContinuousPath_cons_apply_of_le p e (s := ⟨s, hs⟩) hle] at hi
      exact Or.inl ⟨2 * s, ⟨_, i, hi⟩, by ring⟩
    · rw [toContinuousPath_cons_apply_of_ge p e (s := ⟨s, hs⟩) (le_of_not_ge hle)] at hi
      refine Or.inr ⟨(i, 2 * s - 1), (WallComplement.mem_crossings u v i _).mpr
        ⟨⟨by linarith, by linarith [hs.2]⟩, hi⟩, by ring⟩

/-- Two allowed samples of a polygonal path give an admissible edge if no dyadic
breakpoint lies strictly between their times. The wall sets are closed so that the
constant initial part also gives an admissible edge. -/
theorem admissibleSegment_of_toContinuousPath (p : AdmissiblePLPath x y)
    (hclosed : ∀ i, IsClosed (W i)) {s t : I} (hst : s ≤ t)
    (hsep : ∀ k < p.length, 1 / 2 ^ (k + 1) ≤ (s : ℝ) ∨ (t : ℝ) ≤ 1 / 2 ^ (k + 1))
    {a b : WallComplement W} (ha : a.val = p.toContinuousPath s)
    (hb : b.val = p.toContinuousPath t) : WallComplement.AdmissibleSegment a b := by
  induction p generalizing s t with
  | nil =>
    simp only [toContinuousPath_nil, Path.refl_apply] at ha hb
    have hab : a = b := WallComplement.ext (ha.trans hb.symm)
    subst b
    apply WallComplement.AdmissibleSegment.refl
    intro hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp (singularSupport_subset_iUnion W hclosed hs)
    exact a.notMem i hi
  | @cons u v p e ih =>
    have hst' : (s : ℝ) ≤ t := hst
    rcases hsep 0 (by simp) with hs | ht
    · have hs' : 1 / 2 ≤ (s : ℝ) := by simpa using hs
      have ht' : 1 / 2 ≤ (t : ℝ) := hs'.trans hst'
      exact e.down.subsegment ⟨by linarith, by linarith [s.property.2]⟩
        ⟨by linarith, by linarith [t.property.2]⟩
        (ha.trans (toContinuousPath_cons_apply_of_ge p e hs'))
        (hb.trans (toContinuousPath_cons_apply_of_ge p e ht'))
    · have ht' : (t : ℝ) ≤ 1 / 2 := by simpa using ht
      have hs' : (s : ℝ) ≤ 1 / 2 := hst'.trans ht'
      refine ih (Subtype.mk_le_mk.mpr (by linarith)) (fun k hk => ?_)
        (ha.trans (toContinuousPath_cons_apply_of_le p e hs'))
        (hb.trans (toContinuousPath_cons_apply_of_le p e ht'))
      have hpow : (1 : ℝ) / 2 ^ (k + 1 + 1) = 1 / 2 ^ (k + 1) / 2 := by
        rw [pow_succ _ (k + 1)]
        ring
      rcases hsep (k + 1) (by simpa using hk) with h | h
      · rw [hpow] at h
        exact Or.inl (by linarith : 1 / 2 ^ (k + 1) ≤ 2 * (s : ℝ))
      · rw [hpow] at h
        exact Or.inr (by linarith : 2 * (t : ℝ) ≤ 1 / 2 ^ (k + 1))

end Quiver.Path
