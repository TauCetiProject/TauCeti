/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Catalan.Triangulation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import TauCeti.Data.Finset.Sort
import TauCeti.Data.List.Chain

/-!
# Dissections of a convex polygon and their regions

A *dissection* of the convex polygon with vertices `0, 1, …, N - 1` is a set of pairwise
noncrossing diagonals. It cuts the polygon into regions, one directly below each of its diagonals
and one directly below the *root side* `(0, N - 1)`. The region directly below the chord `(a, b)`
is recorded by the set of its vertices; its number of sides is the cardinality of this set.

## Main definitions

* `TauCeti.Polygon.IsDissection N D`: `D` is a set of pairwise noncrossing diagonals.
* `TauCeti.Polygon.IsRootSide N c`: `c` is the side `(0, N - 1)`.
* `TauCeti.Polygon.IsSide N c`: `c` joins two consecutive vertices `i` and `i + 1`.
* `TauCeti.Polygon.regionVertices D c`: the vertices of the region of `D` directly below `c`.

## Main results

* `TauCeti.Polygon.isSide_or_mem_of_mem_consecutivePairs_regionVertices`: for pairwise noncrossing
  chords, consecutive vertices of a region are joined by a side of the polygon or by one of the
  chords.
* `TauCeti.Polygon.sum_card_regionVertices`: the numbers of sides of all the regions add up to
  `N + 2 |D|`.
* `TauCeti.Polygon.isTriangulation_iff_card_regionVertices`: the triangulations, defined as the
  maximal sets of pairwise noncrossing diagonals, are the dissections into triangles.
* `TauCeti.Polygon.IsDissection.card_add_three_le` and
  `TauCeti.Polygon.IsTriangulation.card_add_three`: a dissection of an `N`-gon has at most `N - 3`
  diagonals, and a triangulation has exactly `N - 3`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Proposition 6.2.1 (vi).
* R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015, Theorem 1.5.1, p. 8.

The lemmas `exists_mem_regionVertices_left` and `eq_of_mem_regionVertices_left` on the second vertex
of a region are adapted from the lemmas on the apex of a triangle in
`TauCeti.Combinatorics.Enumerative.Catalan.Triangulation`, themselves adapted from B. Braams,
`lean-COMB`, `COMB/Catalan/Families.lean` (<https://github.com/bjbraams/lean-COMB>).
-/

public section

open Finset

namespace TauCeti

namespace Polygon

variable {N : ℕ} {D : Finset (Fin N × Fin N)} {c d : Fin N × Fin N} {v : Fin N}

/-! ### Dissections -/

/-- A dissection of a convex polygon with `N` vertices: a set of diagonals, no two of which
cross. -/
def IsDissection (N : ℕ) (D : Finset (Fin N × Fin N)) : Prop :=
  (∀ d ∈ D, IsDiagonal N d) ∧ ∀ d ∈ D, ∀ e ∈ D, ¬Crosses d e

/-- Unfolding lemma for `IsDissection`. -/
theorem isDissection_iff :
    IsDissection N D ↔ (∀ d ∈ D, IsDiagonal N d) ∧ ∀ d ∈ D, ∀ e ∈ D, ¬Crosses d e :=
  Iff.rfl

/-- Being a dissection is decidable. -/
instance : DecidablePred (IsDissection N) := fun _ ↦
  decidable_of_iff _ isDissection_iff.symm

/-- The members of a dissection are diagonals. -/
theorem IsDissection.isDiagonal (hD : IsDissection N D) (hd : d ∈ D) : IsDiagonal N d :=
  hD.1 d hd

/-- The members of a dissection do not cross. -/
theorem IsDissection.not_crosses (hD : IsDissection N D) (hc : c ∈ D) (hd : d ∈ D) :
    ¬Crosses c d :=
  hD.2 c hc d hd

/-- The polygon without diagonals is a dissection. -/
@[simp]
theorem isDissection_empty : IsDissection N ∅ := by
  simp [isDissection_iff]

/-- A subset of a dissection is a dissection. -/
theorem IsDissection.mono {D' : Finset (Fin N × Fin N)} (hD : IsDissection N D) (h : D' ⊆ D) :
    IsDissection N D' :=
  ⟨fun d hd ↦ hD.1 d (h hd), fun d hd e he ↦ hD.2 d (h hd) e (h he)⟩

/-- Adding a chord to a dissection gives a dissection exactly when the chord is a diagonal that
crosses no diagonal of the dissection. -/
theorem isDissection_insert_iff :
    IsDissection N (insert d D) ↔
      IsDissection N D ∧ IsDiagonal N d ∧ ∀ e ∈ D, ¬Crosses d e := by
  have hself : ¬Crosses d d := by simp [crosses_iff]
  simp only [isDissection_iff, forall_mem_insert, hself, not_false_eq_true, true_and,
    crosses_comm _ d]
  grind

/-- A triangulation is a dissection to which no diagonal can be added without a crossing. -/
theorem isTriangulation_iff_isDissection :
    IsTriangulation N D ↔
      IsDissection N D ∧ ∀ d, IsDiagonal N d → d ∉ D → ∃ e ∈ D, Crosses d e := by
  rw [isTriangulation_iff, isDissection_iff, and_assoc]

/-- A triangulation is a dissection. -/
theorem IsTriangulation.isDissection (hD : IsTriangulation N D) : IsDissection N D :=
  (isTriangulation_iff_isDissection.mp hD).1

/-! ### Sides -/

/-- The root side `(0, N - 1)` of a convex polygon with `N` vertices. -/
def IsRootSide (N : ℕ) (c : Fin N × Fin N) : Prop :=
  c.1.val = 0 ∧ c.2.val + 1 = N

/-- Unfolding lemma for `IsRootSide`. -/
theorem isRootSide_iff : IsRootSide N c ↔ c.1.val = 0 ∧ c.2.val + 1 = N :=
  Iff.rfl

/-- Being the root side is decidable. -/
instance : DecidablePred (IsRootSide N) := fun _ ↦
  decidable_of_iff _ isRootSide_iff.symm

/-- A polygon has only one root side. -/
theorem IsRootSide.eq (hc : IsRootSide N c) (hd : IsRootSide N d) : c = d := by
  rw [isRootSide_iff] at hc hd
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The root side of the polygon with vertices `0, …, n` is the chord `(0, n)`. -/
@[simp]
theorem isRootSide_iff_eq {n : ℕ} {c : Fin (n + 1) × Fin (n + 1)} :
    IsRootSide (n + 1) c ↔ c = (0, Fin.last n) := by
  have h : IsRootSide (n + 1) (0, Fin.last n) := isRootSide_iff.mpr ⟨rfl, rfl⟩
  exact ⟨fun hc ↦ hc.eq h, fun hc ↦ hc ▸ h⟩

/-- The root side is not a diagonal. -/
theorem IsRootSide.not_isDiagonal (hc : IsRootSide N c) : ¬IsDiagonal N c :=
  fun h ↦ ((isDiagonal_iff c).mp h).2 (isRootSide_iff.mp hc)

/-- A side `(i, i + 1)` of a convex polygon with vertices `0, 1, …, N - 1`. The remaining side
`(0, N - 1)` is the root side, see `TauCeti.Polygon.IsRootSide`. -/
def IsSide (N : ℕ) (c : Fin N × Fin N) : Prop :=
  c.1.val + 1 = c.2.val

/-- Unfolding lemma for `IsSide`. -/
theorem isSide_iff : IsSide N c ↔ c.1.val + 1 = c.2.val :=
  Iff.rfl

/-- Being a side is decidable. -/
instance : DecidablePred (IsSide N) := fun _ ↦
  decidable_of_iff _ isSide_iff.symm

/-- A side is not a diagonal. -/
theorem IsSide.not_isDiagonal (hc : IsSide N c) : ¬IsDiagonal N c := fun h ↦ by
  have := ((isDiagonal_iff c).mp h).1
  have := isSide_iff.mp hc
  omega

/-- A chord is a side, the root side or a diagonal. -/
theorem isSide_or_isRootSide_or_isDiagonal (hc : c.1 < c.2) :
    IsSide N c ∨ IsRootSide N c ∨ IsDiagonal N c := by
  simp only [isSide_iff, isRootSide_iff, isDiagonal_iff, Fin.lt_def] at *
  omega

/-! ### Regions -/

/-- The vertices of the region of `D` directly below the chord `c = (a, b)`: those `v` with
`a ≤ v ≤ b` that do not lie strictly between the endpoints of a chord `d ≠ c` in `D` with both
endpoints in `[a, b]`. The number of sides of the region is the cardinality of this set. -/
def regionVertices (D : Finset (Fin N × Fin N)) (c : Fin N × Fin N) : Finset (Fin N) :=
  univ.filter fun v ↦ v ∈ Set.Icc c.1 c.2 ∧
    ∀ d ∈ D, d ≠ c → c.1 ≤ d.1 → d.2 ≤ c.2 → v ∉ Set.Ioo d.1 d.2

/-- Membership in a region. -/
theorem mem_regionVertices :
    v ∈ regionVertices D c ↔ (c.1 ≤ v ∧ v ≤ c.2) ∧
      ∀ d ∈ D, d ≠ c → c.1 ≤ d.1 → d.2 ≤ c.2 → ¬(d.1 < v ∧ v < d.2) := by
  simp [regionVertices]

/-- The left endpoint of a chord is a vertex of the region below it. -/
theorem left_mem_regionVertices (hc : c.1 ≤ c.2) : c.1 ∈ regionVertices D c :=
  mem_regionVertices.mpr ⟨⟨le_rfl, hc⟩, fun _ _ _ h _ h' ↦ h'.1.not_ge h⟩

/-- The right endpoint of a chord is a vertex of the region below it. -/
theorem right_mem_regionVertices (hc : c.1 ≤ c.2) : c.2 ∈ regionVertices D c :=
  mem_regionVertices.mpr ⟨⟨hc, le_rfl⟩, fun _ _ _ _ h h' ↦ h'.2.not_ge h⟩

/-- Without diagonals, the region below `(a, b)` has all the vertices from `a` to `b`. -/
@[simp]
theorem regionVertices_empty : regionVertices ∅ c = Icc c.1 c.2 := by
  ext v
  simp [mem_regionVertices]

/-- **The second vertex of a region.** For pairwise noncrossing chords `D`, the region below a
chord `(a, b)` that is not a side has a vertex `k` strictly between `a` and `b` that is joined to
`a` by a side or by a chord of `D`. -/
theorem exists_mem_regionVertices_left (hD : ∀ d ∈ D, ∀ e ∈ D, ¬Crosses d e)
    (hc : c.1.val + 2 ≤ c.2.val) :
    ∃ k ∈ regionVertices D c, c.1 < k ∧ k < c.2 ∧ (k.val = c.1.val + 1 ∨ (c.1, k) ∈ D) := by
  obtain ⟨a, b⟩ := c
  dsimp only at hc ⊢
  set K := (Ioo a b).filter fun j ↦ j.val = a.val + 1 ∨ (a, j) ∈ D
  have hK : K.Nonempty := by
    have := b.isLt
    refine ⟨⟨a.val + 1, by omega⟩, mem_filter.mpr ⟨mem_Ioo.mpr ⟨?_, ?_⟩, Or.inl rfl⟩⟩ <;>
      simp only [Fin.lt_def] <;> omega
  obtain ⟨k, hk, hmax⟩ := K.exists_max_image id hK
  simp only [K, mem_filter, mem_Ioo, id_eq] at hk hmax
  refine ⟨k, mem_regionVertices.mpr ⟨⟨hk.1.1.le, hk.1.2.le⟩, ?_⟩, hk.1.1, hk.1.2, hk.2⟩
  rintro ⟨x, y⟩ he hne hax hyb ⟨hxk, hky⟩
  rcases hax.eq_or_lt with rfl | hax
  · have hyb' : y < b := lt_of_le_of_ne hyb fun h ↦ hne (by rw [h])
    exact (hmax y ⟨⟨hk.1.1.trans hky, hyb'⟩, Or.inr he⟩).not_gt hky
  · rcases hk.2 with h | h
    · simp only [Fin.lt_def] at hax hxk
      omega
    · exact hD _ h _ he ((crosses_iff _ _).mpr (Or.inl ⟨hax, hxk, hky⟩))

/-- The second vertex of a region, see `exists_mem_regionVertices_left`, is unique. -/
theorem eq_of_mem_regionVertices_left {k k' : Fin N}
    (hk : k ∈ regionVertices D c) (hk₁ : c.1 < k) (hk₂ : k < c.2)
    (hk₃ : k.val = c.1.val + 1 ∨ (c.1, k) ∈ D)
    (hk' : k' ∈ regionVertices D c) (hk'₁ : c.1 < k') (hk'₂ : k' < c.2)
    (hk'₃ : k'.val = c.1.val + 1 ∨ (c.1, k') ∈ D) : k = k' := by
  wlog hlt : k < k' generalizing k k'
  · rcases (not_lt.mp hlt).eq_or_lt with h | h
    · exact h.symm
    · exact (this hk' hk'₁ hk'₂ hk'₃ hk hk₁ hk₂ hk₃ h).symm
  rcases hk'₃ with h | h
  · simp only [Fin.lt_def] at hk₁ hlt
    omega
  · exact absurd ⟨hk₁, hlt⟩ ((mem_regionVertices.mp hk).2 _ h
      (fun h ↦ hk'₂.ne (congrArg Prod.snd h)) le_rfl hk'₂.le)

/-! ### Consecutive vertices of a region -/

/-- The vertices of the region below `(a, b)`, listed from left to right, start with `a`. -/
theorem head?_sort_regionVertices (hc : c.1 ≤ c.2) :
    ((regionVertices D c).sort (· ≤ ·)).head? = some c.1 :=
  head?_sort ⟨left_mem_regionVertices hc, fun _ hv ↦ (mem_regionVertices.1 hv).1.1⟩

/-- The vertices of the region below `(a, b)`, listed from left to right, end with `b`. -/
theorem getLast?_sort_regionVertices (hc : c.1 ≤ c.2) :
    ((regionVertices D c).sort (· ≤ ·)).getLast? = some c.2 :=
  getLast?_sort ⟨right_mem_regionVertices hc, fun _ hv ↦ (mem_regionVertices.1 hv).1.2⟩

/-- **The upper sides of a region.** For pairwise noncrossing chords `D`, two consecutive vertices
of a region are joined by a side of the polygon or by a chord of `D`. -/
theorem isSide_or_mem_of_mem_consecutivePairs_regionVertices (hD : ∀ d ∈ D, ∀ e ∈ D, ¬Crosses d e)
    (hp : p ∈ ((regionVertices D c).sort (· ≤ ·)).consecutivePairs) :
    IsSide N p ∨ p ∈ D := by
  obtain ⟨x, y⟩ := p
  have hxy : x < y := (sortedLT_sort _).isChain.rel_of_mem_consecutivePairs hp
  have hx := (mem_sort _).1 (List.of_mem_zip hp).1
  have hy := (mem_sort _).1 (List.mem_of_mem_tail (List.of_mem_zip hp).2)
  have hbet : ∀ v, x < v → v < y → v ∉ regionVertices D c := fun v h₁ h₂ hv ↦
    (sortedLT_sort _).sortedLE.isChain.not_lt_and_lt_of_mem_consecutivePairs hp ((mem_sort _).2 hv)
      ⟨h₁, h₂⟩
  rw [mem_regionVertices] at hx hy
  -- A vertex strictly between `x` and `y` lies strictly below a chord of `D` inside `[x, y]`.
  have key : ∀ v, x < v → v < y → ∃ d ∈ D, x ≤ d.1 ∧ d.1 < v ∧ v < d.2 ∧ d.2 ≤ y := by
    intro v h₁ h₂
    have hv := hbet v h₁ h₂
    rw [mem_regionVertices] at hv
    push Not at hv
    obtain ⟨d, hd, hne, hcd, hdc, hdv, hvd⟩ := hv ⟨hx.1.1.trans h₁.le, h₂.le.trans hy.1.2⟩
    have hx' := hx.2 d hd hne hcd hdc
    have hy' := hy.2 d hd hne hcd hdc
    exact ⟨d, hd, not_lt.1 fun h ↦ hx' ⟨h, h₁.trans hvd⟩, hdv, hvd,
      not_lt.1 fun h ↦ hy' ⟨hdv.trans h₂, h⟩⟩
  refine or_iff_not_imp_left.2 fun hside ↦ ?_
  simp only [Fin.lt_def, Fin.le_def] at hxy key
  rw [isSide_iff] at hside
  dsimp only at hside
  -- the longest chord of `D` from `x` that ends at or before `y` ends at `y`
  obtain ⟨d, hd, hxd, hd₁, hd₂, hdy⟩ := key ⟨x.val + 1, by omega⟩ (by simp) (by simp only; omega)
  have hne : (D.filter fun e ↦ e.1 = x ∧ x < e.2 ∧ e.2 ≤ y).Nonempty := by
    refine ⟨d, mem_filter.2 ⟨hd, Fin.ext ?_, ?_, hdy⟩⟩ <;> simp only [Fin.lt_def] at * <;> omega
  obtain ⟨⟨a, w⟩, he, hmax⟩ := exists_max_image _ (fun e ↦ e.2) hne
  obtain ⟨heD', hax, hxw, hwy⟩ := mem_filter.1 he
  dsimp only at hax hxw hwy hmax
  subst hax
  rcases hwy.eq_or_lt with rfl | hwy
  · exact heD'
  obtain ⟨e, heD, h₁, h₂, h₃, h₄⟩ := key w hxw hwy
  rcases h₁.eq_or_lt with h₁ | h₁
  · have := hmax e (mem_filter.2 ⟨heD, (Fin.ext h₁).symm, hxw.trans h₃, h₄⟩)
    rw [Fin.le_def] at this
    omega
  · exact absurd ((crosses_iff _ _).2 (Or.inl ⟨h₁, h₂, h₃⟩)) (hD _ heD' _ heD)

/-! ### Counting sides -/

/-- `c` is the root side, or a chord of `D` that passes strictly over the vertex `v`. -/
private def PassesOver (D : Finset (Fin N × Fin N)) (v : Fin N) (c : Fin N × Fin N) : Prop :=
  IsRootSide N c ∨ c ∈ D ∧ c.1 < v ∧ v < c.2

/-- The shortest chord passing over `v` has `v` in the region below it. -/
private theorem exists_passesOver_mem_regionVertices (D : Finset (Fin N × Fin N)) (v : Fin N) :
    ∃ c, PassesOver D v c ∧ v ∈ regionVertices D c := by
  classical
  have hv := v.isLt
  have hroot : PassesOver D v (⟨0, by omega⟩, ⟨N - 1, by omega⟩) :=
    Or.inl (isRootSide_iff.mpr ⟨rfl, Nat.sub_add_cancel (by omega)⟩)
  obtain ⟨c, hc, hmin⟩ := (univ.filter (PassesOver D v)).exists_min_image
    (fun c ↦ c.2.val - c.1.val) ⟨_, mem_filter.mpr ⟨mem_univ _, hroot⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hc hmin
  refine ⟨c, hc, mem_regionVertices.mpr ⟨?_, fun d hd hne h₁ h₂ hdv ↦ hne ?_⟩⟩
  · rcases hc with hc | hc
    · simp only [isRootSide_iff] at hc
      simp only [Fin.le_def]
      omega
    · exact ⟨hc.2.1.le, hc.2.2.le⟩
  · have := hmin d (Or.inr ⟨hd, hdv⟩)
    simp only [Fin.lt_def, Fin.le_def] at h₁ h₂ hdv
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Only one chord passing over `v` has `v` in the region below it, since two such chords are
nested. -/
private theorem eq_of_passesOver (hD : IsDissection N D) (hc : PassesOver D v c)
    (hcv : v ∈ regionVertices D c) (hd : PassesOver D v d) (hdv : v ∈ regionVertices D d) :
    c = d := by
  have hcv := (mem_regionVertices.mp hcv).2 d
  have hdv := (mem_regionVertices.mp hdv).2 c
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact hc.eq hd
  · by_contra hne
    simp only [isRootSide_iff] at hc
    exact hcv hd.1 (Ne.symm hne) (by simp [Fin.le_def, hc.1])
      (by simp only [Fin.le_def]; omega) hd.2
  · by_contra hne
    simp only [isRootSide_iff] at hd
    exact hdv hc.1 hne (by simp [Fin.le_def, hd.1]) (by simp only [Fin.le_def]; omega) hc.2
  · have hcr := hD.not_crosses hc.1 hd.1
    simp only [crosses_iff] at hcr
    grind

/-- The number of regions of a dissection with a given vertex `v` is one more than the number of
its diagonals that end at `v`. -/
theorem card_filter_mem_regionVertices (hD : IsDissection N D) (v : Fin N) :
    #{c | (c ∈ D ∨ IsRootSide N c) ∧ v ∈ regionVertices D c} =
      #{d ∈ D | d.1 = v} + #{d ∈ D | d.2 = v} + 1 := by
  classical
  obtain ⟨c, hc, hcv⟩ := exists_passesOver_mem_regionVertices D v
  have hlt : ∀ d ∈ D, d.1 < d.2 := fun d hd ↦ by
    have := (isDiagonal_iff d).mp (hD.isDiagonal hd)
    simp only [Fin.lt_def]
    omega
  have hdisj : Disjoint {d ∈ D | d.1 = v} {d ∈ D | d.2 = v} := by
    refine disjoint_filter.mpr fun d hd h₁ h₂ ↦ (hlt d hd).ne (h₁.trans h₂.symm)
  rw [← card_union_of_disjoint hdisj, ← filter_or, ← card_insert_of_notMem (a := c)
    fun h ↦ ?_]
  swap
  · obtain ⟨hcD, h⟩ := mem_filter.mp h
    rcases hc with hc | hc
    · exact hc.not_isDiagonal (hD.isDiagonal hcD)
    · exact h.elim hc.2.1.ne hc.2.2.ne'
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro he
    by_cases h : e ∈ D ∧ (e.1 = v ∨ e.2 = v)
    · exact Or.inr h
    · refine Or.inl (eq_of_passesOver hD ?_ he.2 hc hcv)
      have := (mem_regionVertices.mp he.2).1
      exact he.1.symm.imp_right fun heD ↦ ⟨heD, by grind⟩
  · rintro (rfl | ⟨he, rfl | rfl⟩)
    · exact ⟨hc.symm.imp_left And.left, hcv⟩
    · exact ⟨Or.inl he, left_mem_regionVertices (hlt e he).le⟩
    · exact ⟨Or.inl he, right_mem_regionVertices (hlt e he).le⟩

/-- **The side count.** The numbers of sides of the regions of a dissection `D` of an `N`-gon,
one below each diagonal of `D` and one below the root side, add up to `N + 2 |D|`: every side of
the polygon bounds one region and every diagonal two. -/
theorem sum_card_regionVertices (hD : IsDissection N D) :
    ∑ c with c ∈ D ∨ IsRootSide N c, #(regionVertices D c) = N + 2 * #D := by
  classical
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := {c | c ∈ D ∨ IsRootSide N c})
    (t := (univ : Finset (Fin N))) (fun c v ↦ v ∈ regionVertices D c)
  simp only [bipartiteAbove, bipartiteBelow, filter_univ_mem, filter_filter] at h
  rw [h, sum_congr rfl fun v _ ↦ card_filter_mem_regionVertices hD v, sum_add_distrib,
    sum_add_distrib, ← card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _),
    ← card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)]
  simp
  omega

/-- A dissection of a polygon with at least one vertex has one region more than it has
diagonals. -/
theorem card_filter_mem_or_isRootSide [NeZero N] (hD : IsDissection N D) :
    #{c | c ∈ D ∨ IsRootSide N c} = #D + 1 := by
  classical
  have hN := NeZero.pos N
  have hroot : IsRootSide N (⟨0, hN⟩, ⟨N - 1, by omega⟩) :=
    isRootSide_iff.mpr ⟨rfl, Nat.sub_add_cancel hN⟩
  rw [← card_insert_of_notMem fun h ↦ hroot.not_isDiagonal (hD.isDiagonal h)]
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_insert, or_comm (a := c ∈ D)]
  exact or_congr_left ⟨fun h ↦ h.eq hroot, fun h ↦ h ▸ hroot⟩

/-- Every region of a dissection of a polygon with at least three vertices has at least three
sides. -/
theorem IsDissection.three_le_card_regionVertices (hD : IsDissection N D) (hN : 3 ≤ N)
    (hc : c ∈ D ∨ IsRootSide N c) : 3 ≤ #(regionVertices D c) := by
  have hc' : c.1.val + 2 ≤ c.2.val := by
    rcases hc with hc | hc
    · exact ((isDiagonal_iff c).mp (hD.isDiagonal hc)).1
    · simp only [isRootSide_iff] at hc
      omega
  obtain ⟨k, hk, hk₁, hk₂, -⟩ := exists_mem_regionVertices_left hD.2 hc'
  have hle : c.1 ≤ c.2 := (hk₁.trans hk₂).le
  exact two_lt_card.mpr ⟨c.1, left_mem_regionVertices hle, k, hk, c.2,
    right_mem_regionVertices hle, hk₁.ne, (hk₁.trans hk₂).ne, hk₂.ne⟩

/-- A dissection of an `N`-gon has at most `N - 3` diagonals. -/
theorem IsDissection.card_add_three_le (hD : IsDissection N D) (hN : 3 ≤ N) : #D + 3 ≤ N := by
  have : NeZero N := ⟨by omega⟩
  have h := card_nsmul_le_sum {c | c ∈ D ∨ IsRootSide N c} (fun c ↦ #(regionVertices D c)) 3
    fun c hc ↦ hD.three_le_card_regionVertices hN (mem_filter.mp hc).2
  rw [sum_card_regionVertices hD, card_filter_mem_or_isRootSide hD, smul_eq_mul] at h
  omega

/-! ### Triangulations -/

/-- In a triangulation of a polygon with at least three vertices, every region is a triangle. -/
theorem IsTriangulation.card_regionVertices (hD : IsTriangulation N D) (hN : 3 ≤ N)
    (hc : c ∈ D ∨ IsRootSide N c) : #(regionVertices D c) = 3 := by
  classical
  -- If the region below `(a, b)` had two further vertices `x < y`, then `(a, y)` would be a
  -- diagonal outside `D` that crosses no diagonal of `D`.
  refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (hD.isDissection.three_le_card_regionVertices hN hc)
  obtain ⟨x, y, hx, hy, hax, hxy, hyb⟩ : ∃ x y, x ∈ regionVertices D c ∧ y ∈ regionVertices D c ∧
      c.1 < x ∧ x < y ∧ y < c.2 := by
    have h2 : 1 < #(((regionVertices D c).erase c.1).erase c.2) := by
      have := card_sub_one_le_card_erase (s := regionVertices D c) (a := c.1)
      have := card_sub_one_le_card_erase (s := (regionVertices D c).erase c.1) (a := c.2)
      omega
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp h2
    simp only [mem_erase] at hx hy
    have := (mem_regionVertices.mp hx.2.2).1
    have := (mem_regionVertices.mp hy.2.2).1
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, y, hx.2.2, hy.2.2, by grind, h, by grind⟩
    · exact ⟨y, x, hy.2.2, hx.2.2, by grind, h, by grind⟩
  have hdiag : IsDiagonal N (c.1, y) := by
    have := c.2.isLt
    simp only [Fin.lt_def] at hax hxy hyb
    simp only [isDiagonal_iff]
    omega
  have hnot : (c.1, y) ∉ D := fun h ↦ (mem_regionVertices.mp hx).2 _ h
    (fun h ↦ hyb.ne (congrArg Prod.snd h)) le_rfl hyb.le ⟨hax, hxy⟩
  obtain ⟨e, he, hcr⟩ := (isTriangulation_iff_isDissection.mp hD).2 _ hdiag hnot
  have hye := (mem_regionVertices.mp hy).2 e he
  have hec : ¬Crosses c e := by
    rcases hc with hc | hc
    · exact hD.isDissection.not_crosses hc he
    · simp only [isRootSide_iff] at hc
      simp only [crosses_iff, Fin.lt_def]
      omega
  simp only [crosses_iff] at hcr hec
  grind

/-- A triangulation of an `N`-gon has `N - 3` diagonals. -/
theorem IsTriangulation.card_add_three (hD : IsTriangulation N D) (hN : 3 ≤ N) : #D + 3 = N := by
  have : NeZero N := ⟨by omega⟩
  have h := sum_card_regionVertices hD.isDissection
  rw [sum_congr rfl fun c hc ↦ hD.card_regionVertices hN (mem_filter.mp hc).2, sum_const,
    card_filter_mem_or_isRootSide hD.isDissection, smul_eq_mul] at h
  omega

/-- A dissection of an `N`-gon with at least `N - 3` diagonals is a triangulation. -/
theorem IsDissection.isTriangulation_of_le_card_add_three (hD : IsDissection N D)
    (hN : N ≤ #D + 3) :
    IsTriangulation N D := by
  refine isTriangulation_iff_isDissection.mpr ⟨hD, fun d hd hdD ↦ ?_⟩
  by_contra! h
  have h' := (isDissection_insert_iff.mpr ⟨hD, hd, h⟩).card_add_three_le (by
    have := (isDiagonal_iff d).mp hd
    have := d.2.isLt
    omega)
  rw [card_insert_of_notMem hdD] at h'
  omega

/-- **Triangulations are the dissections into triangles** (Stanley, *Catalan Numbers*,
Theorem 1.5.1, p. 8): for `N ≥ 3`, a set of diagonals of an `N`-gon is a maximal set of pairwise
noncrossing diagonals exactly when it is a dissection in which every region has three sides. -/
theorem isTriangulation_iff_card_regionVertices (hN : 3 ≤ N) :
    IsTriangulation N D ↔
      IsDissection N D ∧ ∀ c, c ∈ D ∨ IsRootSide N c → #(regionVertices D c) = 3 := by
  refine ⟨fun h ↦ ⟨h.isDissection, fun c hc ↦ h.card_regionVertices hN hc⟩, fun ⟨hD, h⟩ ↦ ?_⟩
  have : NeZero N := ⟨by omega⟩
  have hsum := sum_card_regionVertices hD
  rw [sum_congr rfl fun c hc ↦ h c (mem_filter.mp hc).2, sum_const,
    card_filter_mem_or_isRootSide hD, smul_eq_mul] at hsum
  exact hD.isTriangulation_of_le_card_add_three (by omega)

end Polygon

end TauCeti
