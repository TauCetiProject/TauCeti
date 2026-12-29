/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Region.Basic
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Convex.Star
import TauCeti.Combinatorics.Tiling.Lozenge.Region.Topology
import TauCeti.Combinatorics.Tiling.Lozenge.Tiling

/-!
# The hexagon with sides `a, b, c, a, b, c`

View the box `[0, a] × [0, b] × [0, c]` of unit cubes along the diagonal `(1, 1, 1)`: the linear
map `(i, j, k) ↦ i e₁ + j e₂ - k e₃ = (i - k, j - k)` projects its lattice points onto a set of
vertices of the triangular lattice, and `hexRegion a b c` is the region spanned by these vertices.
Its lozenge tilings correspond to the stacks of unit cubes in a corner of the box, that is, to the
plane partitions with at most `a` rows, at most `b` columns and entries at most `c`.

The region is nonempty exactly when at least two of the sides are positive. When all three are, it
is a hexagon; when exactly one of them is zero, two opposite sides of the hexagon shrink to points
and it is a parallelogram.

## Main definitions

* `TauCeti.hexVertices`: the vertices `(x, y)` with `-c ≤ x ≤ a`, `-c ≤ y ≤ b` and
  `-b ≤ x - y ≤ a`.
* `TauCeti.hexRegion`: the region spanned by `hexVertices a b c`.

## Main statements

* `TauCeti.hexVertices_eq_image`: `hexVertices a b c` is the projection of the box.
* `TauCeti.mk_zero_mem_interiorEdges_hexRegion`, `TauCeti.mk_one_mem_interiorEdges_hexRegion`,
  `TauCeti.mk_two_mem_interiorEdges_hexRegion`: the interior edges of the region, by direction.
* `TauCeti.ncard_hexRegion`: the region has `2 (ab + bc + ca)` faces.
* `TauCeti.regionUnion_hexRegion`: if the region is nonempty, the union of its faces is the convex
  hull of the six corners `(a - c, -c)`, `(-c, -c)`, `(-c, b - c)`, `(0, b)`, `(a, b)`, `(a, 0)`.
* `TauCeti.boundaryEdges_hexRegion`: if the region is nonempty, its boundary edges are the unit
  segments of the six sides between consecutive corners, which have `a`, `b`, `c`, `a`, `b`, `c` of
  them in this cyclic order.

## References

* J. Propp, *Enumeration of tilings*, in: M. Bóna (ed.), *Handbook of Enumerative Combinatorics*,
  CRC Press (2015), p. 545.
* D. M. Bressoud, *Proofs and Confirmations: The Story of the Alternating Sign Matrix Conjecture*,
  Cambridge University Press (1999), Chapter 3.
-/

public section

namespace TauCeti

variable {a b c : ℕ}

/-- The lattice points of the hexagon with sides `a, b, c, a, b, c`: the vertices `(x, y)` with
`-c ≤ x ≤ a`, `-c ≤ y ≤ b` and `-b ≤ x - y ≤ a`. -/
def hexVertices (a b c : ℕ) : Set (ℤ × ℤ) :=
  {u | (-c ≤ u.1 ∧ u.1 ≤ a) ∧ (-c ≤ u.2 ∧ u.2 ≤ b) ∧ (-b ≤ u.1 - u.2 ∧ u.1 - u.2 ≤ a)}

@[simp] theorem mem_hexVertices {u : ℤ × ℤ} : u ∈ hexVertices a b c ↔
    (-c ≤ u.1 ∧ u.1 ≤ a) ∧ (-c ≤ u.2 ∧ u.2 ≤ b) ∧ (-b ≤ u.1 - u.2 ∧ u.1 - u.2 ≤ a) := Iff.rfl

/-- The lattice points of the hexagon are the images of the lattice points of the box
`[0, a] × [0, b] × [0, c]` under the projection `(i, j, k) ↦ (i - k, j - k)` along `(1, 1, 1)`. -/
theorem hexVertices_eq_image (a b c : ℕ) : hexVertices a b c =
    (fun p : ℕ × ℕ × ℕ => ((p.1 - p.2.2 : ℤ), (p.2.1 - p.2.2 : ℤ))) '' Set.Iic (a, b, c) := by
  ext ⟨x, y⟩
  simp only [mem_hexVertices, Set.mem_image, Set.mem_Iic, Prod.le_def, Prod.ext_iff, Prod.exists]
  constructor
  · -- the lowest point of the box above `(x, y)` has height `max 0 (max (-x) (-y))`
    intro h
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_max_left 0 (max (-x) (-y)))
    exact ⟨(x + k).toNat, (y + k).toNat, k, by omega, by omega⟩
  · rintro ⟨i, j, k, h, rfl, rfl⟩
    omega

theorem finite_hexVertices (a b c : ℕ) : (hexVertices a b c).Finite :=
  (Set.finite_Icc ((-c, -c) : ℤ × ℤ) (a, b)).subset fun _ hu =>
    have ⟨hx, hy, _⟩ := mem_hexVertices.1 hu
    ⟨⟨hx.1, hy.1⟩, ⟨hx.2, hy.2⟩⟩

/-- The hexagon with sides `a, b, c, a, b, c`: the region spanned by `hexVertices a b c`. -/
def hexRegion (a b c : ℕ) : Set TriFace := facesOf (hexVertices a b c)

theorem hexRegion_def (a b c : ℕ) : hexRegion a b c = facesOf (hexVertices a b c) := (rfl)

/-- A face lies in the hexagon exactly when its base vertex `(x, y)` and its diagonal index `d`
satisfy `-c ≤ x < a`, `-c ≤ y < b` and `-b ≤ d < a`. -/
@[simp] theorem mem_hexRegion {f : TriFace} : f ∈ hexRegion a b c ↔
    (-c ≤ f.v.1 ∧ f.v.1 < a) ∧ (-c ≤ f.v.2 ∧ f.v.2 < b) ∧
      (-b ≤ f.diagIndex ∧ f.diagIndex < a) := by
  obtain ⟨⟨x, y⟩, _ | _⟩ := f <;>
    simp [hexRegion_def, mem_facesOf, or_imp, forall_and] <;> omega

theorem finite_hexRegion (a b c : ℕ) : (hexRegion a b c).Finite :=
  (finite_hexVertices a b c).facesOf

/-- The interior edges of direction `e₁` of the hexagon are those with initial vertex `(x, y)`
satisfying `-c ≤ x < a`, `-c < y < b` and `-b ≤ x - y < a`. -/
@[simp] theorem mk_zero_mem_interiorEdges_hexRegion {v : ℤ × ℤ} :
    ⟨v, 0⟩ ∈ interiorEdges (hexRegion a b c) ↔ (-c ≤ v.1 ∧ v.1 < a) ∧ (-c < v.2 ∧ v.2 < b) ∧
      (-b ≤ v.1 - v.2 ∧ v.1 - v.2 < a) := by
  simp [mem_interiorEdges_iff]
  omega

/-- The interior edges of direction `e₂` of the hexagon are those with initial vertex `(x, y)`
satisfying `-c < x < a`, `-c ≤ y < b` and `-b < x - y ≤ a`. -/
@[simp] theorem mk_one_mem_interiorEdges_hexRegion {v : ℤ × ℤ} :
    ⟨v, 1⟩ ∈ interiorEdges (hexRegion a b c) ↔ (-c < v.1 ∧ v.1 < a) ∧ (-c ≤ v.2 ∧ v.2 < b) ∧
      (-b < v.1 - v.2 ∧ v.1 - v.2 ≤ a) := by
  simp [mem_interiorEdges_iff]
  omega

/-- The interior edges of direction `e₃` of the hexagon are those with initial vertex `(x, y)`
satisfying `-c ≤ x < a`, `-c ≤ y < b` and `-b < x - y < a`. -/
@[simp] theorem mk_two_mem_interiorEdges_hexRegion {v : ℤ × ℤ} :
    ⟨v, 2⟩ ∈ interiorEdges (hexRegion a b c) ↔ (-c ≤ v.1 ∧ v.1 < a) ∧ (-c ≤ v.2 ∧ v.2 < b) ∧
      (-b < v.1 - v.2 ∧ v.1 - v.2 < a) := by
  simp [mem_interiorEdges_iff]
  omega

/-! ### The number of faces -/

/-- The inner edges of the lozenges seen on the empty box: its floor, tiled by `a b` lozenges of
direction `e₃`, and its two back walls, tiled by `b c` lozenges of direction `e₁` and `a c` of
direction `e₂`. -/
private def emptyBoxEdge (a b c : ℕ) : Fin a × Fin b ⊕ Fin b × Fin c ⊕ Fin a × Fin c → TriEdge :=
  Sum.elim (fun p => ⟨(p.1, p.2), 2⟩) <|
    Sum.elim (fun p => ⟨(-p.2 - 1, p.1 - p.2), 0⟩) fun p => ⟨(p.1 - p.2, -p.2 - 1), 1⟩

private theorem emptyBoxEdge_injective (a b c : ℕ) : Function.Injective (emptyBoxEdge a b c) := by
  rintro (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩) (⟨i', j'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩) h <;>
    simp [emptyBoxEdge, Fin.ext_iff] at h ⊢ <;> omega

private theorem mem_range_emptyBoxEdge {x y : ℤ} {k : Fin 3} :
    (⟨(x, y), k⟩ : TriEdge) ∈ Set.range (emptyBoxEdge a b c) ↔
      (k = 2 ∧ 0 ≤ x ∧ x < a ∧ 0 ≤ y ∧ y < b) ∨
      (k = 0 ∧ -c ≤ x ∧ x < 0 ∧ 0 < y - x ∧ y - x ≤ b) ∨
      (k = 1 ∧ -c ≤ y ∧ y < 0 ∧ 0 < x - y ∧ x - y ≤ a) := by
  simp only [emptyBoxEdge, Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Prod.exists,
    TriEdge.mk.injEq, Prod.mk.injEq, Fin.exists_iff]
  refine or_congr ⟨?_, fun h => ⟨x.toNat, by omega, y.toNat, by omega, by omega⟩⟩ <| or_congr
    ⟨?_, fun h => ⟨(y - x - 1).toNat, by omega, (-x - 1).toNat, by omega, by omega⟩⟩
    ⟨?_, fun h => ⟨(x - y - 1).toNat, by omega, (-y - 1).toNat, by omega, by omega⟩⟩ <;>
  · rintro ⟨i, hi, j, hj, h⟩
    omega

private theorem isTiling_range_emptyBoxEdge (a b c : ℕ) :
    IsTiling (hexRegion a b c) (Set.range (emptyBoxEdge a b c)) := by
  refine isTiling_iff_subset_interiorEdges.2 ⟨?_, ?_⟩
  · rintro ⟨⟨x, y⟩, k⟩ h
    rw [mem_range_emptyBoxEdge] at h
    fin_cases k <;> simp at h ⊢ <;> omega
  · rintro ⟨⟨x, y⟩, _ | _⟩ h <;> rw [TriFace.existsUnique_mem_edges_iff] <;>
      simp [-Set.mem_range, mem_range_emptyBoxEdge, ExistsUnique, Fin.exists_fin_succ,
        Fin.forall_fin_succ] at h ⊢ <;> omega

/-- **The number of faces of the hexagon** with sides `a, b, c, a, b, c` is `2 (ab + bc + ca)`. -/
@[simp] theorem ncard_hexRegion (a b c : ℕ) :
    (hexRegion a b c).ncard = 2 * (a * b + b * c + c * a) := by
  have h := isTiling_range_emptyBoxEdge a b c
  obtain ⟨R, hR⟩ := (finite_hexRegion a b c).exists_finset_coe
  rw [← hR] at h ⊢
  rw [Set.ncard_coe_finset, h.card_eq_two_mul_ncard,
    Set.ncard_range_of_injective (emptyBoxEdge_injective a b c)]
  simp [add_assoc, mul_comm c a]

/-- The hexagon has a face exactly when at least two of its sides `a, b, c` are positive. -/
theorem hexRegion_nonempty_iff : (hexRegion a b c).Nonempty ↔
    (0 < a ∧ 0 < b) ∨ (0 < b ∧ 0 < c) ∨ (0 < c ∧ 0 < a) := by
  rw [← Set.ncard_pos (finite_hexRegion a b c), ncard_hexRegion]
  simp [or_assoc]

/-! ### Corners and sides -/

/-- A point of `ℝ²` lies in the union of the faces of a nonempty hexagon with sides
`a, b, c, a, b, c` exactly when it satisfies the inequalities defining `hexVertices a b c`. -/
theorem mem_regionUnion_hexRegion (h : (hexRegion a b c).Nonempty) {p : ℝ × ℝ} :
    p ∈ regionUnion (hexRegion a b c) ↔
      (-c ≤ p.1 ∧ p.1 ≤ a) ∧ (-c ≤ p.2 ∧ p.2 ≤ b) ∧ (-b ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ a) := by
  simp only [mem_regionUnion, TriFace.mem_triangle_iff, mem_hexRegion]
  constructor
  · rintro ⟨f, ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩, hp⟩
    rw [← Int.add_one_le_iff] at h₂ h₄ h₆
    have h₁' : (-c : ℝ) ≤ f.v.1 := mod_cast h₁
    have h₂' : (f.v.1 + 1 : ℝ) ≤ a := mod_cast h₂
    have h₃' : (-c : ℝ) ≤ f.v.2 := mod_cast h₃
    have h₄' : (f.v.2 + 1 : ℝ) ≤ b := mod_cast h₄
    have h₅' : (-b : ℝ) ≤ f.diagIndex := mod_cast h₅
    have h₆' : (f.diagIndex + 1 : ℝ) ≤ a := mod_cast h₆
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩
    have hpos := hexRegion_nonempty_iff.1 h
    obtain ⟨x, hx, hxp, hxa⟩ := exists_int_le_le_add_one (m := -c) (n := a) (t := p.1) (by omega)
      (mod_cast h₁) (mod_cast h₂)
    obtain ⟨y, hy, hyp, hyb⟩ := exists_int_le_le_add_one (m := -c) (n := b) (t := p.2) (by omega)
      (mod_cast h₃) (mod_cast h₄)
    -- `p` lies in the unit square with corner `(x, y)`; take the black half when `p` is above its
    -- diagonal, or on it when the white half sticks out of the hexagon
    have hxy : -b ≤ x - y ∧ x - y ≤ a := by
      constructor <;> by_contra! hlt
      · have hlt' : (x - y + 1 : ℝ) ≤ -b := mod_cast hlt
        have := hxa (by linarith)
        omega
      · have hlt' : (a + 1 : ℝ) ≤ x - y := mod_cast hlt
        have := hyb (by linarith)
        omega
    by_cases hd : p.1 - p.2 < x - y ∨ x - y = a
    · have hb : -b < x - y := by
        rcases hd with hd | hd
        · exact_mod_cast h₅.trans_lt hd
        · omega
      have hle : p.1 - p.2 ≤ x - y := hd.elim le_of_lt fun hd => h₆.trans (mod_cast hd.ge)
      refine ⟨⟨(x, y), false⟩, ⟨hx, hy, ?_⟩, hxp.1, hxp.2, hyp.1, hyp.2, ?_⟩ <;>
        rw [TriFace.diagIndex_mk_false]
      · omega
      · push_cast
        constructor <;> linarith
    · rw [not_or, not_lt] at hd
      refine ⟨⟨(x, y), true⟩, ⟨hx, hy, ?_⟩, hxp.1, hxp.2, hyp.1, hyp.2, ?_⟩ <;>
        rw [TriFace.diagIndex_mk_true]
      · omega
      · push_cast
        constructor <;> linarith

/-- The vertices of a nonempty hexagon with sides `a, b, c, a, b, c` are all of
`hexVertices a b c`. -/
theorem regionVertices_hexRegion (h : (hexRegion a b c).Nonempty) :
    regionVertices (hexRegion a b c) = hexVertices a b c := by
  refine (regionVertices_facesOf_subset _).antisymm fun u hu => ?_
  have hu' : latticeToReal u ∈ regionUnion (hexRegion a b c) := by
    rw [mem_regionUnion_hexRegion h, latticeToReal_fst, latticeToReal_snd]
    exact_mod_cast mem_hexVertices.1 hu
  obtain ⟨f, hf, huf⟩ := mem_regionUnion.1 hu'
  rw [TriFace.mem_triangle_iff] at huf
  refine mem_regionVertices.2 ⟨f, hf, f.mem_vertices_iff u |>.2 ?_⟩
  simp only [latticeToReal_fst, latticeToReal_snd] at huf
  norm_cast at huf
  tauto

/-- A convex set containing the corners of the hexagon contains every point satisfying its
inequalities. -/
private theorem mem_of_corners_mem {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {a b c : ℝ} {p : ℝ × ℝ}
    (k₁ : (a - c, -c) ∈ K) (k₂ : (-c, -c) ∈ K) (k₃ : (-c, b - c) ∈ K) (k₄ : (0, b) ∈ K)
    (k₅ : (a, b) ∈ K) (k₆ : (a, 0) ∈ K) (h₁ : -c ≤ p.1 ∧ p.1 ≤ a) (h₂ : -c ≤ p.2 ∧ p.2 ≤ b)
    (h₃ : -b ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ a) : p ∈ K := by
  -- `K` contains the point `v + t • w` of the segment from `v` to `v + n • w`
  have mem_of_eq_add_smul {v v' q : ℝ × ℝ} (hv : v ∈ K) (hv' : v' ∈ K) (w : ℝ × ℝ) (n t : ℝ)
      (ht : 0 ≤ t ∧ t ≤ n) (h' : v' = v + n • w) (h : q = v + t • w) : q ∈ K :=
    h ▸ (hK.starConvex hv).add_smul_mem_of_le (h' ▸ hv') ht.1 ht.2
  -- the ends `(l, p.2)` and `(r, p.2)` of the horizontal section through `p` lie on the sides
  have hl : ∃ l, l ≤ p.1 ∧ (l, p.2) ∈ K := by
    rcases le_total p.2 (b - c) with hy | hy
    · exact ⟨-c, h₁.1, mem_of_eq_add_smul k₂ k₃ (0, 1) b (p.2 + c)
        ⟨by linarith, by linarith⟩ (by ext <;> simp; ring) (by ext <;> simp)⟩
    · exact ⟨p.2 - b, by linarith, mem_of_eq_add_smul k₃ k₄ (1, 1) c (p.2 + c - b)
        ⟨by linarith, by linarith⟩ (by ext <;> simp) (by ext <;> simp; ring)⟩
  have hr : ∃ r, p.1 ≤ r ∧ (r, p.2) ∈ K := by
    rcases le_total p.2 0 with hy | hy
    · exact ⟨p.2 + a, by linarith, mem_of_eq_add_smul k₁ k₆ (1, 1) c (p.2 + c)
        ⟨by linarith, by linarith⟩ (by ext <;> simp) (by ext <;> simp; ring)⟩
    · exact ⟨a, h₁.2, mem_of_eq_add_smul k₆ k₅ (0, 1) b p.2
        ⟨by linarith, by linarith⟩ (by ext <;> simp) (by ext <;> simp)⟩
  obtain ⟨l, hl, hlK⟩ := hl
  obtain ⟨r, hr, hrK⟩ := hr
  exact mem_of_eq_add_smul hlK hrK (1, 0) (r - l) (p.1 - l) ⟨by linarith, by linarith⟩
    (by ext <;> simp) (by ext <;> simp)

/-- **The corners of the hexagon.** The union of the faces of a nonempty hexagon with sides
`a, b, c, a, b, c` is the convex hull of its corners `(a - c, -c)`, `(-c, -c)`, `(-c, b - c)`,
`(0, b)`, `(a, b)` and `(a, 0)`. -/
theorem regionUnion_hexRegion (h : (hexRegion a b c).Nonempty) :
    regionUnion (hexRegion a b c) = convexHull ℝ
      {((a - c, -c) : ℝ × ℝ), ((-c, -c) : ℝ × ℝ), ((-c, b - c) : ℝ × ℝ), ((0, b) : ℝ × ℝ),
        ((a, b) : ℝ × ℝ), ((a, 0) : ℝ × ℝ)} := by
  ext p
  rw [mem_regionUnion_hexRegion h]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ => ?_, fun hp => convexHull_min (t := {p : ℝ × ℝ |
    (-c ≤ p.1 ∧ p.1 ≤ a) ∧ (-c ≤ p.2 ∧ p.2 ≤ b) ∧ (-b ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ a)}) ?_ ?_ hp⟩
  · refine mem_of_corners_mem (convex_convexHull ℝ _) ?_ ?_ ?_ ?_ ?_ ?_ h₁ h₂ h₃ <;>
      exact subset_convexHull ℝ _ (by simp)
  · simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq]
    have : (0 : ℝ) ≤ a ∧ (0 : ℝ) ≤ b ∧ (0 : ℝ) ≤ c :=
      ⟨a.cast_nonneg, b.cast_nonneg, c.cast_nonneg⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · exact ((convex_Icc (-c : ℝ) a).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter <|
      ((convex_Icc (-c : ℝ) b).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).inter
        ((convex_Icc (-b : ℝ) a).linear_preimage (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ))

/-- **The sides of the hexagon.** The boundary edges of a nonempty hexagon with sides
`a, b, c, a, b, c` are, in cyclic order,

* the `a` edges of direction `e₁` from `(-c, -c)` to `(a - c, -c)`,
* the `b` edges of direction `e₂` from `(-c, -c)` to `(-c, b - c)`,
* the `c` edges of direction `e₃` from `(-c, b - c)` to `(0, b)`,
* the `a` edges of direction `e₁` from `(0, b)` to `(a, b)`,
* the `b` edges of direction `e₂` from `(a, 0)` to `(a, b)`,
* the `c` edges of direction `e₃` from `(a - c, -c)` to `(a, 0)`. -/
theorem boundaryEdges_hexRegion (h : (hexRegion a b c).Nonempty) :
    boundaryEdges (hexRegion a b c) =
      (fun x : ℤ => ⟨(x, -c), 0⟩) '' Set.Ico (-c) (a - c) ∪
      (fun y : ℤ => ⟨(-c, y), 1⟩) '' Set.Ico (-c) (b - c) ∪
      (fun x : ℤ => ⟨(x, x + b), 2⟩) '' Set.Ico (-c) 0 ∪
      (fun x : ℤ => ⟨(x, b), 0⟩) '' Set.Ico 0 a ∪
      (fun y : ℤ => ⟨(a, y), 1⟩) '' Set.Ico 0 b ∪
      (fun y : ℤ => ⟨(y + a, y), 2⟩) '' Set.Ico (-c) 0 := by
  have h := hexRegion_nonempty_iff.1 h
  ext ⟨⟨x, y⟩, k⟩
  fin_cases k <;> simp [mem_boundaryEdges_iff] <;> omega

end TauCeti
