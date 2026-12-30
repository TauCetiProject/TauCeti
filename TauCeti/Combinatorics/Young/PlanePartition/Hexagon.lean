/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Region.Height.Basic
public import TauCeti.Combinatorics.Tiling.Lozenge.Region.Hexagon
public import TauCeti.Combinatorics.Young.PlanePartition.Box
public import TauCeti.Combinatorics.Young.PlanePartition.LozengeTiling
import TauCeti.Combinatorics.Tiling.Lozenge.FiniteChange
import TauCeti.Combinatorics.Young.PlanePartition.MacMahon

/-!
# Plane partitions in a box are lozenge tilings of a hexagon

The lozenges seen on a plane partition `π` in the `a × b × c` box
(`TauCeti.PlanePartition.boxTiling`) form a tiling of the hexagon with sides `a, b, c, a, b, c`
(`TauCeti.hexRegion`), and every tiling of the hexagon by lozenges is obtained from exactly one such
`π`. With MacMahon's box formula this counts the tilings of the hexagon.

A tiling of the hexagon extends to a tiling of the plane by the lozenges which the empty plane
partition shows outside the hexagon. The height function of the extension gives the surface of a
stack of cubes in the box, and the plane partition is read off from it.

## Main results

* `TauCeti.PlanePartition.IsInBox.isTiling_boxTiling`: the lozenges seen on a plane partition in
  the box tile the hexagon.
* `TauCeti.PlanePartition.IsInBox.tilingOfHeightOn_lozengeHeight`: this tiling is the tiling of the
  hexagon given by the height function of the plane partition.
* `TauCeti.PlanePartition.boxTiling_bijOn`: **plane partitions in a box correspond bijectively to
  the lozenge tilings of a hexagon**.
* `TauCeti.card_isTiling_hexRegion_mul_prod`: the number of lozenge tilings of a hexagon.

## References

* J. Propp, *Enumeration of tilings*, in: M. Bóna (ed.), *Handbook of Enumerative Combinatorics*,
  CRC Press (2015), p. 545.
* D. M. Bressoud, *Proofs and Confirmations: The Story of the Alternating Sign Matrix Conjecture*,
  Cambridge University Press (1999), Chapter 3.
-/

public section

open Finset

namespace TauCeti

namespace PlanePartition

variable {π : PlanePartition} {a b c : ℕ} {M : Set TriEdge}

/-! ### The tiling of the hexagon given by a plane partition -/

/-- If the entries of `π` are at most `c`, then the lozenges of `π.boxTiling a b c` lie in the
hexagon with sides `a, b, c, a, b, c`, whatever the numbers of rows and columns of `π` are. -/
theorem boxTiling_subset_interiorEdges (h : π.maxPart ≤ c) :
    π.boxTiling a b c ⊆ interiorEdges (hexRegion a b c) := by
  rintro ⟨v, d⟩ he
  obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  · obtain ⟨i, hi, j, hj, k, hk, -, -, rfl⟩ := mk_zero_mem_boxTiling.1 he
    rw [mk_zero_mem_interiorEdges_hexRegion]
    omega
  · obtain ⟨i, hi, j, hj, k, hk, -, -, rfl⟩ := mk_one_mem_boxTiling.1 he
    rw [mk_one_mem_interiorEdges_hexRegion]
    omega
  · obtain ⟨i, hi, j, hj, rfl⟩ := mk_two_mem_boxTiling.1 he
    have := (π.apply_le_maxPart (i, j)).trans h
    rw [mk_two_mem_interiorEdges_hexRegion]
    omega

/-- **The lozenges seen on a plane partition in the `a × b × c` box tile the hexagon** with sides
`a, b, c, a, b, c`. -/
theorem IsInBox.isTiling_boxTiling (h : π.IsInBox a b c) :
    IsTiling (hexRegion a b c) (π.boxTiling a b c) := by
  obtain ⟨ha, hb, hc⟩ := isInBox_def.1 h
  have hsub := boxTiling_subset_interiorEdges (a := a) (b := b) hc
  have hcard := ncard_hexRegion a b c
  obtain ⟨R, hR⟩ := (finite_hexRegion a b c).exists_finset_coe
  rw [← hR] at hsub hcard ⊢
  rw [isTiling_iff_card_eq_two_mul_ncard hsub (π.pairwiseDisjoint_faces_boxTiling a b c),
    ncard_boxTiling ha hb, ← Set.ncard_coe_finset, hcard]

/-- The tiling of the hexagon given by the height function of a plane partition in the box consists
of the lozenges seen on the plane partition. -/
theorem IsInBox.tilingOfHeightOn_lozengeHeight (h : π.IsInBox a b c) :
    tilingOfHeightOn (hexRegion a b c) π.lozengeHeight = π.boxTiling a b c :=
  (π.isHeightFunction_lozengeHeight.isHeightFunctionOn _).tilingOfHeightOn_eq_of_subset
    h.isTiling_boxTiling.isFreeTiling (π.boxTiling_subset_tilingOfHeight a b c)

/-! ### The plane partition given by a tiling of the hexagon -/

/-- A tiling of the hexagon is contained in the plane tiling of a height function which, on three
half-planes meeting the hexagon only in its boundary, is the height function of the empty plane
partition. -/
private theorem exists_isHeightFunction_of_isTiling (hM : IsTiling (hexRegion a b c) M) :
    ∃ H, IsHeightFunction H ∧ M ⊆ tilingOfHeight H ∧
      ∀ x y : ℤ, a ≤ x ∨ b ≤ y ∨ y ≤ -c → H (x, y) = min (min x y) 0 := by
  have h₀ := (isInBox_zero (a := a) (b := b) (c := c)).isTiling_boxTiling
  have hH₀ := isHeightFunction_lozengeHeight 0
  have hM₀ := hH₀.isTiling_tilingOfHeight
  -- extend `M` by the lozenges seen on the empty plane partition outside the hexagon
  set M' := tilingOfHeight (lozengeHeight 0) \ boxTiling a b c 0 ∪ M
  have hM' : IsTiling Set.univ M' :=
    hM₀.sdiff_union h₀ hM (boxTiling_subset_tilingOfHeight 0 a b c)
  -- the two plane tilings agree on the edges which are not interior edges of the hexagon, so the
  -- difference of their height functions is constant on the three half-planes
  have hmem {e : TriEdge} (he : e ∉ interiorEdges (hexRegion a b c)) :
      e ∉ symmDiff M' (tilingOfHeight (lozengeHeight 0)) := by
    have h₁ : e ∉ boxTiling a b c 0 := fun h => he (h₀.subset_interiorEdges h)
    have h₂ : e ∉ M := fun h => he (hM.subset_interiorEdges h)
    simp only [M', Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff]
    tauto
  refine ⟨fun v => tilingHeight M' v + -tilingHeight M' (a, b),
    hM'.isHeightFunction_tilingHeight.add_const _, ?_, fun x y hxy => ?_⟩
  · rw [tilingOfHeight_add_const, hM'.tilingOfHeight_tilingHeight]
    exact Set.subset_union_right
  · have := hM'.tilingHeight_sub_eq_of_forall_notMem_symmDiff hM₀
      (X := Set.Ici a) (Y := Set.Ici b ∪ Set.Iic (-c)) (x₀ := a) (y₀ := b)
      (fun x hx y => hmem fun he => (mk_one_mem_interiorEdges_hexRegion.1 he).1.2.not_ge hx)
      (fun y hy x => hmem fun he => (mk_zero_mem_interiorEdges_hexRegion.1 he).2.1.elim
        fun h₁ h₂ => hy.elim h₂.not_ge h₁.not_ge)
      Set.self_mem_Ici (.inl Set.self_mem_Ici) hxy
    rw [hH₀.tilingHeight_tilingOfHeight (by simp)] at this
    simp only [lozengeHeight_zero] at this
    dsimp only
    omega

/-- On the vertices of the hexagon, a height function which is that of the empty plane partition on
the three half-planes of `exists_isHeightFunction_of_isTiling` lies between the height functions of
the full box and of the empty plane partition. -/
private theorem height_mem_Icc {H : ℤ × ℤ → ℤ} (hH : IsHeightFunction H)
    (hbd : ∀ x y : ℤ, a ≤ x ∨ b ≤ y ∨ y ≤ -c → H (x, y) = min (min x y) 0) {x y : ℤ}
    (hv : (x, y) ∈ hexVertices a b c) :
    H (x, y) ∈ Set.Icc (max (-c : ℤ) (max (x - a) (y - b))) (min (min x y) 0) := by
  have hle (x' y' : ℤ) (h : a ≤ x' ∨ b ≤ y' ∨ y' ≤ -c) :
      H (x, y) ≤ min (min x' y') 0 + max (x - x') (max (y - y') 0) :=
    hbd x' y' h ▸ hH.le_add_max (x', y') (x, y)
  have hge (x' y' : ℤ) (h : a ≤ x' ∨ b ≤ y' ∨ y' ≤ -c) :
      min (min x' y') 0 ≤ H (x, y) + max (x' - x) (max (y' - y) 0) :=
    hbd x' y' h ▸ hH.le_add_max (x, y) (x', y')
  simp only [mem_hexVertices] at hv
  refine ⟨max_le ?_ (max_le ?_ ?_), le_min (le_min ?_ ?_) ?_⟩
  · have := hge x (-c) (by simp)
    omega
  · have := hge a (max y 0) (by simp)
    omega
  · have := hge (max x 0) b (by simp)
    omega
  · have := hle x b (by simp)
    omega
  · have := hle a y (by simp)
    omega
  · have := hle a b (by simp)
    omega

/-- On the vertices of the hexagon, a height function as in `height_mem_Icc` is the height function
of a plane partition in the box. -/
private theorem exists_isInBox_eqOn_lozengeHeight {H : ℤ × ℤ → ℤ} (hH : IsHeightFunction H)
    (hbd : ∀ x y : ℤ, a ≤ x ∨ b ≤ y ∨ y ≤ -c → H (x, y) = min (min x y) 0) :
    ∃ π : PlanePartition, π.IsInBox a b c ∧ Set.EqOn H π.lozengeHeight (hexVertices a b c) := by
  -- the cubes of the box below the surface
  let s : Finset (ℕ × ℕ × ℕ) := {p ∈ range a ×ˢ range b ×ˢ range c |
    H ((p.1 : ℤ) - p.2.2, (p.2.1 : ℤ) - p.2.2) < -p.2.2}
  have hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ)) := by
    rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ ⟨hi, hj, hk⟩ h
    have := hH.le_add_max (i - k, j - k) (i' - k', j' - k')
    simp only [s, coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h hi hj hk ⊢
    omega
  have hlt (i j k : ℕ) : k < ofSolid s hs (i, j) ↔
      (i < a ∧ j < b ∧ k < c) ∧ H ((i : ℤ) - k, (j : ℤ) - k) < -k := by
    simp [s]
  refine ⟨ofSolid s hs, isInBox_iff_solid_subset.2 (by simp [s]), fun ⟨x, y⟩ hv => ?_⟩
  obtain ⟨hge, hle⟩ := height_mem_Icc hH hbd hv
  refine eq_of_forall_le_iff fun m => ?_
  by_cases h : m ≤ x ∧ m ≤ y ∧ m ≤ 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -k := ⟨(-m).toNat, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, x = i - k := ⟨(x + k).toNat, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, y = j - k := ⟨(y + k).toNat, by omega⟩
    have := hlt i j k
    rw [neg_le_lozengeHeight_iff]
    omega
  · refine iff_of_false (by omega) fun h' => h ?_
    have := le_lozengeHeight_iff.1 h'
    exact ⟨this.1, this.2.1, by omega⟩

/-- **Plane partitions in a box are lozenge tilings of a hexagon.** Sending a plane partition to the
lozenges seen on it is a bijection from the plane partitions with at most `a` rows, at most `b`
columns and entries at most `c` onto the lozenge tilings of the hexagon with sides
`a, b, c, a, b, c`. -/
theorem boxTiling_bijOn (a b c : ℕ) :
    Set.BijOn (boxTiling a b c) {π | π.IsInBox a b c} {M | IsTiling (hexRegion a b c) M} := by
  refine ⟨fun π hπ => hπ.isTiling_boxTiling, (injOn_boxTiling a b c).mono fun π hπ => ?_,
    fun M hM => ?_⟩
  · exact (isInBox_def.1 hπ).imp_right And.left
  obtain ⟨H, hH, hMH, hbd⟩ := exists_isHeightFunction_of_isTiling hM
  obtain ⟨π, hπ, hHπ⟩ := exists_isInBox_eqOn_lozengeHeight hH hbd
  have hEq : Set.EqOn H π.lozengeHeight (regionVertices (hexRegion a b c)) :=
    hHπ.mono (hexRegion_def a b c ▸ regionVertices_facesOf_subset _)
  refine ⟨π, hπ, ?_⟩
  rw [← hπ.tilingOfHeightOn_lozengeHeight, ← tilingOfHeightOn_congr hEq,
    (hH.isHeightFunctionOn _).tilingOfHeightOn_eq_of_subset hM.isFreeTiling hMH]

end PlanePartition

/-- **The number of lozenge tilings of a hexagon.** The number of lozenge tilings of the hexagon
with sides `a, b, c, a, b, c`, times `∏_(i < a) ∏_(j < b) (i + j + 1)`, is
`∏_(i < a) ∏_(j < b) (i + j + c + 1)`. -/
theorem card_isTiling_hexRegion_mul_prod (a b c : ℕ) :
    Nat.card {M : Set TriEdge // IsTiling (hexRegion a b c) M} *
        ∏ i ∈ range a, ∏ j ∈ range b, (i + j + 1) =
      ∏ i ∈ range a, ∏ j ∈ range b, (i + j + c + 1) := by
  rw [← PlanePartition.card_isInBox_mul_prod]
  exact congrArg (· * _) (Nat.card_congr (PlanePartition.boxTiling_bijOn a b c).equiv).symm

end TauCeti
