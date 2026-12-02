/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Region.Height.Lattice
public import TauCeti.Combinatorics.Tiling.Lozenge.Region.Height.Boundary
public import TauCeti.Combinatorics.Tiling.Lozenge.Region.BoundaryConnected

/-!
# Flip connectivity of lozenge tilings

Let `R` be a finite region and `H`, `H'` height functions on `R` that agree on the boundary
vertices `∂R`, the free tiling of `H` being a tiling of `R`. Then so is the free tiling of `H'`,
and the two tilings are joined by finitely many flips. In particular they have the same number of
lozenges of each type.

The proof descends. Suppose first that `H' ≤ H` on the vertices of `R`. If `H ≠ H'` there, choose
a vertex `v` at which `H − H'` is maximal, among those one at which `3 H(v) − (v₁ + v₂)` is
maximal. Then `H(v) > H'(v)`, so `v` is not a boundary vertex and the six faces round `v` lie in
`R`. Along a positive direction `e_k`, if `H` rose by one from `v` to `v + e_k`, then `H − H'`
would not drop (`H'` rises by at most one), so by maximality it would stay the same, and `v + e_k`
would have a larger value of `3 H − (x + y)`; and if `H` did not drop from `v` to `v − e_k`, then
neither would `H − H'` (`H'` does not rise), and `v − e_k` would again have a larger value of
`3 H − (x + y)`. Hence
`H(v + e_k) = H(v) = H(v − e_k) + 1` for `k = 1, 2, 3`: the free tiling of `H` contains the three
edges `(v,3)`, `(v−e₁,1)`, `(v−e₂,2)`, and the flip at `v` lowers `H(v)` by one, keeping
`H' ≤ H`. The sum of `H − H'` over the vertices of `R` drops by one, so finitely many flips reach
`H'`. In general, both tilings descend by flips to the tiling of the pointwise minimum `H ⊓ H'`,
which agrees with both on `∂R`, and flips of tilings can be undone.

The hypothesis that the two height functions agree on `∂R` is where the shape of `R` enters. For
a finite simply connected region the boundary graph is connected and every tiling has a height
function on `R`, whose values on `∂R` are then fixed by `R` up to an additive constant. So any two
tilings of a finite simply connected region are joined by finitely many flips. Simple connectivity
cannot be dropped: the ring of twelve faces round a missing face has two tilings, and neither
admits a flip, since no vertex has all six faces in the ring.

## Main statements

* `TauCeti.IsHeightFunctionOn.exists_highFlipEdges_subset_tilingOfHeightOn`: if `H ≤ H'` on the
  boundary of a finite region and `H' < H` somewhere, a flip lowering `H` is available at a vertex
  where `H' < H` whose six faces lie in the region.
* `TauCeti.IsHeightFunctionOn.reflTransGen_isFlip`: **flip connectivity**, the tilings of two
  height functions on a finite region agreeing on `∂R` are joined by finitely many flips.
* `TauCeti.IsHeightFunctionOn.ncard_tilingOfHeightOn_inter_edgesOfDir_eq`: these two tilings have
  the same number of lozenges of each type.
* `TauCeti.IsSimplyConnectedRegion.reflTransGen_isFlip`: **flip connectivity of simply connected
  regions**, any two tilings of a finite simply connected region are joined by finitely many flips.

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Lecture 2, Theorem 2.1 and its proof.
* W. P. Thurston, *Conway's tiling groups*, Amer. Math. Monthly 97 (1990), 757–773.
-/

public section

namespace TauCeti

open Relation

variable {R : Set TriFace} {H H' : ℤ × ℤ → ℤ}

namespace IsHeightFunctionOn

/-- Every positive direction has coordinate sum `1` or `2`. -/
private theorem latticeDir_fst_add_snd_mem (k : Fin 3) :
    1 ≤ (latticeDir k).1 + (latticeDir k).2 ∧ (latticeDir k).1 + (latticeDir k).2 ≤ 2 := by
  fin_cases k <;> simp

/-- **A flip lowering `H` towards `H'`.** Let `R` be finite and `H`, `H'` height functions on `R`
with `H ≤ H'` on the boundary vertices. If `H'(u₀) < H(u₀)` at some vertex `u₀` of `R`, there is a
vertex `v` whose six faces lie in `R`, with `H'(v) < H(v)`, at which the free tiling of `H`
contains `highFlipEdges v`, so that a flip at `v` lowers `H(v)` by one. -/
theorem exists_highFlipEdges_subset_tilingOfHeightOn (hR : R.Finite)
    (hH : IsHeightFunctionOn R H) (hH' : IsHeightFunctionOn R H')
    (hbd : ∀ u ∈ boundaryVertices R, H u ≤ H' u) {u₀ : ℤ × ℤ} (hu₀ : u₀ ∈ regionVertices R)
    (hlt : H' u₀ < H u₀) :
    ∃ v, (vertexFaces v : Set TriFace) ⊆ R ∧ H' v < H v ∧
      highFlipEdges v ⊆ tilingOfHeightOn R H := by
  -- Maximise `H − H'`, then `3 H − (x + y)`, over the vertices of `R`.
  obtain ⟨v, hvs, hmax⟩ := hR.regionVertices.toFinset.exists_max_image
    (fun u => toLex (H u - H' u, 3 * H u - (u.1 + u.2)))
    ⟨u₀, hR.regionVertices.mem_toFinset.2 hu₀⟩
  have hmax' : ∀ u ∈ regionVertices R, H u - H' u < H v - H' v ∨
      H u - H' u = H v - H' v ∧ 3 * H u - (u.1 + u.2) ≤ 3 * H v - (v.1 + v.2) := fun u hu =>
    Prod.Lex.toLex_le_toLex.1 (hmax u (hR.regionVertices.mem_toFinset.2 hu))
  have hpos : H' v < H v := by
    rcases hmax' u₀ hu₀ with h | ⟨h, -⟩ <;> omega
  have hR6 : (vertexFaces v : Set TriFace) ⊆ R :=
    (notMem_boundaryVertices_iff (hR.regionVertices.mem_toFinset.1 hvs)).1 fun hb => by
      have := hbd v hb
      omega
  refine ⟨v, hR6, hpos, (hH.highFlipEdges_subset_tilingOfHeightOn_iff hR6).2 ?_⟩
  have key : ∀ k : Fin 3, H (v + latticeDir k) = H v ∧ H (v - latticeDir k) = H v - 1 := by
    intro k
    have he₁ : (⟨v, k⟩ : TriEdge) ∈ regionEdges R :=
      mem_regionEdges_of_vertexFaces_subset hR6 (TriEdge.mem_endpoints.2 (Or.inl rfl))
    have he₂ : (⟨v - latticeDir k, k⟩ : TriEdge) ∈ regionEdges R :=
      mem_regionEdges_of_vertexFaces_subset hR6
        (TriEdge.mem_endpoints.2 (Or.inr (by simp)))
    have i₁ := isHeightFunctionOn_def.1 hH _ he₁
    have i₂ := isHeightFunctionOn_def.1 hH' _ he₁
    have i₃ := isHeightFunctionOn_def.1 hH _ he₂
    have i₄ := isHeightFunctionOn_def.1 hH' _ he₂
    have m₁ := hmax' _ (mem_regionVertices_of_mem_endpoints he₁
      (TriEdge.mem_endpoints.2 (Or.inr rfl)))
    have m₂ := hmax' _ (mem_regionVertices_of_mem_endpoints he₂
      (TriEdge.mem_endpoints.2 (Or.inl rfl)))
    have hd := latticeDir_fst_add_snd_mem k
    simp only [TriEdge.target_mk, sub_add_cancel] at i₁ i₂ i₃ i₄ m₁
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at m₁ m₂
    constructor <;> omega
  obtain ⟨h₁, h₄⟩ := key 0
  obtain ⟨h₂, h₅⟩ := key 1
  obtain ⟨h₃, h₆⟩ := key 2
  simp only [latticeDir_zero, latticeDir_one, latticeDir_two] at h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- **Descent by flips.** Let `R` be finite and `H`, `H'` height functions on `R` with `H' ≤ H` on
the vertices of `R` and `H = H'` on the boundary vertices, the free tiling of `H` being a tiling of
`R`. Then finitely many flips lead from the free tiling of `H` to that of `H'`. -/
private theorem reflTransGen_isFlip_of_le (hR : R.Finite) (hH : IsHeightFunctionOn R H)
    (hH' : IsHeightFunctionOn R H') (hM : IsTiling R (tilingOfHeightOn R H))
    (hle : ∀ u ∈ regionVertices R, H' u ≤ H u) (hbd : Set.EqOn H H' (boundaryVertices R)) :
    ReflTransGen IsFlip (tilingOfHeightOn R H) (tilingOfHeightOn R H') := by
  set s := hR.regionVertices.toFinset
  have hs : ∀ {u}, u ∈ s ↔ u ∈ regionVertices R := hR.regionVertices.mem_toFinset
  -- Induct on the total excess `∑_{u ∈ V(R)} (H u − H' u)`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∑ u ∈ s, (H u - H' u) = n :=
    ⟨_, (Int.toNat_of_nonneg (Finset.sum_nonneg fun u hu => sub_nonneg.2 (hle u (hs.1 hu)))).symm⟩
  induction n generalizing H with
  | zero =>
    have hEq : Set.EqOn H H' (regionVertices R) := fun u hu => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun u hu => sub_nonneg.2 (hle u (hs.1 hu))).1
        (by exact_mod_cast hn) u (hs.2 hu)
      omega
    rw [tilingOfHeightOn_congr hEq]
  | succ n ih =>
    obtain ⟨u₀, hu₀, hlt⟩ : ∃ u ∈ regionVertices R, H' u < H u := by
      by_contra! h
      have : ∑ u ∈ s, (H u - H' u) ≤ 0 :=
        Finset.sum_nonpos fun u hu => sub_nonpos.2 (h u (hs.1 hu))
      omega
    obtain ⟨v, hR6, hv, hsub⟩ :=
      hH.exists_highFlipEdges_subset_tilingOfHeightOn hR hH' (fun u hu => (hbd hu).le) hu₀ hlt
    obtain ⟨hH₁, hM₁⟩ := hH.update_sub_one hR6 hsub
    have hflip : IsFlipAt v (tilingOfHeightOn R H)
        (tilingOfHeightOn R (Function.update H v (H v - 1))) := isFlipAt_def.2 (Or.inl ⟨hsub, hM₁⟩)
    have hv₀ : (⟨v, true⟩ : TriFace) ∈ vertexFaces v := by simp [vertexFaces_def]
    have hvs : v ∈ s := hs.2 (mem_regionVertices.2 ⟨_, hR6 hv₀, mem_vertexFaces.1 hv₀⟩)
    refine .head hflip.isFlip (ih hH₁ (hflip.isTiling hM) (fun u hu => ?_) (fun u hu => ?_) ?_)
    · rcases eq_or_ne u v with rfl | hne
      · simp only [Function.update_self]
        omega
      · simpa only [Function.update_of_ne hne] using hle u hu
    · have hne : u ≠ v := by
        rintro rfl
        have := hbd hu
        omega
      simpa only [Function.update_of_ne hne] using hbd hu
    · rw [← Finset.add_sum_erase s _ hvs] at hn ⊢
      rw [Finset.sum_congr rfl fun u hu => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)], Function.update_self]
      push_cast at hn ⊢
      omega

/-- **Flip connectivity.** Let `R` be finite and `H`, `H'` height functions on `R` agreeing on the
boundary vertices, the free tiling of `H` being a tiling of `R`. Then finitely many flips lead from
the free tiling of `H` to that of `H'`. -/
theorem reflTransGen_isFlip (hR : R.Finite) (hH : IsHeightFunctionOn R H)
    (hH' : IsHeightFunctionOn R H') (hM : IsTiling R (tilingOfHeightOn R H))
    (hbd : Set.EqOn H H' (boundaryVertices R)) :
    ReflTransGen IsFlip (tilingOfHeightOn R H) (tilingOfHeightOn R H') := by
  have hm := hH.inf hH'
  have hbd₁ : Set.EqOn H (H ⊓ H') (boundaryVertices R) := fun u hu => by simp [hbd hu]
  have hbd₂ : Set.EqOn H' (H ⊓ H') (boundaryVertices R) := fun u hu => by simp [hbd hu]
  have hM' := hH.isTiling_tilingOfHeightOn_of_eqOn hH' hM hbd
  have hdown := hH'.reflTransGen_isFlip_of_le hR hm hM' (fun _ _ => inf_le_right) hbd₂
  exact (hH.reflTransGen_isFlip_of_le hR hm hM (fun _ _ => inf_le_left) hbd₁).trans
    (hM'.reflTransGen_isFlip_symm hdown)

/-- **Equal lozenge counts.** Let `R` be finite and `H`, `H'` height functions on `R` agreeing on
the boundary vertices, the free tiling of `H` being a tiling of `R`. Then for each direction `k`,
the free tilings of `H` and `H'` have equally many edges of direction `k`. -/
theorem ncard_tilingOfHeightOn_inter_edgesOfDir_eq (hR : R.Finite) (hH : IsHeightFunctionOn R H)
    (hH' : IsHeightFunctionOn R H') (hM : IsTiling R (tilingOfHeightOn R H))
    (hbd : Set.EqOn H H' (boundaryVertices R)) (k : Fin 3) :
    (tilingOfHeightOn R H' ∩ edgesOfDir k).ncard = (tilingOfHeightOn R H ∩ edgesOfDir k).ncard :=
  hM.ncard_inter_edgesOfDir_eq_of_reflTransGen_isFlip (hH.reflTransGen_isFlip hR hH' hM hbd) k

end IsHeightFunctionOn

/-- **Flip connectivity of simply connected regions.** Any two tilings of a finite simply connected
region are joined by finitely many flips. -/
theorem IsSimplyConnectedRegion.reflTransGen_isFlip (hR : IsSimplyConnectedRegion R)
    (hfin : R.Finite) {M M' : Set TriEdge} (hM : IsTiling R M) (hM' : IsTiling R M') :
    ReflTransGen IsFlip M M' := by
  -- Normalise the height functions of both tilings at a common boundary vertex, if there is one.
  rcases (boundaryVertices R).eq_empty_or_nonempty with hbd | ⟨u₀, hu₀⟩
  · obtain ⟨H, hH, rfl, -⟩ := hR.exists_isHeightFunctionOn hM.isFreeTiling 0 0
    obtain ⟨H', hH', rfl, -⟩ := hR.exists_isHeightFunctionOn hM'.isFreeTiling 0 0
    exact hH.reflTransGen_isFlip hfin hH' hM (by simp [hbd])
  · obtain ⟨H, hH, rfl, hH₀⟩ := hR.exists_isHeightFunctionOn hM.isFreeTiling u₀ 0
    obtain ⟨H', hH', rfl, hH'₀⟩ := hR.exists_isHeightFunctionOn hM'.isFreeTiling u₀ 0
    exact hH.reflTransGen_isFlip hfin hH' hM <|
      (hH.isTiling_tilingOfHeightOn_iff.1 hM).eqOn_boundaryVertices
        (hR.preconnected_boundaryGraph hfin) (hH'.isTiling_tilingOfHeightOn_iff.1 hM') hu₀
        (hH₀.trans hH'₀.symm)

end TauCeti
