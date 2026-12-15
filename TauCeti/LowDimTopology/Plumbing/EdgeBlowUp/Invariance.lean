/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.LowDimTopology.Plumbing.ChainComplex
public import TauCeti.LowDimTopology.Plumbing.Cube.Level
public import TauCeti.LowDimTopology.Plumbing.EdgeBlowUp
public import TauCeti.LowDimTopology.Plumbing.Filtration.Lift
import TauCeti.Data.Int.MulPred

/-!
# Lattice homology is invariant under blowing up an edge of a bipartite graph

Let `P'` be the blow-up of a plumbing graph `P` along an edge `uv`, and `k'` the characteristic
covector of `P'` extending a characteristic covector `k` of `P` by an odd value `2 m + 1` on the
exceptional class. If the graph of `P` is bipartite, for instance a tree, this file proves that the
lattice homology of `(P', k')` is isomorphic to that of `(P, k)` as an `𝔽₂[U]`-module in every
cubical degree (`TauCeti.PlumbingGraph.nonempty_latticeChainHomology_blowUpEdge`), by a homotopy
equivalence of lattice complexes (`TauCeti.PlumbingGraph.blowUpEdgeHomotopyEquiv`).

**The weights.** In the coordinates `y` of the blow-up, the weight of a lattice point is the weight
of the point `y|_V` of `P` below it plus `s (s - 2 m - 1) / 2`, where `s = y none - y u - y v`
is the exceptional multiplicity (`TauCeti.PlumbingGraph.two_mul_characteristicWeight_blowUpEdge`).
Along each fibre of the projection forgetting the coordinate `none` this is a convex function,
minimal, with value `-κ` for `κ = m (m + 1) / 2`, exactly where `s` is `m` or `m + 1`. So the
projection
`TauCeti.PlumbingCube.dropNoneChain` raises weights by at most `κ`
(`TauCeti.PlumbingGraph.characteristicWeight_dropNone_le_blowUpEdge_add`), exactly as for the
blow-up of a vertex (`TauCeti.LowDimTopology.Plumbing.BlowUp.Invariance`).

**Common heights.** The difference with the blow-up of a vertex is the section. The minimal
exceptional multiplicities over a lattice point `x` of `P` sit at the heights
`x u + x v + m` and `x u + x v + m + 1` of the coordinate `none`, which move by two across a square
of `P` spanning the directions `u` and `v`; no lift of such a square through these heights is a
union of cubes. Instead, each cube `D` of `P` is lifted through a single height, at which all the
vertices of `D` have weight at most `w(D) - κ`
(`TauCeti.PlumbingGraph.exists_forall_characteristicWeight_blowUpEdge_le_sub`). Such a height
exists unless a vertex of `D` with the coordinates of `D` at `u` and `v` and a vertex with both
these coordinates raised by one both have the maximal weight `w(D)`. On a bipartite graph this
does not happen
(`TauCeti.PlumbingGraph.characteristicWeight_add_characteristicWeight_lt_two_mul`): the two
vertices can be traded for two others with the same sum, one of them obtained by moving only the
coordinates on one side of the bipartition, and the weights are strictly larger on the new pair
because the edge `uv` crosses between the sides. With these heights, the section and the homotopy
of `TauCeti.LowDimTopology.Plumbing.Cube.Level` respect the weights: the section sends
`S_n(P, k)` into `S_{n - κ}(P', k')`, by convexity of the weight along the fibres, and the homotopy
stays inside each `S_n(P', k')`. Lifting them with `TauCeti.PlumbingGraph.liftCubicalMap`, the
cubical identities `π σ = id` and `∂ H + H ∂ = id + σ π` become a homotopy equivalence of
`𝔽₂[U]`-lattice complexes.

No negative-definiteness is needed. The bipartite hypothesis cannot be dropped: the triangle on
`u`, `v`, `w` with all framings `-3` is negative definite, and for the characteristic covector
`(1, 1, 1)` and exceptional value `1` the degree-two lattice homology of its blow-up along `uv` is a
`U`-torsion `𝔽₂`, while that of the triangle vanishes. There the corners `E_w` below the edge and
`E_u + E_v` above it, in the unit cube at the origin, both have the maximal weight `1`, so no common
height exists. This counterexample is a direct computation of the sublevel homology and is not
formalized here.

## Main definitions

* `TauCeti.PlumbingGraph.blowUpEdgeHomotopyEquiv`: the homotopy equivalence between the lattice
  complex of the edge blow-up and that of `P`, for a bipartite graph.

## Main results

* `TauCeti.PlumbingGraph.characteristicWeight_add_characteristicWeight_lt_two_mul`: on a bipartite
  graph, the corners of a cube below and above an edge `uv` are not both of maximal weight.
* `TauCeti.PlumbingGraph.exists_forall_characteristicWeight_blowUpEdge_le_sub`: every cube of a
  bipartite graph has a height at which its lifted vertices have weight at most `w(D) - κ`.
* `TauCeti.PlumbingGraph.nonempty_latticeChainHomology_blowUpEdge`: **blow-up invariance of
  lattice homology** along an edge of a bipartite graph, for every odd value on the exceptional
  class.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*,
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Proposition 3.4.2 (invariance under the
  blow-up of a vertex, by projection in the direction of the exceptional class, the method followed
  here) and Remark 3.4.3(a) (the homological form over `𝔽₂[U]`). The source leaves the blow-up of
  an edge to the reader; the common-height section, the bipartite corner argument and the need for
  the bipartite hypothesis are new here.
-/

public section

namespace TauCeti

namespace PlumbingGraph

universe u

open CategoryTheory PlumbingCube

variable {V : Type u} [DecidableEq V] [Fintype V] {P : PlumbingGraph V}

/-! ### Corners below and above an edge -/

-- Split a vector `d` with coordinates in `{-1, 0, 1}` into its coordinates equal to a sign `σ`
-- alternating along the edges, and the others. Each edge contributes `0` or `1` to the pairing of
-- the two parts, and an edge `uv` with `d u = d v = 1`, crossing between the signs, contributes
-- `1`.
private theorem one_le_intersectionForm_ite {σ d : V → ℤ}
    (hσ : ∀ {a b : V}, P.toSimpleGraph.Adj a b → σ b = -σ a) (hσ₁ : ∀ a, σ a = 1 ∨ σ a = -1)
    (hd : ∀ a, d a = -1 ∨ d a = 0 ∨ d a = 1) {u v : V} (h : P.toSimpleGraph.Adj u v)
    (hdu : d u = 1) (hdv : d v = 1) :
    1 ≤ P.intersectionForm (fun a => if d a = σ a then d a else 0)
      (fun a => if d a = σ a then 0 else d a) := by
  set d₁ : V → ℤ := fun a => if d a = σ a then d a else 0 with hd₁_def
  set d₂ : V → ℤ := fun a => if d a = σ a then 0 else d a with hd₂_def
  have hterm : ∀ i j, 0 ≤ if P.toSimpleGraph.Adj i j then d₁ i * d₂ j else 0 := by
    intro i j
    split_ifs with hij
    · have hσij := hσ hij
      simp only [hd₁_def, hd₂_def]
      split_ifs with hi hj hj
      · simp
      · -- `σ i = ±1`, `d j ∈ {-1, 0, 1}` and `d j ≠ -σ i`, so `σ i * d j` is `0` or `1`.
        rw [hi]
        have hj' : d j ≠ -σ i := by rwa [hσij] at hj
        have hdj := hd j
        rcases hσ₁ i with h₁ | h₁ <;> rw [h₁] at hj' ⊢ <;> omega
      · simp
      · simp
    · exact le_rfl
  have hsum : ∀ a b, (if P.toSimpleGraph.Adj a b then d₁ a * d₂ b else 0) ≤
      ∑ i, ∑ j, if P.toSimpleGraph.Adj i j then d₁ i * d₂ j else 0 := fun a b =>
    (Finset.single_le_sum (f := fun j => if P.toSimpleGraph.Adj a j then d₁ a * d₂ j else 0)
      (fun j _ => hterm a j) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, if P.toSimpleGraph.Adj i j then d₁ i * d₂ j else 0)
        (fun i _ => Finset.sum_nonneg fun j _ => hterm i j) (Finset.mem_univ a))
  have hdiag : ∑ i, P.weight i * d₁ i * d₂ i = 0 := Finset.sum_eq_zero fun i _ => by
    simp only [hd₁_def, hd₂_def]
    split_ifs <;> simp
  rw [intersectionForm_apply_weight_add_adj, hdiag, zero_add]
  rcases hσ₁ u with h₁ | h₁
  · refine le_trans (le_of_eq ?_) (hsum u v)
    have hσv : σ v = -1 := by rw [hσ h, h₁]
    simp only [h, ↓reduceIte, hd₁_def, hd₂_def, hdu, hdv, h₁, hσv]
    norm_num
  · refine le_trans (le_of_eq ?_) (hsum v u)
    have hσv : σ v = 1 := by rw [hσ h, h₁, neg_neg]
    simp only [h.symm, ↓reduceIte, hd₁_def, hd₂_def, hdu, hdv, h₁, hσv]
    norm_num

/-- **On a bipartite graph, the corners of a cube below and above an edge are not both of maximal
weight.** Let `u` and `v` be adjacent vertices of a bipartite plumbing graph, and let `y` and `y'`
be vertices of the cube based at `x` with directions `S`, with `y` equal to `x` at `u` and `v` and
`y'` equal to `x + 1` there. Then the weights of `y` and `y'` add up to less than twice the weight
of the cube. -/
theorem characteristicWeight_add_characteristicWeight_lt_two_mul (hP : P.toSimpleGraph.IsBipartite)
    {u v : V} (h : P.toSimpleGraph.Adj u v) (k : P.characteristicVectors) {x y y' : V → ℤ}
    {S : Finset V} (hy : y ∈ cubeVertices x S) (hy' : y' ∈ cubeVertices x S) (hyu : y u = x u)
    (hyv : y v = x v) (hy'u : y' u = x u + 1) (hy'v : y' v = x v + 1) :
    P.characteristicWeight k y + P.characteristicWeight k y' <
      2 * P.characteristicCubeWeight k x S := by
  -- The sign of a vertex: `1` on one side of the bipartition and `-1` on the other.
  obtain ⟨c⟩ := hP
  set σ : V → ℤ := fun a => if c a = 0 then 1 else -1 with hσ_def
  have hσ : ∀ {a b : V}, P.toSimpleGraph.Adj a b → σ b = -σ a := fun hab => by
    have key : ∀ i j : Fin 2, i ≠ j →
        (if j = 0 then (1 : ℤ) else -1) = -(if i = 0 then (1 : ℤ) else -1) := by decide
    exact key _ _ (c.valid hab)
  have hσ₁ : ∀ a, σ a = 1 ∨ σ a = -1 := fun a => by
    simp only [hσ_def]
    split_ifs <;> simp
  have hyx := mem_cubeVertices_iff_forall.mp hy
  have hy'x := mem_cubeVertices_iff_forall.mp hy'
  -- Split the difference `d = y' - y` into its coordinates of sign `σ` and the others, `d₁` and
  -- `d₂`. Then `y + d₁` and `y + d₂` are vertices of the cube with the same sum as `y` and `y'`,
  -- each of their coordinates being that of `y` or of `y'`.
  set d : V → ℤ := y' - y with hd_def
  have hd : ∀ a, d a = -1 ∨ d a = 0 ∨ d a = 1 := fun a => by
    simp only [hd_def, Pi.sub_apply]
    rcases hyx a with h₁ | ⟨_, h₁⟩ <;> rcases hy'x a with h₂ | ⟨_, h₂⟩ <;> omega
  set d₁ : V → ℤ := fun a => if d a = σ a then d a else 0 with hd₁_def
  set d₂ : V → ℤ := fun a => if d a = σ a then 0 else d a with hd₂_def
  have hsplit : y' = y + d₁ + d₂ := by
    funext a
    simp only [Pi.add_apply, hd₁_def, hd₂_def, hd_def, Pi.sub_apply]
    split_ifs <;> ring
  have hv₁ : y + d₁ ∈ cubeVertices x S := mem_cubeVertices_iff_forall.mpr fun a => by
    simp only [Pi.add_apply, hd₁_def]
    split_ifs
    · simpa [hd_def] using hy'x a
    · simpa using hyx a
  have hv₂ : y + d₂ ∈ cubeVertices x S := mem_cubeVertices_iff_forall.mpr fun a => by
    simp only [Pi.add_apply, hd₂_def]
    split_ifs
    · simpa using hyx a
    · simpa [hd_def] using hy'x a
  have hform : 1 ≤ P.intersectionForm d₁ d₂ := one_le_intersectionForm_ite hσ hσ₁ hd h
    (by simp only [hd_def, Pi.sub_apply]; omega) (by simp only [hd_def, Pi.sub_apply]; omega)
  -- Polarization: `χ(y) + χ(y') = χ(y + d₁) + χ(y + d₂) - ⟨d₁, d₂⟩`.
  have hpol : P.characteristicWeight k y + P.characteristicWeight k y' =
      P.characteristicWeight k (y + d₁) + P.characteristicWeight k (y + d₂) -
        P.intersectionForm d₁ d₂ := by
    rw [hsplit, characteristicWeight_add P k (y + d₁) d₂, characteristicWeight_add P k y d₂,
      map_add, LinearMap.add_apply]
    ring
  have h₁ := P.characteristicWeight_le_characteristicCubeWeight k hv₁
  have h₂ := P.characteristicWeight_le_characteristicCubeWeight k hv₂
  linarith

variable {u v : V} (h : P.toSimpleGraph.Adj u v) (k : P.characteristicVectors) (m : ℤ)

/-! ### Common heights of the cubes -/

/-- **Every cube of a bipartite graph has a common height in the edge blow-up.** For the
exceptional value `2 m + 1`, every cube `D` of `P` has a height `z` such that each of its vertices
`y`, lifted to the height `z` in the coordinate `none` of the blow-up along an edge, has weight at
most `w(D) - m (m + 1) / 2`. -/
theorem exists_forall_characteristicWeight_blowUpEdge_le_sub (hP : P.toSimpleGraph.IsBipartite)
    (D : PlumbingCube V) :
    ∃ z : ℤ, ∀ y ∈ D.vertices,
      (P.blowUpEdge u v h).characteristicWeight
          (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m))
          (fun a => a.elim z y) ≤
        D.characteristicWeight P k - m * (m + 1) / 2 := by
  obtain ⟨x, I⟩ := D
  have hκ := Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self m)
  -- It suffices to find an offset `z₀` such that, writing `t` for the offset minus the number of
  -- the coordinates `u` and `v` of a vertex `y` raised above `x`, `2 χ(y) + t (t - 1) ≤ 2 w(D)`.
  suffices hz : ∃ z₀ : ℤ, ∀ y ∈ cubeVertices x I,
      2 * P.characteristicWeight k y +
          (z₀ - (y u - x u) - (y v - x v)) * (z₀ - (y u - x u) - (y v - x v) - 1) ≤
        2 * P.characteristicCubeWeight k x I by
    obtain ⟨z₀, hz₀⟩ := hz
    refine ⟨m + x u + x v + z₀, fun y hy => ?_⟩
    rw [vertices_mk] at hy
    have hw := P.two_mul_characteristicWeight_blowUpEdge u v h k _ (odd_two_mul_add_one m)
      (fun a => a.elim (m + x u + x v + z₀) y)
    simp only [Option.elim_none, Option.elim_some] at hw
    have := hz₀ y hy
    rw [characteristicWeight_mk]
    nlinarith
  by_cases htop : ∃ y' ∈ cubeVertices x I, y' u = x u + 1 ∧ y' v = x v + 1 ∧
      P.characteristicWeight k y' = P.characteristicCubeWeight k x I
  · -- A top corner has maximal weight: lift through the height two above the bottom corners,
    -- which are then not of maximal weight.
    obtain ⟨y', hy', hy'u, hy'v, hy'W⟩ := htop
    refine ⟨2, fun y hy => ?_⟩
    have hle := P.characteristicWeight_le_characteristicCubeWeight k hy
    have hyx := mem_cubeVertices_iff_forall.mp hy
    rcases hyx u with hu | ⟨_, hu⟩ <;> rcases hyx v with hv | ⟨_, hv⟩ <;> rw [hu, hv]
    · have := characteristicWeight_add_characteristicWeight_lt_two_mul hP h k hy hy' hu hv hy'u hy'v
      nlinarith
    all_goals nlinarith
  · -- No top corner has maximal weight: lift through the height one above the bottom corners.
    refine ⟨1, fun y hy => ?_⟩
    have hle := P.characteristicWeight_le_characteristicCubeWeight k hy
    have hyx := mem_cubeVertices_iff_forall.mp hy
    rcases hyx u with hu | ⟨_, hu⟩ <;> rcases hyx v with hv | ⟨_, hv⟩ <;> rw [hu, hv]
    · nlinarith
    · nlinarith
    · nlinarith
    · have hne : P.characteristicWeight k y ≠ P.characteristicCubeWeight k x I :=
        fun he => htop ⟨y, hy, hu, hv, he⟩
      have hlt := lt_of_le_of_ne hle hne
      nlinarith

/-- The common heights chosen for the cubes of `P`. -/
private noncomputable def edgeLevel (hP : P.toSimpleGraph.IsBipartite) (D : PlumbingCube V) : ℤ :=
  (exists_forall_characteristicWeight_blowUpEdge_le_sub h k m hP D).choose

private theorem edgeLevel_spec (hP : P.toSimpleGraph.IsBipartite) (D : PlumbingCube V) :
    ∀ y ∈ D.vertices,
      (P.blowUpEdge u v h).characteristicWeight
          (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m))
          (fun a => a.elim (edgeLevel h k m hP D) y) ≤
        D.characteristicWeight P k - m * (m + 1) / 2 :=
  (exists_forall_characteristicWeight_blowUpEdge_le_sub h k m hP D).choose_spec

/-! ### Weight bounds -/

/-- Forgetting the exceptional coordinate raises a cube's characteristic weight by at most
`m (m + 1) / 2`, for the characteristic covector of the edge blow-up with exceptional value
`2 m + 1`. This includes cubes containing the exceptional direction. -/
theorem characteristicWeight_dropNone_le_blowUpEdge_add (C : PlumbingCube (Option V)) :
    PlumbingCube.characteristicWeight P k C.dropNone ≤
      PlumbingCube.characteristicWeight (P.blowUpEdge u v h)
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) C +
          m * (m + 1) / 2 := by
  rw [PlumbingCube.characteristicWeight_def]
  refine P.characteristicCubeWeight_le k fun z hz => ?_
  have hz' : z ∈ C.dropNone.vertices := by
    simpa only [PlumbingCube.vertices_def] using hz
  rw [PlumbingCube.vertices_dropNone, Finset.mem_image] at hz'
  obtain ⟨y, hy, rfl⟩ := hz'
  refine (P.characteristicWeight_le_blowUpEdge_add u v h k m y).trans (add_le_add_left ?_ _)
  simpa only [PlumbingCube.characteristicWeight_def] using
    (P.blowUpEdge u v h).characteristicWeight_le_characteristicCubeWeight _
      (by simpa only [PlumbingCube.vertices_def] using hy)

/-- **The projection raises weights by at most `m (m + 1) / 2`.** -/
theorem dropNoneChain_single_mem_sublevelCubeChains_blowUpEdge (C : PlumbingCube (Option V)) :
    dropNoneChain V (Finsupp.single C 1) ∈ P.sublevelCubeChains k
      (C.characteristicWeight (P.blowUpEdge u v h)
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) +
          m * (m + 1) / 2) := by
  by_cases hC : none ∈ C.directions
  · rw [dropNoneChain_single_of_none_mem hC]
    exact zero_mem _
  · rw [dropNoneChain_single_of_none_notMem hC]
    exact single_mem_sublevelCubeChains (characteristicWeight_dropNone_le_blowUpEdge_add h k m C) 1

-- A cube lifted to a height at which all its lifted vertices have weight at most `N` lies in the
-- sublevel set at level `N`.
private theorem single_liftAt_mem_sublevelCubeChains {G : PlumbingCube V} {z N : ℤ}
    (hz : ∀ y ∈ G.vertices,
      (P.blowUpEdge u v h).characteristicWeight
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m))
        (fun a => a.elim z y) ≤ N) :
    Finsupp.single (G.liftAt z) 1 ∈ (P.blowUpEdge u v h).sublevelCubeChains
      (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) N := by
  refine single_mem_sublevelCubeChains ?_ 1
  rw [PlumbingCube.characteristicWeight_def]
  refine characteristicCubeWeight_le _ _ fun Y hY => ?_
  have hY' : Y ∈ (G.liftAt z).vertices := by rwa [PlumbingCube.vertices_def]
  obtain ⟨y, hy, rfl⟩ := mem_vertices_liftAt.mp hY'
  exact hz y hy

-- The strip over a cube between two heights, at each of which all its lifted vertices have weight
-- at most `N`, lies in the sublevel set at level `N`: the weight is convex along the fibres.
private theorem levelStrip_single_mem_sublevelCubeChains {G : PlumbingCube V} {a b N : ℤ}
    (ha : ∀ y ∈ G.vertices,
      (P.blowUpEdge u v h).characteristicWeight
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m))
        (fun c => c.elim a y) ≤ N)
    (hb : ∀ y ∈ G.vertices,
      (P.blowUpEdge u v h).characteristicWeight
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m))
        (fun c => c.elim b y) ≤ N) :
    levelStrip V a b (Finsupp.single G 1) ∈ (P.blowUpEdge u v h).sublevelCubeChains
      (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) N := by
  rw [levelStrip_single]
  refine Submodule.sum_mem _ fun j hj => single_mem_sublevelCubeChains ?_ 1
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
  rw [PlumbingCube.characteristicWeight_def]
  refine characteristicCubeWeight_le _ _ fun Y hY => ?_
  have hY' : Y ∈ (G.prismAt j).vertices := by rwa [PlumbingCube.vertices_def]
  obtain ⟨hnone, hy⟩ := mem_vertices_prismAt.mp hY'
  have hlo : min a b ≤ Y none := by rcases hnone with h' | h' <;> omega
  have hhi : Y none ≤ max a b := by rcases hnone with h' | h' <;> omega
  set y : V → ℤ := fun w => Y (some w)
  have hw := P.two_mul_characteristicWeight_blowUpEdge u v h k _ (odd_two_mul_add_one m) Y
  have hwa := P.two_mul_characteristicWeight_blowUpEdge u v h k _ (odd_two_mul_add_one m)
    (fun c => c.elim a y)
  have hwb := P.two_mul_characteristicWeight_blowUpEdge u v h k _ (odd_two_mul_add_one m)
    (fun c => c.elim b y)
  simp only [Option.elim_none, Option.elim_some] at hwa hwb
  have hconv := Int.mul_sub_le_of_between (ε := 2 * m + 1) (s := Y none - y u - y v)
    (c := 2 * N - 2 * P.characteristicWeight k y)
    (a := a - y u - y v) (b := b - y u - y v)
    (by linarith [ha y hy]) (by linarith [hb y hy])
    (by rw [min_sub_sub_right, min_sub_sub_right]; linarith)
    (by rw [max_sub_sub_right, max_sub_sub_right]; linarith)
  linarith

/-- **The section lowers weights by `m (m + 1) / 2`.** -/
private theorem levelSection_single_mem_sublevelCubeChains (hP : P.toSimpleGraph.IsBipartite)
    (D : PlumbingCube V) :
    levelSection (edgeLevel h k m hP) (Finsupp.single D 1) ∈
      (P.blowUpEdge u v h).sublevelCubeChains
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m))
        (D.characteristicWeight P k + -(m * (m + 1) / 2)) := by
  rw [levelSection_single, ← sub_eq_add_neg]
  refine add_mem (single_liftAt_mem_sublevelCubeChains h k m (edgeLevel_spec h k m hP D)) ?_
  rw [faceSum_def, map_sum]
  refine Submodule.sum_mem _ fun w _ => ?_
  rw [map_add, levelStripTo_single, levelStripTo_single]
  -- Each face lies in the strip between its own height and that of `D`.
  have hface : ∀ (F : PlumbingCube V), F.vertices ⊆ D.vertices →
      F.characteristicWeight P k ≤ D.characteristicWeight P k →
      levelStrip V (edgeLevel h k m hP F) (edgeLevel h k m hP D) (Finsupp.single F 1) ∈
        (P.blowUpEdge u v h).sublevelCubeChains
          (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m))
          (D.characteristicWeight P k - m * (m + 1) / 2) := fun F hFD hwF =>
    levelStrip_single_mem_sublevelCubeChains h k m
      (fun y hy => (edgeLevel_spec h k m hP F y hy).trans (by linarith))
      (fun y hy => edgeLevel_spec h k m hP D y (hFD hy))
  exact add_mem (hface _ (D.vertices_lowerFace_subset w.property)
      (PlumbingCube.characteristicWeight_lowerFace_le P k D w.property))
    (hface _ (D.vertices_upperFace_subset w.property)
      (PlumbingCube.characteristicWeight_upperFace_le P k D w.property))

/-- **The homotopy does not raise weights.** -/
private theorem levelHomotopy_single_mem_sublevelCubeChains (hP : P.toSimpleGraph.IsBipartite)
    (C : PlumbingCube (Option V)) :
    levelHomotopy (edgeLevel h k m hP) (Finsupp.single C 1) ∈
      (P.blowUpEdge u v h).sublevelCubeChains
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m))
        (C.characteristicWeight (P.blowUpEdge u v h)
          (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) + 0) := by
  rw [add_zero]
  by_cases hC : none ∈ C.directions
  · rw [levelHomotopy_single_of_none_mem _ hC]
    exact zero_mem _
  rw [levelHomotopy_single_of_none_notMem _ hC]
  refine levelStrip_single_mem_sublevelCubeChains h k m (fun y hy => ?_) (fun y hy => ?_)
  · -- The lift of a vertex of the projection to the height of `C` is a vertex of `C`.
    have hY : (fun a => a.elim (C.base none) y) ∈ C.vertices := by
      have hY' := (mem_vertices_liftAt (D := C.dropNone) (j := C.base none)).mpr ⟨y, hy, rfl⟩
      rwa [liftAt_dropNone_of_none_notMem hC] at hY'
    simpa only [PlumbingCube.characteristicWeight_def] using
      (P.blowUpEdge u v h).characteristicWeight_le_characteristicCubeWeight _
        (by simpa only [PlumbingCube.vertices_def] using hY)
  · have := characteristicWeight_dropNone_le_blowUpEdge_add h k m C
    exact (edgeLevel_spec h k m hP C.dropNone y hy).trans (by linarith)

/-! ### The homotopy equivalence of lattice complexes -/

variable (hP : P.toSimpleGraph.IsBipartite)

-- The projection, lifted to the lattice complexes.
private noncomputable def edgeProjection :
    PlumbingChain (Option V) →ₗ[PlumbingCoefficient] PlumbingChain V :=
  (P.blowUpEdge u v h).liftCubicalMap
    (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) P k
    (m * (m + 1) / 2) (dropNoneChain V)

-- The section through the common heights, lifted to the lattice complexes.
private noncomputable def edgeInclusion :
    PlumbingChain V →ₗ[PlumbingCoefficient] PlumbingChain (Option V) :=
  P.liftCubicalMap k (P.blowUpEdge u v h)
    (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m))
    (-(m * (m + 1) / 2)) (levelSection (edgeLevel h k m hP))

-- The homotopy, lifted to the lattice complex of the blow-up.
private noncomputable def edgeChainHomotopy :
    PlumbingChain (Option V) →ₗ[PlumbingCoefficient] PlumbingChain (Option V) :=
  (P.blowUpEdge u v h).liftCubicalMap
    (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) (P.blowUpEdge u v h)
    (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) 0
    (levelHomotopy (edgeLevel h k m hP))

private theorem latticeDifferential_comp_edgeProjection :
    P.latticeDifferential k ∘ₗ edgeProjection h k m =
      edgeProjection h k m ∘ₗ (P.blowUpEdge u v h).latticeDifferential
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) :=
  latticeDifferential_comp_liftCubicalMap
    (dropNoneChain_single_mem_sublevelCubeChains_blowUpEdge h k m)
    dropNoneChain_comp_cubicalBoundary

private theorem latticeDifferential_comp_edgeInclusion :
    (P.blowUpEdge u v h).latticeDifferential
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) ∘ₗ
          edgeInclusion h k m hP =
      edgeInclusion h k m hP ∘ₗ P.latticeDifferential k :=
  latticeDifferential_comp_liftCubicalMap (levelSection_single_mem_sublevelCubeChains h k m hP)
    (cubicalBoundary_comp_levelSection _).symm

private theorem edgeProjection_mem_degreePart (q : ℕ) :
    PlumbingChain.degreePart (Option V) q ≤
      (PlumbingChain.degreePart V q).comap (edgeProjection h k m) :=
  fun _ hc => liftCubicalMap_mem_degreePart (r := 0)
    (fun _ _ hD => dimension_of_mem_support_dropNoneChain_single hD) hc

private theorem edgeInclusion_mem_degreePart (q : ℕ) :
    PlumbingChain.degreePart V q ≤
      (PlumbingChain.degreePart (Option V) q).comap (edgeInclusion h k m hP) :=
  fun _ hc => liftCubicalMap_mem_degreePart (r := 0)
    (fun _ _ hD => dimension_of_mem_support_levelSection_single _ hD) hc

private theorem edgeProjection_comp_edgeInclusion :
    edgeProjection h k m ∘ₗ edgeInclusion h k m hP = LinearMap.id := by
  rw [edgeProjection, edgeInclusion,
    liftCubicalMap_comp (levelSection_single_mem_sublevelCubeChains h k m hP)
      (dropNoneChain_single_mem_sublevelCubeChains_blowUpEdge h k m),
    dropNoneChain_comp_levelSection, neg_add_cancel, liftCubicalMap_id]

-- The lifted homotopy contracts the lattice complex of the blow-up onto the image of the
-- section: `id = H ∂ + ∂ H + σ π`.
private theorem eq_edgeChainHomotopy_add (x : PlumbingChain (Option V)) :
    x = edgeChainHomotopy h k m hP ((P.blowUpEdge u v h).latticeDifferential
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) x) +
      (P.blowUpEdge u v h).latticeDifferential
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m))
          (edgeChainHomotopy h k m hP x) +
      edgeInclusion h k m hP (edgeProjection h k m x) := by
  -- The cubical boundary, in the form of the filtration hypothesis with shift `0`.
  have hB : ∀ C : PlumbingCube (Option V), cubicalBoundary (Option V) (Finsupp.single C 1) ∈
      (P.blowUpEdge u v h).sublevelCubeChains
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m))
        (C.characteristicWeight (P.blowUpEdge u v h)
          (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) + 0) :=
    fun C => by
      rw [add_zero]
      exact cubicalBoundary_single_mem_sublevelCubeChains C
  have hH := levelHomotopy_single_mem_sublevelCubeChains h k m hP
  have hid : (P.blowUpEdge u v h).latticeDifferential
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) ∘ₗ
          edgeChainHomotopy h k m hP +
        edgeChainHomotopy h k m hP ∘ₗ (P.blowUpEdge u v h).latticeDifferential
          (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) =
      LinearMap.id + edgeInclusion h k m hP ∘ₗ edgeProjection h k m := by
    rw [edgeChainHomotopy, edgeInclusion, edgeProjection, ← liftCubicalMap_cubicalBoundary,
      liftCubicalMap_comp hH hB, liftCubicalMap_comp hB hH,
      liftCubicalMap_comp (dropNoneChain_single_mem_sublevelCubeChains_blowUpEdge h k m)
        (levelSection_single_mem_sublevelCubeChains h k m hP), add_neg_cancel, add_zero,
      ← liftCubicalMap_add, ← liftCubicalMap_id, ← liftCubicalMap_add]
    congr 1
    exact cubicalBoundary_comp_levelHomotopy_add _
  have hx := LinearMap.congr_fun hid x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hx
  rw [add_comm (edgeChainHomotopy h k m hP _), hx, add_assoc, ZModModule.add_self, add_zero]

/-- **The lattice complex of an edge blow-up of a bipartite graph is homotopy equivalent to the
original one.** For the characteristic covector of the blow-up with the odd value `2 m + 1` on the
exceptional class, the lift of the cubical projection forgetting the exceptional coordinate is a
homotopy equivalence of `𝔽₂[U]`-lattice complexes. Its homotopy inverse is the lift of a cubical
section through common heights of the cubes of `P`; the section followed by the projection is the
identity on the nose. -/
noncomputable def blowUpEdgeHomotopyEquiv :
    HomotopyEquiv ((P.blowUpEdge u v h).latticeChainComplex
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)))
      (P.latticeChainComplex k) where
  hom := latticeChainMap (edgeProjection h k m) (edgeProjection_mem_degreePart h k m)
    (latticeDifferential_comp_edgeProjection h k m)
  inv := latticeChainMap (edgeInclusion h k m hP) (edgeInclusion_mem_degreePart h k m hP)
    (latticeDifferential_comp_edgeInclusion h k m hP)
  homotopyHomInvId := (Homotopy.ofEq (latticeChainMap_comp _ _ _ _ _ _)).trans
    ((latticeChainHomotopy (f := LinearMap.id) (edgeChainHomotopy h k m hP)
      (fun _ _ hc => liftCubicalMap_mem_degreePart
        (fun _ _ hD => dimension_of_mem_support_levelHomotopy_single _ hD) hc)
      (eq_edgeChainHomotopy_add h k m hP)).symm.trans (Homotopy.ofEq latticeChainMap_id))
  homotopyInvHomId := Homotopy.ofEq (by
    rw [latticeChainMap_comp]
    simp only [edgeProjection_comp_edgeInclusion h k m hP]
    exact latticeChainMap_id)

/-- The homotopy equivalence `TauCeti.PlumbingGraph.blowUpEdgeHomotopyEquiv` is, in each cubical
degree, the lift of the cubical projection `TauCeti.PlumbingCube.dropNoneChain` with weight shift
`m (m + 1) / 2`. -/
theorem coe_blowUpEdgeHomotopyEquiv_hom_f_apply (q : ℕ)
    (c : ((P.blowUpEdge u v h).latticeChainComplex
      (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m))).X q) :
    (eqToHom (P.latticeChainComplex_X k q) ((blowUpEdgeHomotopyEquiv h k m hP).hom.f q c) :
        PlumbingChain V) =
      (P.blowUpEdge u v h).liftCubicalMap
        (P.blowUpEdgeCharacteristic u v h k (2 * m + 1) (odd_two_mul_add_one m)) P k
        (m * (m + 1) / 2) (dropNoneChain V)
        (eqToHom ((P.blowUpEdge u v h).latticeChainComplex_X _ q) c :
          PlumbingChain (Option V)) :=
  coe_latticeChainMap_f_apply _ _ _ q c

/-- The homotopy inverse of `TauCeti.PlumbingGraph.blowUpEdgeHomotopyEquiv` is a right inverse on
the nose: the section followed by the projection is the identity of the lattice complex of `P`. -/
@[simp]
theorem blowUpEdgeHomotopyEquiv_inv_hom_id :
    (blowUpEdgeHomotopyEquiv h k m hP).inv ≫ (blowUpEdgeHomotopyEquiv h k m hP).hom =
      𝟙 (P.latticeChainComplex k) := by
  rw [blowUpEdgeHomotopyEquiv, latticeChainMap_comp]
  simp only [edgeProjection_comp_edgeInclusion h k m hP]
  exact latticeChainMap_id

/-- **Lattice homology is invariant under blowing up an edge of a bipartite graph.** For every
odd value `ε` on the exceptional class, the lattice homology of the blow-up of `P` along an edge,
for the characteristic covector extending `k` by `ε`, is isomorphic to the lattice homology of `P`
for `k`, as an `𝔽₂[U]`-module in every cubical degree, provided the graph of `P` is bipartite (for
instance a tree). -/
theorem nonempty_latticeChainHomology_blowUpEdge (hP : P.toSimpleGraph.IsBipartite) (ε : ℤ)
    (hε : Odd ε) (q : ℕ) :
    Nonempty ((P.blowUpEdge u v h).latticeChainHomology
        (P.blowUpEdgeCharacteristic u v h k ε hε) q ≅ P.latticeChainHomology k q) := by
  obtain ⟨m, rfl⟩ := hε
  rw [latticeChainHomology_def, latticeChainHomology_def]
  exact ⟨(blowUpEdgeHomotopyEquiv h k m hP).toHomologyIso q⟩

end PlumbingGraph

end TauCeti
