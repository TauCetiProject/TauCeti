/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Distance
public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Opening
import TauCeti.Combinatorics.CombinatorialMap.Connectivity
import TauCeti.Combinatorics.CombinatorialMap.Opening.Tree
import TauCeti.Combinatorics.CombinatorialMap.Rooted.Quadrangulation
import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Chain
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Data.Finite.Equiv

/-!
# The Cori–Vauquelin–Schaeffer bijection and Tutte's formula

Let `n ≠ 0`. A labelled tree with `n` edges is a plane tree with integer labels on its vertices that
change by at most `1` along the edges, with label `0` at the root. Its contour map has `2 * n`
corners. Join every corner to its successor, the next corner around the tree whose label is smaller
by `1`, or to an extra vertex `v*` if there is none. The closed map is a planar quadrangulation with
`n` faces. Point it at `v*`, and root it at the arc of the root corner of the tree, in one of the
two directions. The *Cori–Vauquelin–Schaeffer bijection* `TauCeti.CombinatorialMap.cvsEquiv` says
that each pointed rooted planar quadrangulation with `n` faces comes from exactly one labelled tree
with `n` edges and one choice of the direction.

The inverse bijection labels the vertices of a pointed rooted quadrangulation by their distances to
the marked vertex. The labelled tree is the opening `TauCeti.CombinatorialMap.cvsOpening` of the
quadrangulation, rooted at the ascending dart of the root edge, with its labels shifted to have the
value `0` at the root.

There are `3 ^ n * catalan n` labelled trees with `n` edges, and a planar quadrangulation with `n`
faces has `n + 2` vertices. So the bijection counts the rooted planar quadrangulations with `n`
faces, and by Tutte's bijection the rooted planar maps with `n` edges: there are
`2 * 3 ^ n * (2 * n)! / (n! * (n + 2)!)` of them. This is *Tutte's formula*.

## Main definitions

* `TauCeti.CombinatorialMap.cvsEquiv`: the Cori–Vauquelin–Schaeffer bijection.

## Main statements

* `TauCeti.CombinatorialMap.cvsEquiv_apply_eq_mk`: the value of the bijection at a labelled tree,
  for any numbering of the darts of the closed map.
* `TauCeti.CombinatorialMap.cvsEquiv_symm_mk_eq_iff`: the value of the inverse bijection, in terms
  of the opening.
* `TauCeti.CombinatorialMap.add_two_mul_natCard_rootedClass_isQuadrangulation`: the number of rooted
  planar quadrangulations with `n` faces.
* `TauCeti.CombinatorialMap.add_two_mul_natCard_rootedClass_isPlanar`,
  `TauCeti.CombinatorialMap.natCard_rootedClass_isPlanar_eq_div`: Tutte's formula for the number of
  rooted planar maps with `n` edges.

## References

* R. Cori and B. Vauquelin, *Planar maps are well labeled trees*, Canad. J. Math. 33 (1981),
  1023–1042.
* P. Chassaing and G. Schaeffer, *Random planar lattices and integrated superBrownian excursion*,
  Probab. Theory Related Fields 128 (2004), 161–212, §3.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), 155–211, Theorem 5.5 and Corollary 5.6; pp. 33–34 of arXiv:1101.4856v2.
* W. T. Tutte, *A census of planar maps*, Canad. J. Math. 15 (1963), 249–271, (5.1).
-/

open Equiv Function Set

public section

namespace TauCeti

namespace CombinatorialMap

/-! ### A labelled tree is determined by its closure -/

/-- **A rooted labelled tree map is determined by its closed map.** Close two labelled tree maps
along all their corners, and point the closed maps at their extra vertices, the vertices of `(d₀,
false)` and `(d₀', false)` for corners `d₀` and `d₀'` of least label. Let `g` be a bijection of the
darts that carries the first closed map to the second one and the extra vertex to the extra vertex.
If `g` carries an end of the arc of the root `r` to an end of the arc of the root `r'`, then both
are departing ends or both are arriving ends, and a bijection `f` carries the first tree map to the
second one, with its root and its labels. -/
private theorem exists_transport_eq_of_isLabelledTreeMap {D D' : Type*} [Finite D] [Finite D']
    {T : CombinatorialMap D} {ℓ : D → ℤ} {r : D} (hT : T.IsLabelledTreeMap ℓ r)
    {T' : CombinatorialMap D'} {ℓ' : D' → ℤ} {r' : D'} (hT' : T'.IsLabelledTreeMap ℓ' r')
    {h : Bijective (T.closureRotation ℓ univ)} {h' : Bijective (T'.closureRotation ℓ' univ)}
    {d₀ : D} (hd₀ : ∀ d, ℓ d₀ ≤ ℓ d) {d₀' : D'} (hd₀' : ∀ d, ℓ' d₀' ≤ ℓ' d)
    {g : ↥(univ : Set D) × Bool ≃ ↥(univ : Set D') × Bool}
    (hg : (T.closureMap ℓ univ h).transport g = T'.closureMap ℓ' univ h')
    (hv : (T'.closureMap ℓ' univ h').vertexOf (g (⟨d₀, mem_univ d₀⟩, false)) =
      (T'.closureMap ℓ' univ h').vertexOf (⟨d₀', mem_univ d₀'⟩, false))
    {b b' : Bool} (hr : g (⟨r, mem_univ r⟩, b) = (⟨r', mem_univ r'⟩, b')) :
    b = b' ∧ ∃ f : D ≃ D', f r = r' ∧ T.transport f = T' ∧ ∀ d, ℓ' (f d) = ℓ d := by
  -- The labels are the distances to the extra vertex, up to a constant.
  have hdist (p) : closureLabel ℓ' (g p) - ℓ' d₀' = closureLabel ℓ p - ℓ d₀ := by
    have h₁ := hT.dist_closureMap_eq_closureLabel h hd₀ p
    have h₂ := hT'.dist_closureMap_eq_closureLabel h' hd₀' (g p)
    rw [← hv, ← hg, dist_graph_transport, symm_apply_apply, symm_apply_apply] at h₂
    omega
  have hr' : g (⟨r, mem_univ r⟩, !b) = (⟨r', mem_univ r'⟩, !b') := by
    have := ((transport_eq_iff.1 hg) (⟨r, mem_univ r⟩, b)).2
    rwa [closureMap_α_apply, hr, closureMap_α_apply] at this
  have h₁ := hdist (⟨r, mem_univ r⟩, b)
  have h₂ := hdist (⟨r, mem_univ r⟩, !b)
  rw [hr] at h₁
  rw [hr'] at h₂
  have hℓr := hT.apply_root
  have hℓr' := hT'.apply_root
  obtain rfl : b = b' := by
    cases b <;> cases b' <;> simp at h₁ h₂ ⊢ <;> omega
  have hmin : ℓ' d₀' = ℓ d₀ := by
    cases b <;> simp at h₁ <;> omega
  obtain ⟨f, hfT, hfℓ, hf⟩ := exists_transport_eq_of_closureMap_transport_eq hT.apply_σ
    hT.abs_apply_α_sub_le_one hT'.abs_apply_α_sub_le_one hg fun p ↦ by
      have := hdist p
      omega
  exact ⟨rfl, f, congrArg (fun p : ↥(univ : Set D') × Bool ↦ (p.1 : D')) ((hf r b).symm.trans hr),
    hfT, hfℓ⟩

/-! ### The Cori–Vauquelin–Schaeffer bijection -/

variable (n : ℕ) [NeZero n]

/-- There is a numbering of the darts of the closure with the number `0` at a given dart. -/
private theorem exists_equiv_apply_eq_zero (p : ↥(univ : Set (Fin (2 * n))) × Bool) :
    ∃ e : ↥(univ : Set (Fin (2 * n))) × Bool ≃ Fin (4 * n), e p = 0 := by
  have hcard : Nat.card (↥(univ : Set (Fin (2 * n))) × Bool) = Nat.card (Fin (4 * n)) := by
    simp
    ring
  exact Nat.exists_equiv_apply_eq hcard p 0

variable {n}

/-- The closed map of the contour map of a labelled tree, with its darts numbered by `e`, is a
planar quadrangulation. -/
private theorem isPlanar_isQuadrangulation_transport {x : LabelledTree n}
    {T : CombinatorialMap (Fin (2 * n))} (hT : x.val.1.IsContourMap T)
    (h : Bijective (T.closureRotation (fun i ↦ x.val.1.contourLabel x.val.2 i) univ))
    (e : ↥(univ : Set (Fin (2 * n))) × Bool ≃ Fin (4 * n)) :
    ((T.closureMap _ univ h).transport e).IsPlanar ∧
      ((T.closureMap _ univ h).transport e).IsQuadrangulation := by
  rw [isPlanar_transport_iff, isQuadrangulation_transport_iff]
  exact closureMap_tree_isPlanar_isQuadrangulation (hT.isLabelledTreeMap x.property.2)

/-- The closed map of a labelled tree gives the same pointed rooted class for two numberings of its
darts that give the number `0` to the root `(0, !ε)`, and for two corners of least label. -/
private theorem mk_closureMap_eq_mk_closureMap {x : LabelledTree n} {ε : Bool}
    {T : CombinatorialMap (Fin (2 * n))} (hT : x.val.1.IsContourMap T)
    (h : Bijective (T.closureRotation (fun i ↦ x.val.1.contourLabel x.val.2 i) univ))
    {d₀ d₀' : Fin (2 * n)}
    (hd₀ : ∀ d : Fin (2 * n), x.val.1.contourLabel x.val.2 d₀ ≤ x.val.1.contourLabel x.val.2 d)
    (hd₀' : ∀ d : Fin (2 * n), x.val.1.contourLabel x.val.2 d₀' ≤ x.val.1.contourLabel x.val.2 d)
    {e e' : ↥(univ : Set (Fin (2 * n))) × Bool ≃ Fin (4 * n)}
    (he : e (⟨0, mem_univ _⟩, !ε) = 0) (he' : e' (⟨0, mem_univ _⟩, !ε) = 0) :
    (.mk 0 ⟨_, isPlanar_isQuadrangulation_transport hT h e⟩ (e (⟨d₀, mem_univ _⟩, false)) :
      PointedRootedClass (fun M : CombinatorialMap (Fin (4 * n)) ↦
        M.IsPlanar ∧ M.IsQuadrangulation) 0) =
      .mk 0 ⟨_, isPlanar_isQuadrangulation_transport hT h e'⟩ (e' (⟨d₀', mem_univ _⟩, false)) := by
  have hTℓ := hT.isLabelledTreeMap x.property.2
  refine PointedRootedClass.mk_eq_mk_iff.2 ⟨e.symm.trans e', ?_, ?_, ?_⟩
  · rw [trans_apply, e.symm_apply_eq.2 he.symm, he']
  · rw [smul_eq_transport, transport_transport, ← trans_assoc, self_trans_symm, refl_trans]
  · rw [trans_apply, symm_apply_apply, vertexOf_transport_eq_iff, symm_apply_apply,
      symm_apply_apply]
    -- Both arcs end at the extra vertex, at distance `0` from it.
    refine ((isConnected_closureMap_iff h).2
      hTℓ.isTree.isPlanar.isConnected).graph_connected.dist_eq_zero_iff.1 ?_
    have := hTℓ.dist_closureMap_eq_closureLabel h hd₀' (⟨d₀, mem_univ _⟩, false)
    rw [closureLabel_false] at this
    dsimp only at this
    have := hd₀ d₀'
    have := hd₀' d₀
    omega

/-- The pointed rooted quadrangulation of a labelled tree and a sign, for one choice of the
numbering of the darts of the closed map and of the corner of least label. -/
private noncomputable def cvsClass (x : LabelledTree n × Bool) :
    PointedRootedClass (fun M : CombinatorialMap (Fin (4 * n)) ↦
      M.IsPlanar ∧ M.IsQuadrangulation) 0 :=
  have hT := x.1.val.1.isContourMap_contourMap x.1.property.1
  have h := bijective_closureRotation_tree (x.1.val.1.contourMap x.1.property.1)
    fun i ↦ x.1.val.1.contourLabel x.1.val.2 i
  let e := (exists_equiv_apply_eq_zero n (⟨0, mem_univ _⟩, !x.2)).choose
  .mk 0 ⟨_, isPlanar_isQuadrangulation_transport hT h e⟩
    (e (⟨(Finite.exists_min fun i : Fin (2 * n) ↦
      x.1.val.1.contourLabel x.1.val.2 i).choose, mem_univ _⟩, false))

/-- The class `cvsClass (x, ε)` is that of the closed map for any numbering of its darts that gives
the number `0` to the root `(0, !ε)`, and for any corner of least label. -/
private theorem cvsClass_eq {x : LabelledTree n} {ε : Bool}
    {T : CombinatorialMap (Fin (2 * n))} (hT : x.val.1.IsContourMap T)
    (h : Bijective (T.closureRotation (fun i ↦ x.val.1.contourLabel x.val.2 i) univ))
    {d₀ : Fin (2 * n)}
    (hd₀ : ∀ d : Fin (2 * n), x.val.1.contourLabel x.val.2 d₀ ≤ x.val.1.contourLabel x.val.2 d)
    {e : ↥(univ : Set (Fin (2 * n))) × Bool ≃ Fin (4 * n)}
    (he : e (⟨0, mem_univ _⟩, !ε) = 0) :
    cvsClass (x, ε) =
      .mk 0 ⟨_, isPlanar_isQuadrangulation_transport hT h e⟩ (e (⟨d₀, mem_univ _⟩, false)) := by
  obtain rfl := (PlaneTree.isContourMap_iff_eq_contourMap x.property.1).1 hT
  exact mk_closureMap_eq_mk_closureMap hT h
    (Finite.exists_min fun i : Fin (2 * n) ↦ x.val.1.contourLabel x.val.2 i).choose_spec hd₀
    (exists_equiv_apply_eq_zero n (⟨0, mem_univ _⟩, !ε)).choose_spec he

/-- A labelled tree and a sign are determined by their pointed rooted quadrangulation. -/
private theorem cvsClass_injective : Injective (cvsClass (n := n)) := by
  rintro ⟨x, ε⟩ ⟨x', ε'⟩ hxx'
  have hT := x.val.1.isContourMap_contourMap x.property.1
  have hT' := x'.val.1.isContourMap_contourMap x'.property.1
  have h := bijective_closureRotation_tree (x.val.1.contourMap x.property.1)
    fun i ↦ x.val.1.contourLabel x.val.2 i
  have h' := bijective_closureRotation_tree (x'.val.1.contourMap x'.property.1)
    fun i ↦ x'.val.1.contourLabel x'.val.2 i
  obtain ⟨d₀, hd₀⟩ := Finite.exists_min fun i : Fin (2 * n) ↦ x.val.1.contourLabel x.val.2 i
  obtain ⟨d₀', hd₀'⟩ := Finite.exists_min fun i : Fin (2 * n) ↦ x'.val.1.contourLabel x'.val.2 i
  obtain ⟨e, he⟩ := exists_equiv_apply_eq_zero n (⟨0, mem_univ _⟩, !ε)
  obtain ⟨e', he'⟩ := exists_equiv_apply_eq_zero n (⟨0, mem_univ _⟩, !ε')
  rw [cvsClass_eq hT h hd₀ he, cvsClass_eq hT' h' hd₀' he', PointedRootedClass.mk_eq_mk_iff] at hxx'
  obtain ⟨τ, hτ, hg, hv⟩ := hxx'
  have hTℓ := hT.isLabelledTreeMap x.property.2
  rw [smul_eq_transport, transport_transport] at hg
  obtain ⟨hε, f, hf₀, hfT, hfℓ⟩ := exists_transport_eq_of_isLabelledTreeMap hTℓ
    (hT'.isLabelledTreeMap x'.property.2) (g := (e.trans τ).trans e'.symm) hd₀ hd₀'
    (by rw [← transport_transport, hg, transport_transport, self_trans_symm, transport_refl])
    (by simpa using hv) (b := !ε) (b' := !ε') (by simp [he, hτ, symm_apply_eq, he'])
  obtain rfl : ε = ε' := by simpa using hε
  -- Both trees are read on the same rooted labelled tree map.
  have huniq := (hTℓ.existsUnique_labelledTree (edgeCount_fin _)).unique
    (y₁ := (Equiv.refl _, x)) (y₂ := (f, x')) ⟨rfl, by rwa [transport_refl], fun _ ↦ rfl⟩
    ⟨hf₀, by rwa [hfT], fun d ↦ (hfℓ d).symm⟩
  rw [(Prod.mk.inj huniq).2]

/-- Let `Q` be a planar quadrangulation labelled by the distances to the vertex `v` of `p`. If the
opening of `Q`, rooted at the ascending dart `r` of the root edge, is the contour map of the
labelled tree `x`, then `Q` pointed at `v` is the image of `x`, with the sign `true` iff the root
dart of `Q` is ascending. -/
private theorem cvsClass_eq_mk {Q : CombinatorialMap (Fin (4 * n))}
    (hQ : Q.IsPlanar ∧ Q.IsQuadrangulation) {p : Fin (4 * n)} {v : Q.Vertex} (hp : Q.vertexOf p = v)
    (hα : ∀ d, |Q.distLabel v (Q.α d) - Q.distLabel v d| = 1)
    {x : LabelledTree n} {ε : Bool} {r : {d // d ∈ openingDarts Q (Q.distLabel v)}}
    (hr : (bif ε then (r : Fin (4 * n)) else Q.α r) = 0)
    {e : {d // d ∈ openingDarts Q (Q.distLabel v)} ≃ Fin (2 * n)} (he : e r = 0)
    (hx : x.val.1.IsContourMap ((Q.cvsOpening _ hQ.2 (Q.distLabel_σ v) hα).transport e))
    (hℓ : ∀ d, x.val.1.contourLabel x.val.2 (e d) =
      cvsOpeningLabel Q (Q.distLabel v) d - cvsOpeningLabel Q (Q.distLabel v) r) :
    cvsClass (x, ε) = .mk 0 ⟨Q, hQ⟩ p := by
  have h := bijective_closureRotation_tree ((Q.cvsOpening _ hQ.2 (Q.distLabel_σ v) hα).transport e)
    fun i ↦ x.val.1.contourLabel x.val.2 i
  obtain ⟨g, hg, hge⟩ := exists_transport_closureMap_transport_cvsOpening_eq hQ.2 _ _ e hℓ h
  have hg₀ : g (⟨0, mem_univ _⟩, !ε) = 0 := by
    cases ε
    · simpa [he] using (hge r).2.trans hr
    · simpa [he] using (hge r).1.trans hr
  obtain ⟨d₀, hd₀⟩ := Finite.exists_min fun i : Fin (2 * n) ↦ x.val.1.contourLabel x.val.2 i
  rw [cvsClass_eq hx h hd₀ hg₀]
  refine PointedRootedClass.mk_eq_mk_iff.2 ⟨1, rfl, (one_smul _ _).trans hg, ?_⟩
  -- The dart `p` is ascending, so a corner of least label has distance `0` from its vertex.
  rw [Perm.one_apply]
  refine hQ.1.isConnected.graph_connected.dist_eq_zero_iff.1 ?_
  have hpv : Q.distLabel v p = 0 := by simp [distLabel_apply, hp]
  have hpO : p ∈ openingDarts Q (Q.distLabel v) := by
    rw [mem_openingDarts_iff]
    have h₁ := (abs_eq (zero_le_one' ℤ)).1 (hα p)
    have h₂ : 0 ≤ Q.distLabel v (Q.α p) := by simp [distLabel_apply]
    omega
  obtain ⟨d, rfl⟩ := e.surjective d₀
  have hmin := hd₀ (e ⟨p, hpO⟩)
  have hd := (mem_openingDarts_iff Q _ _).1 d.property
  rw [hℓ, hℓ, cvsOpeningLabel_apply, cvsOpeningLabel_apply, cvsOpeningLabel_apply, hd,
    (mem_openingDarts_iff Q _ _).1 hpO] at hmin
  have hdv : Q.distLabel v d = 0 := by
    have : 0 ≤ Q.distLabel v d := by simp [distLabel_apply]
    omega
  rw [(hge d).1, hp]
  simpa [distLabel_apply] using hdv

/-- Label a planar quadrangulation by the distances to a vertex `v`. The opening, rooted at the
ascending dart `r` of the root edge, is the contour map of a labelled tree, for a numbering `e` of
its darts with the number `0` at `r`. -/
private theorem exists_isContourMap_cvsOpening {Q : CombinatorialMap (Fin (4 * n))}
    (hQ : Q.IsPlanar ∧ Q.IsQuadrangulation) (v : Q.Vertex)
    (hα : ∀ d, |Q.distLabel v (Q.α d) - Q.distLabel v d| = 1) :
    ∃ (x : LabelledTree n) (ε : Bool) (r : {d // d ∈ openingDarts Q (Q.distLabel v)})
      (e : {d // d ∈ openingDarts Q (Q.distLabel v)} ≃ Fin (2 * n)),
      (bif ε then (r : Fin (4 * n)) else Q.α r) = 0 ∧ e r = 0 ∧
        x.val.1.IsContourMap ((Q.cvsOpening _ hQ.2 (Q.distLabel_σ v) hα).transport e) ∧
        ∀ d, x.val.1.contourLabel x.val.2 (e d) =
          cvsOpeningLabel Q (Q.distLabel v) d - cvsOpeningLabel Q (Q.distLabel v) r := by
  -- The root of the tree is the ascending dart of the root edge.
  obtain ⟨ε, r, hr⟩ : ∃ (ε : Bool) (r : {d // d ∈ openingDarts Q (Q.distLabel v)}),
      (bif ε then (r : Fin (4 * n)) else Q.α r) = 0 := by
    by_cases h0 : 0 ∈ openingDarts Q (Q.distLabel v)
    · exact ⟨true, ⟨0, h0⟩, rfl⟩
    · exact ⟨false, ⟨Q.α 0, (α_mem_openingDarts_iff Q _ hα 0).2 h0⟩, Q.α_α 0⟩
  have hE : (Q.cvsOpening _ hQ.2 (Q.distLabel_σ v) hα).edgeCount = n := by
    have h₁ := Q.two_mul_edgeCount
    have h₂ := hQ.2.edgeCount_eq
    rw [Nat.card_fin] at h₁
    rw [edgeCount_cvsOpening]
    omega
  obtain ⟨⟨e, x⟩, he, hx, hℓ⟩ :=
    ((hQ.1.isLabelledTreeMap_cvsOpening_distLabel hQ.2 v r).existsUnique_labelledTree hE).exists
  exact ⟨x, ε, r, e, hr, he, hx, fun d ↦ (hℓ d).symm⟩

/-- Every pointed rooted planar quadrangulation comes from a labelled tree and a sign. -/
private theorem cvsClass_surjective : Surjective (cvsClass (n := n)) := by
  intro c
  obtain ⟨⟨Q, hQ⟩, p, rfl⟩ := c.exists_mk_eq
  have hα := hQ.1.isConnected.abs_distLabel_α_sub (hQ.1.isBipartite_of_isQuadrangulation hQ.2)
    (Q.vertexOf p)
  obtain ⟨x, ε, r, e, hr, he, hx, hℓ⟩ := exists_isContourMap_cvsOpening hQ _ hα
  exact ⟨(x, ε), cvsClass_eq_mk hQ rfl hα hr he hx hℓ⟩

variable (n) in
/-- **The Cori–Vauquelin–Schaeffer bijection.** For `n ≠ 0`, pairs of a labelled tree with `n` edges
and a sign are the pointed rooted planar quadrangulations with `n` faces. The tree goes to its
closed map, pointed at the extra vertex and rooted at the arc of the root corner of the tree. For
the sign `true`, the root is the arriving end of this arc, and for the sign `false` its departing
end. See `TauCeti.CombinatorialMap.cvsEquiv_apply_eq_mk` and
`TauCeti.CombinatorialMap.cvsEquiv_symm_mk_eq_iff` for the values. -/
noncomputable def cvsEquiv : LabelledTree n × Bool ≃
    PointedRootedClass (fun M : CombinatorialMap (Fin (4 * n)) ↦
      M.IsPlanar ∧ M.IsQuadrangulation) 0 :=
  .ofBijective cvsClass ⟨cvsClass_injective, cvsClass_surjective⟩

private theorem cvsEquiv_apply (x : LabelledTree n × Bool) : cvsEquiv n x = cvsClass x :=
  ofBijective_apply _ _ _

/-- **The quadrangulation of a labelled tree.** Let `T` be the contour map of the labelled tree `x`,
with its labels on the corners. Let `d₀` be a corner of least label, so that its arc ends at the
extra vertex, and let `e` be a numbering of the darts of the closed map that gives the number `0` to
the end `(0, !ε)` of the arc of the root corner `0`. Then `cvsEquiv n (x, ε)` is the class of the
closed map with this numbering, pointed at the extra vertex. -/
theorem cvsEquiv_apply_eq_mk {x : LabelledTree n} {ε : Bool}
    {T : CombinatorialMap (Fin (2 * n))} (hT : x.val.1.IsContourMap T)
    (h : Bijective (T.closureRotation (fun i ↦ x.val.1.contourLabel x.val.2 i) univ))
    {d₀ : Fin (2 * n)}
    (hd₀ : ∀ d : Fin (2 * n), x.val.1.contourLabel x.val.2 d₀ ≤ x.val.1.contourLabel x.val.2 d)
    {e : ↥(univ : Set (Fin (2 * n))) × Bool ≃ Fin (4 * n)}
    (he : e (⟨0, mem_univ _⟩, !ε) = 0) :
    ∃ hQ, cvsEquiv n (x, ε) =
      .mk 0 ⟨(T.closureMap _ univ h).transport e, hQ⟩ (e (⟨d₀, mem_univ _⟩, false)) :=
  ⟨_, cvsClass_eq hT h hd₀ he⟩

/-- **The labelled tree of a quadrangulation.** Let `Q` be a planar quadrangulation rooted at `0`
and pointed at the vertex `v` of `p`. Label its darts by the distances to `v`, and let `r` be the
ascending dart of the root edge. The labelled tree of `Q` is the tree `x` whose contour map,
numbered from the root corner, is the opening of `Q` rooted at `r`, with the labels of the opening
minus the label of `r`. The sign `ε` is `true` iff the root dart of `Q` is `r`, that is, iff it is
ascending. -/
theorem cvsEquiv_symm_mk_eq_iff
    {Q : {M : CombinatorialMap (Fin (4 * n)) // M.IsPlanar ∧ M.IsQuadrangulation}}
    {p : Fin (4 * n)} {v : Q.val.Vertex} (hp : Q.val.vertexOf p = v)
    {x : LabelledTree n} {ε : Bool} :
    (cvsEquiv n).symm (.mk 0 Q p) = (x, ε) ↔
      ∃ (r : {d // d ∈ openingDarts Q.val (Q.val.distLabel v)})
        (e : {d // d ∈ openingDarts Q.val (Q.val.distLabel v)} ≃ Fin (2 * n)),
        (bif ε then (r : Fin (4 * n)) else Q.val.α r) = 0 ∧ e r = 0 ∧
          x.val.1.IsContourMap ((Q.val.cvsOpening _ Q.property.2 (Q.val.distLabel_σ v)
            (Q.property.1.isConnected.abs_distLabel_α_sub
              (Q.property.1.isBipartite_of_isQuadrangulation Q.property.2) v)).transport e) ∧
          ∀ d, x.val.1.contourLabel x.val.2 (e d) =
            cvsOpeningLabel Q.val (Q.val.distLabel v) d -
              cvsOpeningLabel Q.val (Q.val.distLabel v) r := by
  have key {x : LabelledTree n} {ε : Bool} (h : cvsClass (x, ε) = .mk 0 Q p) :
      (cvsEquiv n).symm (.mk 0 Q p) = (x, ε) := by
    rw [symm_apply_eq, cvsEquiv_apply, h]
  constructor
  · obtain ⟨x', ε', r, e, hr, he, hx, hℓ⟩ := exists_isContourMap_cvsOpening Q.property v _
    rw [key (cvsClass_eq_mk Q.property hp _ hr he hx hℓ), Prod.mk.injEq]
    rintro ⟨rfl, rfl⟩
    exact ⟨r, e, hr, he, hx, hℓ⟩
  · rintro ⟨r, e, hr, he, hx, hℓ⟩
    exact key (cvsClass_eq_mk Q.property hp _ hr he hx hℓ)

/-! ### Tutte's formula -/

variable (n)

/-- **Tutte's formula for quadrangulations.** For `n ≠ 0`, the number of rooted planar
quadrangulations with `n` faces, times `n + 2`, is `2 * 3 ^ n * catalan n`. -/
theorem add_two_mul_natCard_rootedClass_isQuadrangulation :
    (n + 2) * Nat.card (RootedClass (fun M : CombinatorialMap (Fin (4 * n)) ↦
      M.IsPlanar ∧ M.IsQuadrangulation) 0) = 2 * 3 ^ n * catalan n := by
  rw [← natCard_pointedRootedClass_isQuadrangulation_eq, ← Nat.card_congr (cvsEquiv n),
    Nat.card_prod, natCard_labelledTree, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  ring

/-- **Tutte's formula for planar maps.** For `n ≠ 0`, the number of rooted planar maps with `n`
edges, times `n + 2`, is `2 * 3 ^ n * catalan n`. -/
theorem add_two_mul_natCard_rootedClass_isPlanar :
    (n + 2) * Nat.card (RootedClass (fun M : CombinatorialMap (Fin (2 * n)) ↦ M.IsPlanar) 0) =
      2 * 3 ^ n * catalan n := by
  rw [natCard_rootedClass_isPlanar_eq_isQuadrangulation,
    add_two_mul_natCard_rootedClass_isQuadrangulation]

/-- **Tutte's formula.** For `n ≠ 0`, there are `2 * 3 ^ n * (2 * n)! / (n! * (n + 2)!)` rooted
planar maps with `n` edges. The division is exact. -/
theorem natCard_rootedClass_isPlanar_eq_div :
    Nat.card (RootedClass (fun M : CombinatorialMap (Fin (2 * n)) ↦ M.IsPlanar) 0) =
      2 * 3 ^ n * (2 * n).factorial / (n.factorial * (n + 2).factorial) := by
  refine (Nat.div_eq_of_eq_mul_left (by positivity) ?_).symm
  have h := add_two_mul_natCard_rootedClass_isPlanar n
  rw [← Nat.catalan_mul_factorial_mul_factorial, Nat.factorial_succ (n + 1)]
  linear_combination ((n + 1).factorial * n.factorial) * h.symm

end CombinatorialMap

end TauCeti
