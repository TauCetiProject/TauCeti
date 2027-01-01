/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Decomposition.RousselRubio.Parity
import TauCeti.Combinatorics.SimpleGraph.Copy
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Hats and leaps on a hole of a Berge graph

Let `C` be a hole of length greater than four in a Berge graph and `uv` an edge of it. Suppose
that `X` is an anticonnected set of vertices and that `u` and `v` are the only vertices of `C`
adjacent to all of `X`. The main result says that `X` contains a vertex adjacent to `u` and `v`
and to no other vertex of `C` (a *hat*), or two nonadjacent vertices forming a leap for the path
that remains of `C` when the edge `uv` is removed. This treats the one case in which the number of
edges of a hole complete to an anticonnected set is odd.

The Roussel–Rubio lemma does not apply directly, since the long path from `u` to `v` is not
induced. We delete the edge `uv` from the graph induced on `C` and `X`. If `X` contains no hat
the result is a Berge graph: an odd hole through both `u` and `v` would consist of the whole
path and of one vertex of `X`, which would be a hat, and an odd antihole through both would make
the neighbours on the path of `u` and `v` adjacent. In this graph the path is induced, and the
lemma yields a leap.

## Main results

* `SimpleGraph.IsBerge.exists_hat_or_isLeap_of_isHole`: an anticonnected set with exactly two
  complete vertices on a hole of length greater than four, joined by an edge of the hole, contains
  a hat or a leap.

## References

* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
  Annals of Mathematics 164 (2006), 2.10, p. 65.
-/

public section

namespace SimpleGraph

open Walk

variable {V : Type*} {G H : SimpleGraph V} {S X : Set V} {u v : V} {n : ℕ}

/-! ### An induced cycle through two vertices complete to a set -/

-- Two vertices `f i`, `f j` of an induced cycle have at most one common neighbour on it. So if
-- both are complete to `X` and `f i` has at most one neighbour outside `X`, the cycle meets `X`
-- in one vertex.
private theorem exists_forall_mem_eq (hn : 5 ≤ n) (f : cycleGraph n ↪g H) {i j : Fin n}
    (hij : i ≠ j) (hX : ∀ x ∈ X, H.Adj x (f i) ∧ H.Adj x (f j)) {y : V}
    (hy : ∀ k, H.Adj (f i) (f k) → f k ∈ X ∨ f k = y) :
    ∃ k, f k ∈ X ∧ (∀ l, f l ∈ X → l = k) ∧ ∀ l, (cycleGraph n).Adj k l → l = i ∨ l = j := by
  obtain ⟨k, hk⟩ : ∃ k, f k ∈ X := by
    obtain ⟨k, l, hkl, hk, hl⟩ := exists_ne_adj_adj_cycleGraph (by omega) i
    rcases hy k (f.map_adj_iff.mpr hk) with hk | hk
    · exact ⟨k, hk⟩
    rcases hy l (f.map_adj_iff.mpr hl) with hl | hl
    · exact ⟨l, hl⟩
    · exact (hkl (f.injective (hk.trans hl.symm))).elim
  have adj {l : Fin n} (hl : f l ∈ X) : (cycleGraph n).Adj l i ∧ (cycleGraph n).Adj l j :=
    ⟨f.map_adj_iff.mp (hX _ hl).1, f.map_adj_iff.mp (hX _ hl).2⟩
  refine ⟨k, hk, fun l hl ↦ eq_of_adj_of_adj_cycleGraph (by omega) hij (adj hl).1 (adj hl).2
    (adj hk).1 (adj hk).2, fun l hl ↦ ?_⟩
  have := TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj (adj hk).1 (adj hk).2 hl
  tauto

-- If moreover the other neighbours on the cycle of each vertex of a path from `f i` to `f j` are
-- its neighbours on the path, then the cycle runs along the whole path.
private theorem exists_eq_getVert (hn : 3 ≤ n) (f : cycleGraph n ↪g H) {i j k : Fin n}
    {p : G.Walk u v} (hp : p.IsPath) (hi : f i = u) (hj : f j = v)
    (hk : ∀ l, f l ∈ X → l = k) (hends : ∀ l, (cycleGraph n).Adj k l → l = i ∨ l = j)
    (nbr : ∀ a ≤ p.length, ∀ l, H.Adj (p.getVert a) (f l) →
      f l ∈ X ∨ f l = p.getVert (a + 1) ∨ 0 < a ∧ f l = p.getVert (a - 1))
    (a : ℕ) (ha : a ≤ p.length) : ∃ l, f l = p.getVert a := by
  induction a with
  | zero => exact ⟨i, by simpa using hi⟩
  | succ a ih =>
    obtain ⟨l, hl⟩ := ih (by omega)
    by_contra hno
    have side {m : Fin n} (hm : (cycleGraph n).Adj l m) :
        a = 0 ∧ m = k ∨ 0 < a ∧ f m = p.getVert (a - 1) := by
      rcases nbr a (by omega) m (hl ▸ f.map_adj_iff.mpr hm) with hm' | hm' | hm'
      · obtain rfl := hk m hm'
        refine .inl ⟨?_, rfl⟩
        rcases hends l hm.symm with rfl | rfl
        · exact (hp.getVert_eq_start_iff (by omega)).mp (hl.symm.trans hi)
        · have := (hp.getVert_eq_end_iff (by omega)).mp (hl.symm.trans hj)
          omega
      · exact (hno ⟨m, hm'⟩).elim
      · exact .inr hm'
    obtain ⟨b, c, hbc, hb, hc⟩ := exists_ne_adj_adj_cycleGraph (by omega) l
    rcases side hb with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rcases side hc with ⟨_, hc⟩ | ⟨_, hc⟩
    · exact hbc (hb.trans hc.symm)
    · omega
    · omega
    · exact hbc (f.injective (hb.trans hc.symm))

/-! ### Deleting an edge of a hole -/

/-- The graph induced on `S` with the edge `uv` deleted, as a graph on the whole vertex type. -/
private def splitEdge (G : SimpleGraph V) (S : Set V) (u v : V) : SimpleGraph V :=
  (G.induce S).spanningCoe.deleteEdges {s(u, v)}

private theorem splitEdge_adj {x y : V} :
    (G.splitEdge S u v).Adj x y ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S ∧ s(x, y) ≠ s(u, v) := by
  simp [splitEdge, and_assoc]

private theorem splitEdge_adj_iff {x y : V} (hx : x ∈ S) (hy : y ∈ S) (h : s(x, y) ≠ s(u, v)) :
    (G.splitEdge S u v).Adj x y ↔ G.Adj x y := by
  simp [splitEdge_adj, hx, hy, h]

private theorem splitEdge_adj_iff_of_ne {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hu : y ≠ u)
    (hv : y ≠ v) : (G.splitEdge S u v).Adj x y ↔ G.Adj x y :=
  splitEdge_adj_iff hx hy (by grind)

variable {p : G.Walk u v} {h : G.Adj v u}

/-- After deletion of the edge joining its ends, the path is induced. -/
private theorem exists_isInducedPath_splitEdge (hp : (cons h p).IsHole)
    (hS : ∀ w ∈ p.support, w ∈ S) :
    ∃ q : (G.splitEdge S u v).Walk u v, q.IsInducedPath ∧ q.support = p.support ∧
      q.length = p.length ∧ ∀ i, q.getVert i = p.getVert i := by
  obtain ⟨hpath, hvu⟩ := (cons_isCycle_iff p h).mp hp.isCycle
  have he (e : Sym2 V) (he : e ∈ p.edges) : e ∈ (G.splitEdge S u v).edgeSet := by
    induction e using Sym2.inductionOn with | _ x y =>
    exact splitEdge_adj.mpr ⟨p.adj_of_mem_edges he, hS x (p.fst_mem_support_of_mem_edges he),
      hS y (p.snd_mem_support_of_mem_edges he), fun h ↦ hvu (by rwa [Sym2.eq_swap, ← h])⟩
  exact ⟨p.transfer _ he, hpath.isInducedPath_transfer hp.isChordless he
    (fun _ _ _ _ h ↦ (splitEdge_adj.mp h).1) (by simp [splitEdge_adj]), by simp, by simp, by simp⟩

private theorem splitEdge_adj_getVert (hp : (cons h p).IsHole) (hS : ∀ w ∈ p.support, w ∈ S)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    (G.splitEdge S u v).Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  obtain ⟨q, hq, -, hlen, hget⟩ := exists_isInducedPath_splitEdge hp hS
  rw [← hget, ← hget, hq.adj_getVert_iff_succ (hlen ▸ hi) (hlen ▸ hj)]

/-! ### Without a hat the new graph is Berge -/

private theorem not_isIndContained_splitEdge (hp : (cons h p).IsHole)
    (hS : ∀ w, w ∈ S ↔ w ∈ p.support ∨ w ∈ X)
    (hu : ∀ x ∈ X, G.Adj u x) (hv : ∀ x ∈ X, G.Adj v x)
    (hhat : ∀ x ∈ X, ∃ w ∈ p.interior, G.Adj w x) (hn : 5 ≤ n) (hG : ¬cycleGraph n ⊴ G) :
    ¬cycleGraph n ⊴ G.splitEdge S u v := by
  rintro ⟨f⟩
  have hpS (w : V) (hw : w ∈ p.support) : w ∈ S := (hS w).mpr (.inl hw)
  have hXS (x : V) (hx : x ∈ X) : x ∈ S := (hS x).mpr (.inr hx)
  have hmem (i) : f i ∈ S := by
    obtain ⟨j, -, -, hj, -⟩ := exists_ne_adj_adj_cycleGraph (by omega) i
    exact (splitEdge_adj.mp (f.map_adj_iff.mpr hj)).2.1
  obtain ⟨⟨i, hi⟩, j, hj⟩ := f.mem_range_and_mem_range_of_not_isIndContained hG fun i j ↦
    splitEdge_adj_iff (hmem i) (hmem j)
  have hX {x w : V} (hx : x ∈ X) (hw : w ∈ S) :
      (G.splitEdge S u v).Adj x w ↔ G.Adj x w := by
    rw [adj_comm, splitEdge_adj_iff_of_ne hw (hXS x hx) (hu x hx).ne.symm (hv x hx).ne.symm,
      adj_comm]
  have nbr (a : ℕ) (ha : a ≤ p.length) (k : Fin n)
      (hk : (G.splitEdge S u v).Adj (p.getVert a) (f k)) :
      f k ∈ X ∨ f k = p.getVert (a + 1) ∨ 0 < a ∧ f k = p.getVert (a - 1) := by
    refine ((hS _).mp (hmem k)).symm.imp_right fun hkp ↦ ?_
    obtain ⟨b, hb, hbl⟩ := mem_support_iff_exists_getVert.mp hkp
    rw [← hb, splitEdge_adj_getVert hp hpS ha hbl] at hk
    rcases hk with rfl | rfl
    · exact .inl hb.symm
    · exact .inr ⟨by omega, by simpa using hb.symm⟩
  obtain ⟨k, hk, huniq, hends⟩ := exists_forall_mem_eq hn f (i := i) (j := j)
    (by rintro rfl; exact h.ne (hj.symm.trans hi))
    (fun x hx ↦ by
      rw [hi, hj, hX hx (hpS _ p.start_mem_support), hX hx (hpS _ p.end_mem_support)]
      exact ⟨(hu x hx).symm, (hv x hx).symm⟩)
    (y := p.getVert 1) fun k hk ↦ by
      have h₀ : p.getVert 0 = f i := by rw [getVert_zero, hi]
      simpa using nbr 0 (Nat.zero_le _) k (by rwa [h₀])
  -- the cycle consists of the path and of one vertex of `X`, which has no neighbour inside it
  obtain ⟨w, hw, hwx⟩ := hhat _ hk
  obtain ⟨hwp, hwu, hwv⟩ := mem_interior.mp hw
  obtain ⟨a, rfl, hal⟩ := mem_support_iff_exists_getVert.mp hwp
  obtain ⟨l, hl⟩ := exists_eq_getVert (by omega) f ((cons_isCycle_iff p h).mp hp.isCycle).1 hi hj
    huniq hends nbr a hal
  rw [← hl] at hwx hwu hwv
  rcases hends l (f.map_adj_iff.mp ((hX hk (hmem l)).mpr hwx.symm)) with rfl | rfl
  exacts [hwu hi, hwv hj]

private theorem not_isIndContained_compl_splitEdge (hp : (cons h p).IsHole) (hl : 4 ≤ p.length)
    (hS : ∀ w, w ∈ S ↔ w ∈ p.support ∨ w ∈ X)
    (hu : ∀ x ∈ X, G.Adj u x) (hv : ∀ x ∈ X, G.Adj v x) (hn : 5 ≤ n)
    (hG : ¬cycleGraph n ⊴ Gᶜ) : ¬cycleGraph n ⊴ (G.splitEdge S u v)ᶜ := by
  rintro ⟨f⟩
  have hpS (w : V) (hw : w ∈ p.support) : w ∈ S := (hS w).mpr (.inl hw)
  have adj {i j : Fin n} (hij : i ≠ j) (hn : ¬(cycleGraph n).Adj i j) :
      (G.splitEdge S u v).Adj (f i) (f j) := by
    by_contra h
    exact hn (f.map_adj_iff.mp ((compl_adj _ _ _).mpr ⟨f.injective.ne hij, h⟩))
  have hmem (i) : f i ∈ S := by
    obtain ⟨j, hij, hn⟩ := exists_ne_not_adj_cycleGraph (by omega) i
    exact (splitEdge_adj.mp (adj hij hn)).2.1
  obtain ⟨⟨i, hi⟩, j, hj⟩ := f.mem_range_and_mem_range_of_not_isIndContained hG fun i j hij ↦ by
    rw [compl_adj, compl_adj, splitEdge_adj_iff (hmem i) (hmem j) hij]
  have hij : (cycleGraph n).Adj i j := by
    by_contra hn
    exact (splitEdge_adj.mp (adj (by rintro rfl; exact h.ne (hj.symm.trans hi)) hn)).2.2.2
      (by rw [hi, hj])
  -- the next vertex of the antihole beyond either end is the neighbour of the other end
  obtain ⟨k, l, hik, hjl, hkj, hli, hkl, hkj', hli', hkl'⟩ :=
    exists_adj_adj_not_adj_cycleGraph hn hij
  have outside {w : V} {a b : Fin n} (ha : f a = w) (hw : ∀ x ∈ X, G.Adj w x)
      (hab : (cycleGraph n).Adj a b) : f b ∈ p.support := by
    refine ((hS _).mp (hmem b)).resolve_right fun hX ↦ ?_
    refine ((compl_adj _ _ _).mp (f.map_adj_iff.mpr hab)).2 ?_
    exact (splitEdge_adj_iff_of_ne (hmem a) (hmem b) (hu _ hX).ne.symm (hv _ hX).ne.symm).mpr
      (ha ▸ hw _ hX)
  obtain ⟨a, ha, hal⟩ := mem_support_iff_exists_getVert.mp (outside hi hu hik)
  obtain ⟨b, hb, hbl⟩ := mem_support_iff_exists_getVert.mp (outside hj hv hjl)
  have h₁ := adj hkj hkj'
  have h₂ := adj hli hli'
  have h₃ := adj hkl hkl'
  rw [← ha, hj] at h₁
  rw [← hb, hi] at h₂
  rw [← ha, ← hb, splitEdge_adj_getVert hp hpS hal hbl] at h₃
  have h₁' := (splitEdge_adj_getVert hp hpS hal le_rfl).mp (by rwa [getVert_length])
  have h₂' := (splitEdge_adj_getVert hp hpS hbl (Nat.zero_le _)).mp (by rwa [getVert_zero])
  omega

-- The Roussel–Rubio lemma in the new graph gives a leap of the original one.
private theorem exists_isLeap_of_isBerge_splitEdge (hp : (cons h p).IsHole) (hl : 5 ≤ p.length)
    (hS : ∀ w, w ∈ S ↔ w ∈ p.support ∨ w ∈ X) (hH : (G.splitEdge S u v).IsBerge)
    (hodd : Odd p.length) (hc : (Gᶜ.induce X).Preconnected)
    (hu : ∀ x ∈ X, G.Adj u x) (hv : ∀ x ∈ X, G.Adj v x)
    (hX : ∀ w ∈ p.interior, ¬∀ x ∈ X, G.Adj w x) : ∃ a ∈ X, ∃ b ∈ X, p.IsLeap a b := by
  have hpS (w : V) (hw : w ∈ p.support) : w ∈ S := (hS w).mpr (.inl hw)
  have hXS (x : V) (hx : x ∈ X) : x ∈ S := (hS x).mpr (.inr hx)
  have hadj {w x : V} (hw : w ∈ S) (hx : x ∈ X) : (G.splitEdge S u v).Adj w x ↔ G.Adj w x :=
    splitEdge_adj_iff_of_ne hw (hXS x hx) (hu x hx).ne.symm (hv x hx).ne.symm
  have hcH : ((G.splitEdge S u v)ᶜ.induce X).Preconnected := by
    convert hc using 1
    ext x y
    simp only [induce_adj, compl_adj, hadj (hXS x x.property) y.property]
  obtain ⟨q, hq, hsupp, hlen, hget⟩ := exists_isInducedPath_splitEdge hp hpS
  rcases hH.rousselRubio hcH hq (hlen ▸ hodd)
    (fun x hx ↦ (hadj (hpS _ p.start_mem_support) hx).mpr (hu x hx))
    (fun x hx ↦ (hadj (hpS _ p.end_mem_support) hx).mpr (hv x hx)) with
    hne | ⟨-, a, ha, b, hb, hab⟩ | ⟨h₃, -⟩
  · -- a path with a complete edge and no complete interior vertex is a single edge
    have := (hq.isPath.length_eq_one_and_card_completeEdges_eq_one (fun w hw hwX ↦ ?_) hne).1
    · omega
    · rw [mem_interior, hsupp] at hw
      exact hX w (mem_interior.mpr hw) fun x hx ↦ (hadj (hpS w hw.1) hx).mp (hwX x hx)
  · refine ⟨a, ha, b, hb, by omega, hsupp ▸ hab.left_notMem, hsupp ▸ hab.right_notMem,
      (G.compl_adj _ _).mpr ⟨hab.compl_adj.ne, fun h ↦
        ((compl_adj _ _ _).mp hab.compl_adj).2 ((hadj (hXS a ha) hb).mpr h)⟩,
      fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [← hadj (hpS w hw) ha, hab.adj_left w (hsupp ▸ hw), snd, snd, hget]
    · rw [← hadj (hpS w hw) hb, hab.adj_right w (hsupp ▸ hw), penultimate, penultimate, hget, hlen]
  · omega

/-- **Hats and leaps** (Chudnovsky, Robertson, Seymour and Thomas,
*The strong perfect graph theorem*, 2.10). In a Berge graph, let a hole of length greater than four
be given as a path `p` from `u` to `v` closed by the edge `vu`, and let `X` be an anticonnected set
such that `u` and `v` are the only vertices of the hole adjacent to all of `X`. Then some vertex of
`X` is adjacent to `u` and `v` and to no other vertex of the hole, or `X` contains a leap for
`p`. -/
theorem IsBerge.exists_hat_or_isLeap_of_isHole (hG : G.IsBerge)
    (hc : (Gᶜ.induce X).Preconnected) {p : G.Walk u v} {h : G.Adj v u}
    (hp : (cons h p).IsHole) (hl : 4 < (cons h p).length)
    (hu : ∀ x ∈ X, G.Adj u x) (hv : ∀ x ∈ X, G.Adj v x)
    (hX : ∀ w ∈ p.interior, ¬∀ x ∈ X, G.Adj w x) :
    (∃ x ∈ X, ∀ w ∈ p.support, G.Adj w x ↔ w = u ∨ w = v) ∨
      ∃ a ∈ X, ∃ b ∈ X, p.IsLeap a b := by
  refine or_iff_not_imp_left.mpr fun hhat ↦ ?_
  have hodd : Odd p.length := by
    simpa [Nat.even_add_one] using hG.even_length_of_isHole hp
  have hl₅ : 5 ≤ p.length := by
    have := Nat.odd_iff.mp hodd
    rw [length_cons] at hl
    omega
  have hint (x : V) (hx : x ∈ X) : ∃ w ∈ p.interior, G.Adj w x := by
    by_contra! hno
    refine hhat ⟨x, hx, fun w hw ↦ ⟨fun hwx ↦ ?_, ?_⟩⟩
    · by_contra! hn
      exact hno w (mem_interior.mpr ⟨hw, hn⟩) hwx
    · rintro (rfl | rfl)
      exacts [hu x hx, hv x hx]
  have hS (w : V) : w ∈ {w | w ∈ p.support} ∪ X ↔ w ∈ p.support ∨ w ∈ X := Iff.rfl
  exact exists_isLeap_of_isBerge_splitEdge hp hl₅ hS (isBerge_def.mpr fun n hn ho ↦
    ⟨not_isIndContained_splitEdge hp hS hu hv hint hn (isBerge_def.mp hG n hn ho).1,
      not_isIndContained_compl_splitEdge hp (by omega) hS hu hv hn
        (isBerge_def.mp hG n hn ho).2⟩) hodd hc hu hv hX

end SimpleGraph
