/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Decomposition.RousselRubio.Parity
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

/-! ### Neighbours in a cycle graph -/

private theorem exists_two_adj_cycleGraph (hn : 3 ≤ n) (i : Fin n) :
    ∃ j k, j ≠ k ∧ (cycleGraph n).Adj i j ∧ (cycleGraph n).Adj i k := by
  have h := isRegularOfDegree_cycleGraph hn i
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_two] at h
  obtain ⟨j, k, hjk, he⟩ := h
  refine ⟨j, k, hjk, ?_, ?_⟩ <;> rw [← mem_neighborFinset, he] <;> simp

private theorem cycleGraph_eq_of_common_adj (hn : 5 ≤ n) {i j k l : Fin n} (hij : i ≠ j)
    (hki : (cycleGraph n).Adj k i) (hkj : (cycleGraph n).Adj k j)
    (hli : (cycleGraph n).Adj l i) (hlj : (cycleGraph n).Adj l j) : k = l := by
  rw [TauCeti.cycleGraph_adj_iff_val (by omega)] at hki hkj hli hlj
  rw [Ne, Fin.ext_iff] at hij
  rw [Fin.ext_iff]
  omega

private theorem exists_ne_not_adj_cycleGraph (hn : 4 ≤ n) (i : Fin n) :
    ∃ j, i ≠ j ∧ ¬(cycleGraph n).Adj i j := by
  refine ⟨if h : i.val + 2 < n then ⟨i + 2, h⟩ else ⟨i + 2 - n, by omega⟩, ?_, ?_⟩
  · rw [Ne, Fin.ext_iff]
    split_ifs <;> simp
    omega
  · rw [TauCeti.cycleGraph_adj_iff_val (by omega)]
    split_ifs <;> simp <;> omega

/-- An edge of a cycle graph on at least five vertices extends at both ends to an induced path. -/
private theorem exists_adj_adj_cycleGraph (hn : 5 ≤ n) {i j : Fin n}
    (hij : (cycleGraph n).Adj i j) :
    ∃ k l, (cycleGraph n).Adj i k ∧ (cycleGraph n).Adj j l ∧ k ≠ j ∧ l ≠ i ∧ k ≠ l ∧
      ¬(cycleGraph n).Adj k j ∧ ¬(cycleGraph n).Adj l i ∧ ¬(cycleGraph n).Adj k l := by
  have other (a b : Fin n) : ∃ c, c ≠ b ∧ (cycleGraph n).Adj a c := by
    obtain ⟨c, d, hcd, hc, hd⟩ := exists_two_adj_cycleGraph (by omega) a
    by_cases hcb : c = b
    exacts [⟨d, hcb ▸ hcd.symm, hd⟩, ⟨c, hcb, hc⟩]
  obtain ⟨k, hkj, hik⟩ := other i j
  obtain ⟨l, hli, hjl⟩ := other j i
  refine ⟨k, l, hik, hjl, hkj, hli, ?_⟩
  simp only [TauCeti.cycleGraph_adj_iff_val (show n ≠ 1 by omega), Ne, Fin.ext_iff] at *
  omega

/-! ### An induced cycle through two vertices complete to a set -/

-- Two vertices `f i`, `f j` of an induced cycle have at most one common neighbour on it. So if
-- both are complete to `X` and `f i` has at most one neighbour outside `X`, the cycle meets `X`
-- in one vertex.
private theorem exists_forall_mem_eq (hn : 5 ≤ n) (f : cycleGraph n ↪g H) {i j : Fin n}
    (hij : i ≠ j) (hX : ∀ x ∈ X, H.Adj x (f i) ∧ H.Adj x (f j)) {y : V}
    (hy : ∀ k, H.Adj (f i) (f k) → f k ∈ X ∨ f k = y) :
    ∃ k, f k ∈ X ∧ (∀ l, f l ∈ X → l = k) ∧ ∀ l, (cycleGraph n).Adj k l → l = i ∨ l = j := by
  obtain ⟨k, hk⟩ : ∃ k, f k ∈ X := by
    obtain ⟨k, l, hkl, hk, hl⟩ := exists_two_adj_cycleGraph (by omega) i
    rcases hy k (f.map_adj_iff.mpr hk) with hk | hk
    · exact ⟨k, hk⟩
    rcases hy l (f.map_adj_iff.mpr hl) with hl | hl
    · exact ⟨l, hl⟩
    · exact (hkl (f.injective (hk.trans hl.symm))).elim
  have adj {l : Fin n} (hl : f l ∈ X) : (cycleGraph n).Adj l i ∧ (cycleGraph n).Adj l j :=
    ⟨f.map_adj_iff.mp (hX _ hl).1, f.map_adj_iff.mp (hX _ hl).2⟩
  refine ⟨k, hk, fun l hl ↦ cycleGraph_eq_of_common_adj hn hij (adj hl).1 (adj hl).2
    (adj hk).1 (adj hk).2, fun l hl ↦ ?_⟩
  have := TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj (adj hk).1 (adj hk).2 hl
  tauto

-- If moreover the other neighbours on the cycle of each vertex of a path from `f i` to `f j` are
-- its neighbours on the path, then the cycle runs along the whole path.
private theorem exists_eq_getVert (hn : 5 ≤ n) (f : cycleGraph n ↪g H) {i j k : Fin n}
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
    obtain ⟨b, c, hbc, hb, hc⟩ := exists_two_adj_cycleGraph (by omega) l
    rcases side hb with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rcases side hc with ⟨_, hc⟩ | ⟨_, hc⟩
    · exact hbc (hb.trans hc.symm)
    · omega
    · omega
    · exact hbc (f.injective (hb.trans hc.symm))

/-! ### Deleting an edge of a hole -/

/-- The graph induced on `S` with the edge `uv` deleted, as a graph on the whole vertex type. -/
private def splitEdge (G : SimpleGraph V) (S : Set V) (u v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S ∧ s(x, y) ≠ s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, Sym2.eq_swap ▸ h.2.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

private theorem splitEdge_adj_iff {x y : V} (hx : x ∈ S) (hy : y ∈ S) (h : s(x, y) ≠ s(u, v)) :
    (G.splitEdge S u v).Adj x y ↔ G.Adj x y :=
  ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', hx, hy, h⟩⟩

private theorem splitEdge_adj_iff_of_ne {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hu : y ≠ u)
    (hv : y ≠ v) : (G.splitEdge S u v).Adj x y ↔ G.Adj x y :=
  splitEdge_adj_iff hx hy (by grind)

-- A cycle graph embedded in the new graph, or in its complement, and avoiding `u` or `v` is
-- already embedded in the old one.
private theorem exists_eq_and_exists_eq {K K' : SimpleGraph V} {W : Type*} {F : SimpleGraph W}
    (f : F ↪g K') (hK : ¬F ⊴ K) (hC : ∀ i j, s(f i, f j) ≠ s(u, v) →
      (K'.Adj (f i) (f j) ↔ K.Adj (f i) (f j))) : (∃ i, f i = u) ∧ ∃ j, f j = v := by
  by_contra huv
  refine hK ⟨⟨f.toEmbedding, fun {i j} ↦ ?_⟩⟩
  refine (hC i j fun he ↦ huv ?_).symm.trans f.map_adj_iff
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [⟨⟨i, h₁⟩, j, h₂⟩, ⟨⟨j, h₂⟩, i, h₁⟩]

variable {p : G.Walk u v} {h : G.Adj v u}

/-- After deletion of the edge joining its ends, the path is induced. -/
private theorem splitEdge_adj_getVert (hp : (cons h p).IsHole) (hS : ∀ w ∈ p.support, w ∈ S)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    (G.splitEdge S u v).Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  have hpath := ((cons_isCycle_iff p h).mp hp.isCycle).1
  have hl := hp.four_le_length
  rw [length_cons] at hl
  have inj {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length)
      (he : p.getVert a = p.getVert b) : a = b := hpath.getVert_injOn ha hb he
  constructor
  · rintro ⟨hadj, -, -, hne⟩
    have hm := hp.isChordless.mem_edges (by simp) (by simp) hadj
    rw [edges_cons, List.mem_cons, Sym2.eq_swap (a := v)] at hm
    obtain ⟨k, hk, he⟩ := p.mk_mem_edges_iff_exists.mp (hm.resolve_left hne)
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have := inj hk.le hi h₁
      have := inj hk hj h₂
      omega
    · have := inj hk.le hj h₁
      have := inj hk hi h₂
      omega
  · have step {k : ℕ} (hk : k < p.length) :
        (G.splitEdge S u v).Adj (p.getVert k) (p.getVert (k + 1)) := by
      refine ⟨p.adj_getVert_succ hk, hS _ (p.getVert_mem_support _),
        hS _ (p.getVert_mem_support _), fun he ↦ ?_⟩
      rw [Sym2.eq_iff, hpath.getVert_eq_start_iff hk.le, hpath.getVert_eq_start_iff hk,
        hpath.getVert_eq_end_iff hk.le, hpath.getVert_eq_end_iff hk] at he
      omega
    rintro (rfl | rfl)
    exacts [step hj, (step hi).symm]

private theorem exists_isInducedPath_splitEdge (hp : (cons h p).IsHole)
    (hS : ∀ w ∈ p.support, w ∈ S) :
    ∃ q : (G.splitEdge S u v).Walk u v, q.IsInducedPath ∧ q.support = p.support ∧
      q.length = p.length ∧ ∀ i, q.getVert i = p.getVert i := by
  have he (e : Sym2 V) (he : e ∈ p.edges) : e ∈ (G.splitEdge S u v).edgeSet := by
    induction e using Sym2.inductionOn with | _ x y =>
    obtain ⟨i, hi, hie⟩ := p.mk_mem_edges_iff_exists.mp he
    rw [← hie]
    exact (splitEdge_adj_getVert hp hS hi.le hi).mpr (.inl rfl)
  refine ⟨p.transfer _ he, ⟨((cons_isCycle_iff p h).mp hp.isCycle).1.transfer he,
    isChordless_iff_forall_mem_edges.mpr fun x y hx hy hxy ↦ ?_⟩, by simp, by simp, by simp⟩
  rw [support_transfer] at hx hy
  obtain ⟨i, rfl, hi⟩ := mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, rfl, hj⟩ := mem_support_iff_exists_getVert.mp hy
  rw [edges_transfer]
  rcases (splitEdge_adj_getVert hp hS hi hj).mp hxy with rfl | rfl
  · exact p.mk_mem_edges_iff_exists.mpr ⟨i, hj, rfl⟩
  · exact Sym2.eq_swap ▸ p.mk_mem_edges_iff_exists.mpr ⟨j, hi, rfl⟩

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
    obtain ⟨j, -, -, hj, -⟩ := exists_two_adj_cycleGraph (by omega) i
    exact (f.map_adj_iff.mpr hj).2.1
  obtain ⟨⟨i, hi⟩, j, hj⟩ := exists_eq_and_exists_eq f hG fun i j ↦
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
  obtain ⟨l, hl⟩ := exists_eq_getVert hn f ((cons_isCycle_iff p h).mp hp.isCycle).1 hi hj huniq
    hends nbr a hal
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
    exact (adj hij hn).2.1
  obtain ⟨⟨i, hi⟩, j, hj⟩ := exists_eq_and_exists_eq f hG fun i j hij ↦ by
    rw [compl_adj, compl_adj, splitEdge_adj_iff (hmem i) (hmem j) hij]
  have hij : (cycleGraph n).Adj i j := by
    by_contra hn
    exact (adj (by rintro rfl; exact h.ne (hj.symm.trans hi)) hn).2.2.2 (by rw [hi, hj])
  -- the next vertex of the antihole beyond either end is the neighbour of the other end
  obtain ⟨k, l, hik, hjl, hkj, hli, hkl, hkj', hli', hkl'⟩ := exists_adj_adj_cycleGraph hn hij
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
  have hpath := ((cons_isCycle_iff p h).mp hp.isCycle).1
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
  · obtain ⟨i, hi, h₁, h₂⟩ := q.exists_complete_positions hne
    -- a complete edge has an end in the interior, since the path is not a single edge
    obtain ⟨j, hj, hj'⟩ : ∃ j, (j = i ∨ j = i + 1) ∧ 0 < j ∧ j < p.length := by
      rcases i.eq_zero_or_pos with rfl | h₀
      exacts [⟨1, by omega⟩, ⟨i, by omega⟩]
    refine (hX _ (hpath.getVert_mem_interior_iff.mpr hj') fun x hx ↦ ?_).elim
    rw [← hget]
    rcases hj with rfl | rfl
    exacts [(h₁ x hx).1, (h₂ x hx).1]
  · refine ⟨a, ha, b, hb, by omega, hsupp ▸ hab.left_notMem, hsupp ▸ hab.right_notMem,
      ⟨hab.compl_adj.ne, fun h ↦ hab.compl_adj.2 ((hadj (hXS a ha) hb).mpr h)⟩,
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
