/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Decomposition.TwoJoin.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Induce
import TauCeti.Combinatorics.SimpleGraph.Perfect.CliqueBlowup
import TauCeti.Combinatorics.SimpleGraph.Perfect.EdgeDeletion
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Logic.Equiv.Fintype

/-!
# Perfection and the blocks of a 2-join

The Cornuéjols–Cunningham theorem characterizes perfection of a graph with a 2-join by
perfection of its two blocks. Consequently a minimal imperfect graph with a 2-join whose
sides each have at least three vertices is an odd cycle, and no minimal imperfect graph
admits a proper 2-join.

We give a colouring argument using Kempe exchanges. On each side keep two representatives
of the opposite attachments and delete the edge between them if present. The representatives
have no common neighbour in this smaller graph, so deletion preserves perfection. Weighting
them reserves enough colours to put the first attachments on opposite sides into complementary
palettes and to bound the total size of the two palettes for the second attachments.

If a colour occurs in both second palettes, another occurs in neither. Try exchanging these
colours on the two-colour components meeting the second attachment on one side. If this
violates the first palette, there is a two-coloured attachment path, even exactly when
the first palette contains the shared colour. Failure on both sides would therefore give
two paths of opposite parities, contrary to the parity forced by the blocks.

## References

* G. Cornuéjols, *The strong perfect graph conjecture*, ICM 2002, vol. III, §3,
  Theorem 3.2 and Corollary 3.3.
* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph
  theorem*, Annals of Mathematics 164 (2006), pp. 53, 56.
-/

namespace SimpleGraph

open scoped Finset

variable {V : Type*} {G : SimpleGraph V} {X Y U S T : Set V} {k : ℕ}

namespace TwoJoin

variable {J : TwoJoin G X Y} {a b c d : V}

/-! ### Reserving colours on one side -/

-- The two representatives need not be adjacent. If they are, discard their edge
-- so that their weights can be chosen independently.
private theorem isPerfect_representatives (J : TwoJoin G X Y)
    (hc : c ∈ J.right.A) (hd : d ∈ J.right.B)
    (hp : (G.induce (insert c (insert d X))).IsPerfect) :
    ((G \ edge c d).induce (insert c (insert d X))).IsPerfect := by
  by_cases he : G.Adj c d
  swap
  · rwa [sdiff_edge _ he]
  let Z := insert c (insert d X)
  let u : Z := ⟨c, by simp [Z]⟩
  let v : Z := ⟨d, by simp [Z]⟩
  have eq : (G \ edge c d).induce Z ⊔ edge u v = G.induce Z := by
    ext x y
    simp only [sup_adj, induce_adj, sdiff_adj, edge_adj, ne_eq, Subtype.ext_iff, u, v]
    grind [adj_comm]
  apply IsPerfect.of_sup_edge_of_isCompleteBetween (x := u) (y := v) (eq.symm ▸ hp)
  intro z hz
  obtain ⟨h₁, h₂⟩ := ((induce Z (G \ edge c d)).mem_commonNeighbors).mp hz
  have hzc : z.val ≠ c := Subtype.coe_ne_coe.mpr h₁.ne'
  have hzd : z.val ≠ d := Subtype.coe_ne_coe.mpr h₂.ne'
  have hx : z.val ∈ X := by
    have hm : z.val ∈ insert c (insert d X) := z.property
    simp only [Set.mem_insert_iff, hzc, hzd, false_or] at hm
    exact hm
  have hA := (J.adj_iff hx (J.right.A_subset hc)).mp (induce_adj.mp h₁.symm).1
  have hB := (J.adj_iff hx (J.right.B_subset hd)).mp (induce_adj.mp h₂.symm).1
  have hl := Set.disjoint_left.mp J.left.disjoint
  have hr := Set.disjoint_left.mp J.right.disjoint
  grind

-- A clique uses at most one representative. If it uses one, its vertices on the
-- retained side all lie in the corresponding attachment set.
private theorem representative_bound (J : TwoJoin G X Y) [Finite U]
    (hc : c ∈ J.right.A) (hd : d ∈ J.right.B)
    {m n : ℕ} (hk : (G.induce U).cliqueNum ≤ k)
    (hm : (G.induce (J.left.A ∩ U)).cliqueNum ≤ m)
    (hn : (G.induce (J.left.B ∩ U)).cliqueNum ≤ n)
    (K : Finset V) (hK : (G \ edge c d).IsClique K)
    [DecidableEq V] [DecidablePred (· ∈ X ∩ U)] :
    #(K.filter (· ∈ X ∩ U)) + (if c ∈ K then k - m else 0) +
      (if d ∈ K then k - n else 0) ≤ k := by
  let L := K.filter (· ∈ X ∩ U)
  have hL : G.IsClique L := (hK.mono sdiff_le).subset (Finset.filter_subset _ _)
  have sub : (L : Set V) ⊆ X ∩ U := fun _ hz ↦ (Finset.mem_filter.mp hz).2
  have bound := (hL.card_le_cliqueNum_induce (sub.trans Set.inter_subset_right)).trans hk
  have adj {z r} (hz : z ∈ L) (hr : r ∈ Y) (hrK : r ∈ K) :=
    (J.adj_iff (sub hz).1 hr).mp (hK (Finset.mem_filter.mp hz).1 hrK
      (J.isCompl.disjoint.ne_of_mem (sub hz).1 hr)).1
  have dis := Set.disjoint_left.mp J.right.disjoint
  by_cases hck : c ∈ K
  · have hdk : d ∉ K := by
      intro h
      have hne := J.right.disjoint.ne_of_mem hc hd
      exact (hK hck h hne).2 ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, hne⟩)
    have ha : (L : Set V) ⊆ J.left.A ∩ U := by
      intro z hz
      exact ⟨((adj hz (J.right.A_subset hc) hck).resolve_right fun h ↦ dis hc h.2).1, (sub hz).2⟩
    have := (hL.card_le_cliqueNum_induce ha).trans hm
    dsimp only [L] at bound this
    simp only [hck, hdk, ↓reduceIte]
    omega
  by_cases hdk : d ∈ K
  · have hb : (L : Set V) ⊆ J.left.B ∩ U := by
      intro z hz
      exact ⟨((adj hz (J.right.B_subset hd) hdk).resolve_left fun h ↦ dis h.2 hd).1, (sub hz).2⟩
    have := (hL.card_le_cliqueNum_induce hb).trans hn
    dsimp only [L] at bound this
    simp only [hck, hdk, ↓reduceIte]
    omega
  simpa [hck, hdk] using bound

-- Only the values on X ∩ U matter. Using ambient functions keeps the paths in G.
private def Fits (G : SimpleGraph V) (L : X.TwoJoinSide) (U : Set V)
    (I P : Set (Fin k)) (f : V → Fin k) : Prop :=
  (∀ ⦃x⦄, x ∈ X ∩ U → ∀ ⦃y⦄, y ∈ X ∩ U → G.Adj x y → f x ≠ f y) ∧
  (∀ ⦃x⦄, x ∈ L.A ∩ U → f x ∈ I) ∧ ∀ ⦃x⦄, x ∈ L.B ∩ U → f x ∈ P

private theorem exists_fits (J : TwoJoin G X Y) [Finite U] [NeZero k]
    (hc : c ∈ J.right.A) (hd : d ∈ J.right.B)
    (hp : (G.induce (insert c (insert d X))).IsPerfect)
    (hk : (G.induce U).cliqueNum ≤ k) (I : Set (Fin k)) {n : ℕ}
    (hm : (G.induce (J.left.A ∩ U)).cliqueNum ≤ I.ncard)
    (hn : (G.induce (J.left.B ∩ U)).cliqueNum ≤ n) :
    ∃ P : Set (Fin k), P.ncard ≤ n ∧ ∃ f, Fits G J.left U I P f := by
  classical
  let w (z : V) := (if z ∈ X ∩ U then 1 else 0) +
    (if z = c then k - I.ncard else 0) + (if z = d then k - n else 0)
  obtain ⟨R, hw, hdis⟩ := (J.isPerfect_representatives hc hd hp).exists_multicoloring_induce
      (w := w) (k := k) (by
    intro K _ hK
    simpa [w, Finset.sum_add_distrib] using J.representative_bound hc hd hk hm hn K hK)
  have hne := J.right.disjoint.ne_of_mem hc hd
  have hxc := Set.disjoint_right.mp J.isCompl.disjoint (J.right.A_subset hc)
  have hxd := Set.disjoint_right.mp J.isCompl.disjoint (J.right.B_subset hd)
  have hrc : (R c).ncard = k - I.ncard := by simpa [w, hxc, hne] using hw c (by simp)
  have hrd : (R d).ncard = k - n := by simpa [w, hxd, hne.symm] using hw d (by simp)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq (R c).toFinset Iᶜ.toFinset (by
    rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card', hrc, Set.ncard_compl,
      Nat.card_fin])
  have hex (x : V) : ∃ i : Fin k, x ∈ X ∩ U → i ∈ R x := by
    by_cases hx : x ∈ X ∩ U
    · simp only [hx, true_implies]
      rw [← Set.nonempty_def, ← Set.ncard_pos, hw x (.inr (.inr hx.1))]
      simp only [w, ite_eq_left hx]
      omega
    exact ⟨0, fun h ↦ (hx h).elim⟩
  choose f hf using hex
  have avoid {x y : V} (hx : x ∈ X ∩ U) (e : G.Adj x y) : f x ∉ R y :=
    Set.disjoint_left.mp (hdis ((sdiff_adj ..).mpr ⟨e, by
      simp [edge_adj, ne_of_mem_of_not_mem hx.1 hxc, ne_of_mem_of_not_mem hx.1 hxd]⟩)) (hf x hx)
  refine ⟨σ '' (R d)ᶜ, ?_, σ ∘ f, fun x hx y hy e he ↦ avoid hx e
    (σ.injective he ▸ hf y hy), ?_, fun x hx ↦ ⟨_, avoid ⟨J.left.B_subset hx.1, hx.2⟩
      (J.isCompleteBetween_B hx.1 hd), rfl⟩⟩
  · rw [Set.ncard_image_of_injective _ σ.injective, Set.ncard_compl, Nat.card_fin, hrd]
    omega
  · intro x hx
    have h := Finset.mem_map' σ.toEmbedding (s := (R c).toFinset) (a := f x)
    simpa [hσ, avoid ⟨J.left.A_subset hx.1, hx.2⟩ (J.isCompleteBetween_A hx.1 hc)] using h

/-! ### Exchanging two colours -/

variable {L : X.TwoJoinSide} {I P Q : Set (Fin k)} {f : V → Fin k} {i j : Fin k}

-- Choose a shortest connection between the attachments in the two colour classes.
-- It is an attachment path on the original side too.
private theorem Fits.path (h : Fits G L U I P f) (hj : j ∉ P)
    {K : Set V} (hK : ∀ x ∈ K, x ∈ X ∩ U ∧ (f x = i ∨ f x = j))
    (ha : a ∈ K) (hb : b ∈ K) (ha' : a ∈ L.A) (hb' : b ∈ L.B)
    (hr : (G.induce K).Reachable ⟨a, ha⟩ ⟨b, hb⟩)
    (hi : i ∈ I ↔ j ∉ I) :
    ∃ (x y : V) (p : G.Walk x y), L.IsAttachmentPath p ∧ (Even p.length ↔ i ∈ I) := by
  classical
  let M : K.TwoJoinSide :=
    ⟨L.A ∩ K, L.B ∩ K, Set.inter_subset_right, Set.inter_subset_right,
      ⟨a, ha', ha⟩, ⟨b, hb', hb⟩, L.disjoint.mono Set.inter_subset_left Set.inter_subset_left⟩
  have hw : M.HasWalk G := Set.TwoJoinSide.hasWalk_def.mpr ⟨_, _, ⟨ha', ha⟩, ⟨hb', hb⟩, hr⟩
  obtain ⟨x, y, p, hp⟩ := hw.exists_isMarkerPath
  have hs : ∀ z ∈ p.support, z ∈ K := fun _ ↦ hp.toIsAttachmentPath.mem
  refine ⟨x, y, p, ⟨hp.start_mem.1, hp.end_mem.1, hp.isInducedPath, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨hzK, hn⟩ := hp.interior_subset hz
    exact ⟨(hK z hzK).1.1, fun e ↦ hn (e.imp (fun he ↦ ⟨he, hzK⟩) fun he ↦ ⟨he, hzK⟩)⟩
  let g : (G.induce K).Coloring Bool := Coloring.mk (fun z ↦ decide (f z.val = i)) (by
    intro z w e
    obtain ⟨hz, hz'⟩ := hK _ z.property
    obtain ⟨hw, hw'⟩ := hK _ w.property
    have := h.1 hz hw (induce_adj.mp e)
    grind)
  have he := g.even_length_iff_congr (p.induce K hs)
  have hg (z : K) : g z = decide (f z.val = i) := rfl
  simp only [Walk.length_induce, hg, decide_eq_true_eq] at he
  obtain ⟨hx, hx'⟩ := hK _ (hs x p.start_mem_support)
  obtain ⟨hy, hy'⟩ := hK _ (hs y p.end_mem_support)
  have := h.2.1 ⟨hp.start_mem.1, hx.2⟩
  have := h.2.2 ⟨hp.end_mem.1, hy.2⟩
  grind

-- Swap i and j on precisely the two-colour components meeting the second attachment.
-- A violation of the first palette witnesses a connection of the required parity.
private theorem Fits.path_of_not_exchange (h : Fits G L U I P f) (hj : j ∉ P)
    (hn : ¬∃ g, Fits G L U I (insert j (P \ {i})) g) :
    ∃ (x y : V) (p : G.Walk x y), L.IsAttachmentPath p ∧ (Even p.length ↔ i ∈ I) := by
  classical
  let K := {x | x ∈ X ∩ U ∧ (f x = i ∨ f x = j)}
  let W (x : V) := ∃ b : K, b.val ∈ L.B ∧ ∃ hx : x ∈ K,
    (G.induce K).Reachable ⟨x, hx⟩ b
  let g (x : V) := if W x then Equiv.swap i j (f x) else f x
  have fixed {x y : V} (hx : x ∈ X ∩ U) (e : G.Adj x y) (hy : W y) (hnx : ¬W x) :
      Equiv.swap i j (f x) = f x := by
    obtain ⟨b, hb, hyK, hr⟩ := hy
    have hnK : x ∉ K := fun hxK ↦ hnx ⟨b, hb, hxK,
      (Adj.reachable (induce_adj.mpr e)).trans hr⟩
    exact Equiv.swap_apply_of_ne_of_ne (fun he ↦ hnK ⟨hx, .inl he⟩) fun he ↦ hnK ⟨hx, .inr he⟩
  by_cases ha : ∀ ⦃x⦄, x ∈ L.A ∩ U → g x ∈ I
  · exfalso
    refine hn ⟨g, ?_, ha, ?_⟩
    · intro x hx y hy e
      have ne := (Equiv.swap i j).injective.ne (h.1 hx hy e)
      dsimp only [g]
      split_ifs with h₁ h₂ h₂
      · exact ne
      · rwa [fixed hy e.symm h₁ h₂] at ne
      · rwa [fixed hx e h₂ h₁] at ne
      · exact h.1 hx hy e
    · intro x hx
      have hm := h.2.2 hx
      by_cases he : f x = i
      · have hxK : x ∈ K := ⟨⟨L.B_subset hx.1, hx.2⟩, .inl he⟩
        have hw : W x := ⟨⟨x, hxK⟩, hx.1, hxK, .refl _⟩
        simp [g, hw, he]
      have hfix := Equiv.swap_apply_of_ne_of_ne he (ne_of_mem_of_not_mem hm hj)
      simp [g, hfix, he, hm]
  push Not at ha
  obtain ⟨x, hx, hx'⟩ := ha
  have hm := h.2.1 hx
  have hw : W x := by by_contra he; simp [g, he, hm] at hx'
  simp only [g, ite_eq_left hw, Equiv.swap_apply_def] at hx'
  obtain ⟨y, hy, hxK, hr⟩ := hw
  exact h.path hj (K := K) (fun _ hz ↦ hz) hxK y.property hx.1 hy hr (by grind)

-- Minimize the overlap while keeping the first palettes complementary.
private theorem disjoint_palettes (J : TwoJoin G X Y)
    (parity : ∀ ⦃a b c d⦄ {p : G.Walk a b} {q : G.Walk c d},
      J.left.IsAttachmentPath p → J.right.IsAttachmentPath q → (Even p.length ↔ Even q.length))
    (hP : ∃ f, Fits G J.left U I P f) (hQ : ∃ f, Fits G J.right U Iᶜ Q f)
    (hle : P.ncard + Q.ncard ≤ k) :
    ∃ (R S : Set (Fin k)), Disjoint R S ∧ (∃ f, Fits G J.left U I R f) ∧
      ∃ f, Fits G J.right U Iᶜ S f := by
  let pairs : Set (Set (Fin k) × Set (Fin k)) := {t | t.1.ncard + t.2.ncard ≤ k ∧
    (∃ f, Fits G J.left U I t.1 f) ∧ ∃ f, Fits G J.right U Iᶜ t.2 f}
  obtain ⟨⟨R, S⟩, ⟨hs, hr, ht⟩, hmin⟩ := Set.exists_min_image pairs
    (fun t ↦ (t.1 ∩ t.2).ncard) (Set.toFinite _) ⟨(P, Q), hle, hP, hQ⟩
  dsimp only at hs hmin
  refine ⟨R, S, ?_, hr, ht⟩
  by_contra hn
  obtain ⟨i, hi, hi'⟩ := Set.not_disjoint_iff.mp hn
  have hlt : (R ∪ S).ncard < (Set.univ : Set (Fin k)).ncard := by
    have := Set.ncard_union_add_ncard_inter R S
    have : 0 < (R ∩ S).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, hi, hi'⟩
    rw [Set.ncard_univ, Nat.card_fin]
    omega
  obtain ⟨j, -, hj⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
  obtain ⟨hjR, hjS⟩ := not_or.mp hj
  obtain ⟨f, hf⟩ := hr
  obtain ⟨g, hg⟩ := ht
  have shrink {A B : Set (Fin k)} (ha : i ∈ A) (hb : i ∈ B) (hj : j ∉ B) :
      (insert j (A \ {i}) ∩ B).ncard < (A ∩ B).ncard :=
    Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (by grind)).mpr ⟨i, ⟨ha, hb⟩, by grind⟩)
  have no_left : ¬∃ f, Fits G J.left U I (insert j (R \ {i})) f := by
    intro h
    have bound := hmin (insert j (R \ {i}), S)
      ⟨by simpa only [Set.ncard_exchange hjR hi] using hs, h, g, hg⟩
    exact (shrink hi hi' hjS).not_ge bound
  have no_right : ¬∃ g, Fits G J.right U Iᶜ (insert j (S \ {i})) g := by
    intro h
    have bound := hmin (R, insert j (S \ {i}))
      ⟨by simpa only [Set.ncard_exchange hjS hi'] using hs, ⟨f, hf⟩, h⟩
    apply (shrink hi' hi hjR).not_ge
    simpa only [Set.inter_comm R S, Set.inter_comm R (insert j (S \ {i}))] using bound
  obtain ⟨_, _, _, hp, ep⟩ := hf.path_of_not_exchange hjR no_left
  obtain ⟨_, _, _, hq, eq⟩ := hg.path_of_not_exchange hjS no_right
  exact iff_not_self (ep.symm.trans ((parity hp hq).trans eq))

/-- If both blocks are Berge, attachment paths on opposite sides have the same parity.
Neither path needs to be the chosen marker of its side. -/
public theorem even_length_iff_of_isBerge_blocks (J : TwoJoin G X Y)
    (hS : J.IsBlock S) (hT : J.symm.IsBlock T)
    (hs : (G.induce S).IsBerge) (ht : (G.induce T).IsBerge)
    {p : G.Walk a b} {q : G.Walk c d}
    (hp : J.left.IsAttachmentPath p) (hq : J.right.IsAttachmentPath q) :
    Even p.length ↔ Even q.length := by
  obtain ⟨_, _, r, hr, rfl⟩ := (isBlock_iff_of_hasWalk hq.hasWalk).mp hS
  rw [isBlock_iff, symm_right, or_iff_left (fun h ↦ h.1 hp.hasWalk)] at hT
  obtain ⟨_, _, s, hs', rfl⟩ := hT
  have h₁ := J.even_length_iff_of_induce hp hr.toIsAttachmentPath hs
    (fun _ hz ↦ .inl (hp.mem hz)) (fun _ hz ↦ .inr hz)
  have h₂ := J.even_length_iff_of_induce hs'.toIsAttachmentPath hr.toIsAttachmentPath hs
    (fun _ hz ↦ .inl (hs'.toIsAttachmentPath.mem hz)) (fun _ hz ↦ .inr hz)
  have h₃ := J.even_length_iff_of_induce hs'.toIsAttachmentPath hq ht
    (fun _ hz ↦ .inr hz) (fun _ hz ↦ .inl (hq.mem hz))
  exact h₁.trans (h₂.symm.trans h₃)

/-! ### Combining the colourings -/

private theorem colorable_induce_of_fits (J : TwoJoin G X Y) {g : V → Fin k}
    (hf : Fits G J.left U I P f) (hg : Fits G J.right U Iᶜ Q g) (hd : Disjoint P Q) :
    (G.induce U).Colorable k := by
  classical
  have cross {x y} (hx : x ∈ X ∩ U) (hy : y ∈ Y ∩ U) (e : G.Adj x y) : f x ≠ g y := by
    rcases (J.adj_iff hx.1 hy.1).mp e with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ne_of_mem_of_not_mem (hf.2.1 ⟨ha, hx.2⟩) (hg.2.1 ⟨hb, hy.2⟩)
    exact hd.ne_of_mem (hf.2.2 ⟨ha, hx.2⟩) (hg.2.2 ⟨hb, hy.2⟩)
  have right (x : U) (hx : x.val ∉ X) : x.val ∈ Y ∩ U :=
    ⟨J.isCompl.compl_eq ▸ (Set.mem_compl hx), x.property⟩
  refine ⟨Coloring.mk (fun x ↦ if x.val ∈ X then f x.val else g x.val) ?_⟩
  intro x y e
  rw [induce_adj] at e
  split_ifs with hx hy hy
  · exact hf.1 ⟨hx, x.property⟩ ⟨hy, y.property⟩ e
  · exact cross ⟨hx, x.property⟩ (right y hy) e
  · exact (cross ⟨hy, y.property⟩ (right x hx) e.symm).symm
  · exact hg.1 (right x hx) (right y hy) e

-- Only two representatives on each side and agreement of path parities are needed.
private theorem isPerfect_of_representatives (J : TwoJoin G X Y)
    (hc : c ∈ J.right.A) (hd : d ∈ J.right.B)
    (ha : a ∈ J.left.A) (hb : b ∈ J.left.B)
    (hp : (G.induce (insert c (insert d X))).IsPerfect)
    (hq : (G.induce (insert a (insert b Y))).IsPerfect)
    (parity : ∀ ⦃x y z w⦄ {p : G.Walk x y} {q : G.Walk z w},
      J.left.IsAttachmentPath p → J.right.IsAttachmentPath q → (Even p.length ↔ Even q.length)) :
    G.IsPerfect := by
  refine isPerfect_iff_forall_colorable.mpr fun s ↦ ?_
  let U : Set V := s
  let k := (G.induce U).cliqueNum
  cases isEmpty_or_nonempty U
  · exact (colorable_zero_iff.mpr inferInstance).mono (Nat.zero_le _)
  have : NeZero k := ⟨(G.induce U).cliqueNum_ne_zero_of_finite⟩
  have bound {A B : Set V} (e : G.IsCompleteBetween A B) :
      (G.induce (A ∩ U)).cliqueNum + (G.induce (B ∩ U)).cliqueNum ≤ k :=
    IsCompleteBetween.cliqueNum_induce_add_le
      (fun _ hx _ hy ↦ e hx.1 hy.1) Set.inter_subset_right Set.inter_subset_right
  have hA := bound J.isCompleteBetween_A
  obtain ⟨I, -, hI⟩ := Set.exists_subset_card_eq (s := Set.univ (α := Fin k))
    (n := (G.induce (J.left.A ∩ U)).cliqueNum) (by rw [Set.ncard_univ, Nat.card_fin]; omega)
  have hI' : (G.induce (J.right.A ∩ U)).cliqueNum ≤ Iᶜ.ncard := by
    rw [Set.ncard_compl, Nat.card_fin, hI]
    omega
  obtain ⟨P, hP, hf⟩ := J.exists_fits hc hd hp (le_refl k) I hI.ge (le_refl _)
  have right := J.symm.exists_fits (k := k) (U := U) (c := a) (d := b)
  rw [symm_right, symm_left] at right
  obtain ⟨Q, hQ, hg⟩ := right ha hb hq (le_refl k) Iᶜ hI' (le_refl _)
  obtain ⟨_, _, hdis, ⟨_, hf'⟩, _, hg'⟩ := J.disjoint_palettes parity hf hg
    ((Nat.add_le_add hP hQ).trans (bound J.isCompleteBetween_B))
  exact J.colorable_induce_of_fits hf' hg' hdis

private theorem IsBlock.exists_representatives (h : J.IsBlock S) (hs : (G.induce S).IsPerfect) :
    ∃ c ∈ J.right.A, ∃ d ∈ J.right.B, (G.induce (insert c (insert d X))).IsPerfect := by
  have subset := h.subset
  suffices ∃ c ∈ J.right.A, ∃ d ∈ J.right.B, c ∈ S ∧ d ∈ S by
    obtain ⟨c, hc, d, hd, h₁, h₂⟩ := this
    exact ⟨c, hc, d, hd, hs.induce_of_subset (Set.insert_subset h₁ (Set.insert_subset h₂ subset))⟩
  rcases isBlock_iff.mp h with ⟨c, d, q, hq, rfl⟩ | ⟨_, c, hc, d, hd, rfl⟩
  · exact ⟨c, hq.start_mem, d, hq.end_mem, .inr q.start_mem_support, .inr q.end_mem_support⟩
  exact ⟨c, hc, d, hd, by simp⟩

/-- **Cornuéjols–Cunningham block theorem.** A graph with a 2-join is perfect if and
only if the two blocks are perfect. The marker on either side can be chosen independently.
This holds on arbitrary vertex types since perfection tests finite induced subgraphs. -/
public theorem isPerfect_iff_isPerfect_blocks (J : TwoJoin G X Y)
    (hS : J.IsBlock S) (hT : J.symm.IsBlock T) :
    G.IsPerfect ↔ (G.induce S).IsPerfect ∧ (G.induce T).IsPerfect := by
  refine ⟨fun h ↦ ⟨h.induce _, h.induce _⟩, ?_⟩
  rintro ⟨hs, ht⟩
  obtain ⟨c, hc, d, hd, hp⟩ := hS.exists_representatives hs
  have hr := hT.exists_representatives ht
  rw [symm_right] at hr
  obtain ⟨a, ha, b, hb, hq⟩ := hr
  exact J.isPerfect_of_representatives hc hd ha hb hp hq fun _ _ _ _ _ _ ↦
    J.even_length_iff_of_isBerge_blocks hS hT hs.isBerge ht.isBerge

/-! ### Minimal imperfect graphs -/

/-- **Cornuéjols–Cunningham corollary.** A minimal imperfect graph admitting a 2-join
with at least three vertices on each side is an odd cycle of length at least five. -/
public theorem exists_iso_cycleGraph (J : TwoJoin G X Y) (hG : G.IsMinimalImperfect)
    (hX : 3 ≤ X.encard) (hY : 3 ≤ Y.encard) :
    ∃ n, 5 ≤ n ∧ Odd n ∧ Nonempty (G ≃g cycleGraph n) := by
  obtain ⟨S, hS⟩ := J.exists_isBlock
  obtain ⟨T, hT⟩ := J.symm.exists_isBlock
  by_cases hs : S = Set.univ
  · subst S
    exact hS.exists_iso_cycleGraph hY hG
  by_cases ht : T = Set.univ
  · subst T
    exact hT.exists_iso_cycleGraph hX hG
  exact (hG.not_isPerfect ((J.isPerfect_iff_isPerfect_blocks hS hT).mpr
    ⟨hG.isPerfect_induce hs, hG.isPerfect_induce ht⟩)).elim

-- If the paths do not cover the graph, use minimality on their union. Otherwise
-- both paths span their respective sides and properness forces both lengths to be odd.
private theorem parity_of_proper (J : TwoJoin G X Y) (hG : G.IsMinimalImperfect)
    (hl : J.left.IsProper G) (hr : J.right.IsProper G)
    {p : G.Walk a b} {q : G.Walk c d}
    (hp : J.left.IsAttachmentPath p) (hq : J.right.IsAttachmentPath q) :
    Even p.length ↔ Even q.length := by
  by_cases h : {z | z ∈ p.support ∨ z ∈ q.support} = Set.univ
  · have cover (z : V) : z ∈ p.support ∨ z ∈ q.support := Set.eq_univ_iff_forall.mp h z
    have ho := (hl.odd_and_three_le_length hp fun z hz ↦
      (cover z).resolve_right fun hw ↦ J.isCompl.disjoint.ne_of_mem hz (hq.mem hw) rfl).1
    have ho' := (hr.odd_and_three_le_length hq fun z hz ↦
      (cover z).resolve_left fun hw ↦ J.isCompl.disjoint.ne_of_mem (hp.mem hw) hz rfl).1
    simp [Nat.not_even_iff_odd.mpr ho, Nat.not_even_iff_odd.mpr ho']
  exact J.even_length_iff_of_induce hp hq (hG.isPerfect_induce h).isBerge
    (fun _ hz ↦ .inl hz) (fun _ hz ↦ .inr hz)

private theorem isPerfect_induce_insert_insert_of_three_le (J : TwoJoin G X Y)
    (hG : G.IsMinimalImperfect)
    (hY : 3 ≤ Y.encard) (c d : V) : (G.induce (insert c (insert d X))).IsPerfect := by
  apply hG.isPerfect_induce
  intro he
  have hsub : Y ⊆ {c, d} := by
    intro z hz
    have hm := Set.eq_univ_iff_forall.mp he z
    have hn := Set.disjoint_right.mp J.isCompl.disjoint hz
    simpa [hn] using hm
  have hle := hY.trans ((Set.encard_mono hsub).trans (Set.encard_insert_le {d} c))
  rw [Set.encard_singleton] at hle
  exact (by decide : ¬(3 : ℕ∞) ≤ 1 + 1) hle

end TwoJoin

/-- A minimal imperfect graph admits no proper 2-join. -/
public theorem IsMinimalImperfect.not_isProperTwoJoin (hG : G.IsMinimalImperfect)
    (X Y : Set V) : ¬G.IsProperTwoJoin X Y := by
  intro h
  obtain ⟨J, hl, hr⟩ := isProperTwoJoin_iff.mp h
  obtain ⟨a, ha⟩ := J.left.A_nonempty
  obtain ⟨b, hb⟩ := J.left.B_nonempty
  obtain ⟨c, hc⟩ := J.right.A_nonempty
  obtain ⟨d, hd⟩ := J.right.B_nonempty
  exact hG.not_isPerfect (J.isPerfect_of_representatives hc hd ha hb
    (J.isPerfect_induce_insert_insert_of_three_le hG hr.three_le_encard c d)
    (J.symm.isPerfect_induce_insert_insert_of_three_le hG hl.three_le_encard a b)
    fun _ _ _ _ _ _ ↦ J.parity_of_proper hG hl hr)

end SimpleGraph
