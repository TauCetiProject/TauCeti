/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Data.Set.Countable

import Mathlib.Order.Zorn
import TauCeti.Data.Set.Countable
import TauCeti.Order.SupIndep

/-!
# Kaplansky's theorem on direct summands

Kaplansky proved that a direct summand of a direct sum of countably generated modules is again a
direct sum of countably generated modules, and remarked that the proof is really a piece of
universal algebra. This file proves it for a complete, compactly generated, modular lattice `L`,
which covers the submodule lattice of a module over a ring and the subobject lattice of a module
over a preadditive category. An element of `L` plays the role of a *countably generated*
submodule when it is the supremum of a countable set of compact elements.

For complementary elements `a` and `b`, the element `(c ⊔ a) ⊓ b` is the projection of `c` onto
`b` along `a`. In a modular lattice it behaves like the image of a submodule under the projection
of a direct sum onto a summand: `c` lies below the join of its two projections, the projection of
a compact element is compact, and projection commutes with suprema.

The proof of the main theorem follows Wisbauer's version of Kaplansky's argument. If
`⊤ = ⨆ i, M i` is an independent decomposition into countably generated elements and `N` has a
complement `N'`, a set of indices `I` is *closed* when the projections onto `N` and `N'` of the
chosen generators of each `M i` with `i ∈ I` lie in `⨆ j ∈ I, M j`. Closed sets are closed under
unions, every index lies in a countable closed set, and `⨆ j ∈ I, M j` splits along `N` and `N'`
for closed `I`. Zorn's lemma gives a maximal pair of a closed set `I` and an independent set of
countably generated elements with supremum `N ⊓ ⨆ j ∈ I, M j`, and adjoining a countable closed
set to a closed `I` adds a countably generated complement in the `N`-part, so `I` is everything.

## Main results

* `IsCompl.sup_sup_inf_eq`: joining the projection `(c ⊔ a) ⊓ b` with `a` gives back `c ⊔ a`.
* `IsCompl.le_sup_inf_sup_sup_inf`: an element lies below the join of its projections onto two
  complementary elements.
* `IsCompl.isCompactElement_sup_inf`: projection onto a complemented element preserves
  compactness.
* `IsCompl.sSup_sup_inf`: projection onto a complemented element commutes with suprema.
* `iSupIndep.exists_sSupIndep_of_isCompl`: **Kaplansky's theorem**. If `⊤` is the supremum of an
  independent family of countably generated elements, then every complemented element is the
  supremum of an independent set of countably generated elements.

## References

* I. Kaplansky, *Projective modules*, Ann. of Math. 68 (1958), 372–377, Theorem 1.
* R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach, 1991, 8.10.
-/

public section

section Projection

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L] {a b : L}

/-- In a modular lattice, the projection `(c ⊔ a) ⊓ b` of `c` onto `b` along a complement `a`
recovers `c ⊔ a` after joining with `a`. -/
theorem IsCompl.sup_sup_inf_eq (h : IsCompl a b) (c : L) : a ⊔ (c ⊔ a) ⊓ b = c ⊔ a := by
  rw [inf_comm, ← sup_inf_assoc_of_le b le_sup_right, h.sup_eq_top, top_inf_eq]

/-- In a modular lattice, an element lies below the join of its projections `(c ⊔ b) ⊓ a` onto `a`
along `b` and `(c ⊔ a) ⊓ b` onto `b` along `a`, for complementary `a` and `b`. -/
theorem IsCompl.le_sup_inf_sup_sup_inf (h : IsCompl a b) (c : L) :
    c ≤ (c ⊔ b) ⊓ a ⊔ (c ⊔ a) ⊓ b := by
  have hle : (c ⊔ a) ⊓ b ≤ b ⊔ (c ⊔ b) ⊓ a := inf_le_right.trans le_sup_left
  calc c ≤ (c ⊔ a) ⊓ (c ⊔ b) := le_inf le_sup_left le_sup_left
    _ = ((c ⊔ a) ⊓ b ⊔ a) ⊓ (b ⊔ (c ⊔ b) ⊓ a) := by
        rw [sup_comm ((c ⊔ a) ⊓ b) a, h.sup_sup_inf_eq, h.symm.sup_sup_inf_eq]
    _ = (c ⊔ a) ⊓ b ⊔ a ⊓ (b ⊔ (c ⊔ b) ⊓ a) := sup_inf_assoc_of_le a hle
    _ = (c ⊔ a) ⊓ b ⊔ (c ⊔ b) ⊓ a := by
        rw [inf_comm a, sup_comm b, sup_inf_assoc_of_le b inf_le_right, h.symm.inf_eq_bot,
          sup_bot_eq]
    _ = (c ⊔ b) ⊓ a ⊔ (c ⊔ a) ⊓ b := sup_comm _ _

end Projection

section Complete

variable {L : Type*} [CompleteLattice L] [IsModularLattice L] {a b : L}

/-- In a modular lattice, projection onto a complemented element `b` along `a` commutes with
suprema. -/
theorem IsCompl.sSup_sup_inf (h : IsCompl a b) (s : Set L) :
    (sSup s ⊔ a) ⊓ b = ⨆ x ∈ s, (x ⊔ a) ⊓ b := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ inf_le_inf_right b (sup_le_sup_right (le_sSup hx) a))
  set z := ⨆ x ∈ s, (x ⊔ a) ⊓ b
  have hz : z ≤ b := iSup₂_le fun _ _ ↦ inf_le_right
  have hle : sSup s ⊔ a ≤ z ⊔ a := sup_le (sSup_le fun x hx ↦ ?_) le_sup_right
  · calc (sSup s ⊔ a) ⊓ b ≤ (z ⊔ a) ⊓ b := inf_le_inf_right b hle
      _ = z := by rw [sup_inf_assoc_of_le a hz, h.inf_eq_bot, sup_bot_eq]
  · calc x ≤ x ⊔ a := le_sup_left
      _ = a ⊔ (x ⊔ a) ⊓ b := (h.sup_sup_inf_eq x).symm
      _ ≤ a ⊔ z := sup_le_sup_left (le_iSup₂ (f := fun y (_ : y ∈ s) ↦ (y ⊔ a) ⊓ b) x hx) a
      _ = z ⊔ a := sup_comm _ _

/-- In a compactly generated modular lattice, the projection `(c ⊔ a) ⊓ b` of a compact element
`c` onto `b` along a complement `a` is compact. -/
theorem IsCompl.isCompactElement_sup_inf [IsCompactlyGenerated L] (h : IsCompl a b) {c : L}
    (hc : IsCompactElement c) : IsCompactElement ((c ⊔ a) ⊓ b) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le] at hc ⊢
  intro s hne hdir hle
  -- Cut `s` down to `b`, then add `a` back to capture `c` by compactness.
  let t := (fun x ↦ a ⊔ b ⊓ x) '' s
  have htdir : DirectedOn (· ≤ ·) t := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
    exact ⟨_, ⟨z, hz, rfl⟩, sup_le_sup_left (inf_le_inf_left b hxz) a,
      sup_le_sup_left (inf_le_inf_left b hyz) a⟩
  have hct : c ≤ sSup t := by
    have hb : (c ⊔ a) ⊓ b ≤ ⨆ x ∈ s, b ⊓ x := by
      rw [← hdir.inf_sSup_eq]
      exact le_inf inf_le_right hle
    calc c ≤ a ⊔ (c ⊔ a) ⊓ b := le_sup_left.trans (h.sup_sup_inf_eq c).ge
      _ ≤ a ⊔ ⨆ x ∈ s, b ⊓ x := sup_le_sup_left hb a
      _ ≤ sSup t := sup_le (le_sSup_of_le ⟨hne.some, hne.some_mem, rfl⟩ le_sup_left)
          (iSup₂_le fun x hx ↦ le_sSup_of_le ⟨x, hx, rfl⟩ le_sup_right)
  obtain ⟨_, ⟨x, hx, rfl⟩, hcx⟩ := hc t (hne.image _) htdir hct
  refine ⟨x, hx, ?_⟩
  calc (c ⊔ a) ⊓ b ≤ (a ⊔ b ⊓ x) ⊓ b := inf_le_inf_right b (sup_le hcx le_sup_left)
    _ = b ⊓ x := by
        rw [sup_comm, sup_inf_assoc_of_le a inf_le_left, h.inf_eq_bot, sup_bot_eq]
    _ ≤ x := inf_le_right

end Complete

namespace iSupIndep

/-! ### Kaplansky's theorem -/

variable {L ι : Type*} [CompleteLattice L] [IsModularLattice L]
  {M : ι → L} {N N' : L} {G : ι → Set L} {f : ι → Set ι}

variable (hN : IsCompl N N') (hGM : ∀ i, sSup (G i) = M i)
  (hf : ∀ i, ∀ g ∈ G i, (g ⊔ N') ⊓ N ≤ ⨆ j ∈ f i, M j ∧ (g ⊔ N) ⊓ N' ≤ ⨆ j ∈ f i, M j)
include hN hGM hf

/-- For a closed set of indices `J`, the generators of the `M j` with `j ∈ J` project into
`⨆ j ∈ J, M j`, and this supremum lies below the join of these projections. -/
private theorem projections_of_closed {J : Set ι} (hJ : ∀ j ∈ J, f j ⊆ J) :
    sSup ((fun g ↦ (g ⊔ N') ⊓ N) '' ⋃ j ∈ J, G j) ≤ ⨆ j ∈ J, M j ∧
      sSup ((fun g ↦ (g ⊔ N) ⊓ N') '' ⋃ j ∈ J, G j) ≤ ⨆ j ∈ J, M j ∧
      ⨆ j ∈ J, M j ≤ sSup ((fun g ↦ (g ⊔ N') ⊓ N) '' ⋃ j ∈ J, G j) ⊔
        sSup ((fun g ↦ (g ⊔ N) ⊓ N') '' ⋃ j ∈ J, G j) := by
  have hJM {j} (hj : j ∈ J) : ⨆ i ∈ f j, M i ≤ ⨆ i ∈ J, M i := biSup_mono fun i hi ↦ hJ j hj hi
  refine ⟨sSup_le ?_, sSup_le ?_, iSup₂_le fun j hj ↦ ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨j, hj, hg⟩ := Set.mem_iUnion₂.1 hg
    exact ((hf j g hg).1).trans (hJM hj)
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨j, hj, hg⟩ := Set.mem_iUnion₂.1 hg
    exact ((hf j g hg).2).trans (hJM hj)
  · rw [← hGM j]
    refine sSup_le fun g hg ↦ (hN.le_sup_inf_sup_sup_inf g).trans (sup_le_sup ?_ ?_)
    all_goals exact le_sSup ⟨g, Set.mem_iUnion₂.2 ⟨j, hj, hg⟩, rfl⟩

/-- For a closed set of indices `J`, the `N`-part of `⨆ j ∈ J, M j` is generated by the
projections onto `N` of the generators of the `M j` with `j ∈ J`. -/
private theorem iSup_inf_eq_of_closed {J : Set ι} (hJ : ∀ j ∈ J, f j ⊆ J) :
    (⨆ j ∈ J, M j) ⊓ N = sSup ((fun g ↦ (g ⊔ N') ⊓ N) '' ⋃ j ∈ J, G j) := by
  obtain ⟨h₁, -, h₃⟩ := projections_of_closed hN hGM hf hJ
  have hN₁ : sSup ((fun g ↦ (g ⊔ N') ⊓ N) '' ⋃ j ∈ J, G j) ≤ N :=
    sSup_le fun _ ⟨_, _, hx⟩ ↦ hx ▸ inf_le_right
  have hN₂ : sSup ((fun g ↦ (g ⊔ N) ⊓ N') '' ⋃ j ∈ J, G j) ≤ N' :=
    sSup_le fun _ ⟨_, _, hx⟩ ↦ hx ▸ inf_le_right
  refine le_antisymm ?_ (le_inf h₁ hN₁)
  calc (⨆ j ∈ J, M j) ⊓ N ≤ (sSup ((fun g ↦ (g ⊔ N') ⊓ N) '' ⋃ j ∈ J, G j) ⊔
        sSup ((fun g ↦ (g ⊔ N) ⊓ N') '' ⋃ j ∈ J, G j)) ⊓ N := inf_le_inf_right N h₃
    _ = _ := by rw [sup_inf_assoc_of_le _ hN₁, (hN.symm.disjoint.mono_left hN₂).eq_bot,
        sup_bot_eq]

/-- For a closed set of indices `J`, the supremum `⨆ j ∈ J, M j` splits along `N` and `N'`. -/
private theorem iSup_eq_sup_of_closed {J : Set ι} (hJ : ∀ j ∈ J, f j ⊆ J) :
    ⨆ j ∈ J, M j = (⨆ j ∈ J, M j) ⊓ N ⊔ (⨆ j ∈ J, M j) ⊓ N' := by
  obtain ⟨h₁, h₂, h₃⟩ := projections_of_closed hN hGM hf hJ
  refine le_antisymm (h₃.trans (sup_le_sup (le_inf h₁ ?_) (le_inf h₂ ?_)))
    (sup_le inf_le_left inf_le_left)
  all_goals exact sSup_le fun _ ⟨_, _, hx⟩ ↦ hx ▸ inf_le_right

/-- **The extension step.** If `I` and `K` are closed sets of indices and `K` is countable, the
`N`-part of `⨆ j ∈ I ∪ K, M j` is the internal direct sum of the `N`-part of `⨆ j ∈ I, M j` and a
countably generated element. -/
private theorem exists_extension [IsCompactlyGenerated L] (hM : iSupIndep M) (htop : ⨆ i, M i = ⊤)
    (hG : ∀ i, (G i).Countable ∧ ∀ g ∈ G i, IsCompactElement g) {I K : Set ι}
    (hI : ∀ j ∈ I, f j ⊆ I) (hK : ∀ j ∈ K, f j ⊆ K) (hKc : K.Countable) :
    ∃ D, Disjoint D ((⨆ j ∈ I, M j) ⊓ N) ∧
      (⨆ j ∈ I, M j) ⊓ N ⊔ D = (⨆ j ∈ I ∪ K, M j) ⊓ N ∧
      ∃ t : Set L, t.Countable ∧ (∀ c ∈ t, IsCompactElement c) ∧ sSup t = D := by
  set A := (⨆ j ∈ I, M j) ⊓ N
  set X := (⨆ j ∈ I, M j) ⊓ N' ⊔ ⨆ j ∈ Iᶜ, M j
  set Y := sSup ((fun g ↦ (g ⊔ N') ⊓ N) '' ⋃ j ∈ K, G j)
  have hAX : IsCompl A X :=
    (hN.disjoint.mono inf_le_right inf_le_right).isCompl_sup_right_of_isCompl_sup_left
      (by rw [← iSup_eq_sup_of_closed hN hGM hf hI]; exact hM.isCompl_biSup_biSup_compl htop I)
  have hIK : (⨆ j ∈ I ∪ K, M j) ⊓ N = Y ⊔ A := by
    have hIK' : ∀ j ∈ I ∪ K, f j ⊆ I ∪ K := fun j hj ↦ hj.elim
      (fun h ↦ (hI j h).trans Set.subset_union_left) fun h ↦ (hK j h).trans Set.subset_union_right
    have hA : A = sSup ((fun g ↦ (g ⊔ N') ⊓ N) '' ⋃ j ∈ I, G j) :=
      iSup_inf_eq_of_closed hN hGM hf hI
    rw [iSup_inf_eq_of_closed hN hGM hf hIK', hA, Set.biUnion_union, Set.image_union, sSup_union,
      sup_comm]
  refine ⟨(Y ⊔ A) ⊓ X, hAX.disjoint.symm.mono_left inf_le_right, ?_, ?_⟩
  · rw [inf_comm (Y ⊔ A), ← sup_inf_assoc_of_le X (le_sup_right : A ≤ Y ⊔ A), hAX.sup_eq_top,
      top_inf_eq, hIK]
  -- The projections onto `X` along `A` of the generators of `Y` generate the complement.
  refine ⟨(fun y ↦ (y ⊔ A) ⊓ X) '' ((fun g ↦ (g ⊔ N') ⊓ N) '' ⋃ j ∈ K, G j),
    ((hKc.biUnion fun j _ ↦ (hG j).1).image _).image _, ?_, by rw [sSup_image, hAX.sSup_sup_inf]⟩
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  obtain ⟨j, -, hg⟩ := Set.mem_iUnion₂.1 hg
  exact hAX.isCompactElement_sup_inf (hN.symm.isCompactElement_sup_inf ((hG j).2 g hg))

omit hN hGM hf in
/-- The pairs of a closed set of indices `I` and an independent set of countably generated
elements whose supremum is the `N`-part of `⨆ j ∈ I, M j`. -/
private def pairs (M : ι → L) (N : L) (f : ι → Set ι) : Set (Set ι × Set L) :=
  {p | (∀ j ∈ p.1, f j ⊆ p.1) ∧ sSupIndep p.2 ∧
    (∀ d ∈ p.2, ∃ t : Set L, t.Countable ∧ (∀ c ∈ t, IsCompactElement c) ∧ sSup t = d) ∧
    sSup p.2 = (⨆ j ∈ p.1, M j) ⊓ N}

omit hN hGM hf [IsModularLattice L] in
/-- The componentwise union of a chain of pairs in `pairs M N f` is again such a pair. -/
private theorem iUnion_mem_pairs [IsCompactlyGenerated L] {c : Set (Set ι × Set L)}
    (hcS : c ⊆ pairs M N f) (hc : IsChain (· ≤ ·) c) :
    (⋃ p ∈ c, p.1, ⋃ p ∈ c, p.2) ∈ pairs M N f := by
  have hdir : Directed (· ⊆ ·) fun p : c ↦ p.val.2 := fun p q ↦
    (hc.total p.property q.property).elim (fun h ↦ ⟨q, h.2, le_rfl⟩) fun h ↦ ⟨p, le_rfl, h.2⟩
  refine ⟨fun j hj ↦ ?_, ?_, fun d hd ↦ ?_, ?_⟩
  · obtain ⟨p, hp, hjp⟩ := Set.mem_iUnion₂.1 hj
    exact ((hcS hp).1 j hjp).trans (Set.subset_biUnion_of_mem hp)
  · rw [Set.biUnion_eq_iUnion c fun p _ ↦ p.2]
    exact sSupIndep_iUnion_of_directed hdir fun p ↦ (hcS p.property).2.1
  · obtain ⟨p, hp, hdp⟩ := Set.mem_iUnion₂.1 hd
    exact (hcS hp).2.2.1 d hdp
  · have hM : Directed (· ≤ ·) fun p : c ↦ ⨆ j ∈ p.val.1, M j := fun p q ↦
      (hc.total p.property q.property).elim (fun h ↦ ⟨q, biSup_mono h.1, le_rfl⟩)
        fun h ↦ ⟨p, le_rfl, biSup_mono h.1⟩
    rw [Set.biUnion_eq_iUnion c fun p _ ↦ p.2, Set.biUnion_eq_iUnion c fun p _ ↦ p.1, sSup_iUnion,
      iSup_iUnion, hM.iSup_inf_eq]
    exact iSup_congr fun p ↦ (hcS p.property).2.2.2

omit hN hGM hf in
/-- **Kaplansky's theorem.** In a compactly generated modular lattice, let `⊤` be the supremum of
an independent family `M` of countably generated elements, each the supremum of a countable set of
compact elements. Then every element `N` with a complement is the supremum of an independent set
of countably generated elements.

For the submodule lattice of a module this says that a direct summand of a direct sum of countably
generated modules is again a direct sum of countably generated modules. -/
theorem exists_sSupIndep_of_isCompl [IsCompactlyGenerated L] (hM : iSupIndep M)
    (htop : ⨆ i, M i = ⊤)
    (hMc : ∀ i, ∃ t : Set L, t.Countable ∧ (∀ c ∈ t, IsCompactElement c) ∧ sSup t = M i)
    (hN : IsCompl N N') :
    ∃ s : Set L, sSupIndep s ∧ sSup s = N ∧
      ∀ d ∈ s, ∃ t : Set L, t.Countable ∧ (∀ c ∈ t, IsCompactElement c) ∧ sSup t = d := by
  choose G hGc hG hGM using hMc
  -- The projections of each generator onto `N` and `N'` lie in finitely many of the `M i`.
  have hfin {c : L} (hc : IsCompactElement c) : ∃ F : Set ι, F.Finite ∧ c ≤ ⨆ j ∈ F, M j := by
    obtain ⟨F, hF⟩ := hc.exists_finset_of_le_iSup M (htop ▸ le_top)
    exact ⟨F, F.finite_toSet, hF⟩
  have hsupp (i : ι) : ∃ F : Set ι, F.Countable ∧ ∀ g ∈ G i,
      (g ⊔ N') ⊓ N ≤ ⨆ j ∈ F, M j ∧ (g ⊔ N) ⊓ N' ≤ ⨆ j ∈ F, M j := by
    choose F₁ hF₁ hle₁ using fun g (hg : g ∈ G i) ↦
      hfin (hN.symm.isCompactElement_sup_inf (hG i g hg))
    choose F₂ hF₂ hle₂ using fun g (hg : g ∈ G i) ↦ hfin (hN.isCompactElement_sup_inf (hG i g hg))
    have := (hGc i).to_subtype
    refine ⟨⋃ (g) (hg : g ∈ G i), F₁ g hg ∪ F₂ g hg, ?_, fun g hg ↦ ?_⟩
    · rw [Set.biUnion_eq_iUnion]
      exact Set.countable_iUnion fun g ↦ ((hF₁ _ g.property).union (hF₂ _ g.property)).countable
    have hsub : F₁ g hg ∪ F₂ g hg ⊆ ⋃ (g) (hg : g ∈ G i), F₁ g hg ∪ F₂ g hg :=
      Set.subset_iUnion₂ (s := fun g hg ↦ F₁ g hg ∪ F₂ g hg) g hg
    exact ⟨(hle₁ g hg).trans (biSup_mono fun j hj ↦ hsub (Or.inl hj)),
      (hle₂ g hg).trans (biSup_mono fun j hj ↦ hsub (Or.inr hj))⟩
  choose f hfc hf using hsupp
  -- Zorn's lemma on pairs of a closed set of indices and a decomposition of its `N`-part.
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ (pairs M N f) (fun c hcS hc _ _ ↦
    ⟨(⋃ p ∈ c, p.1, ⋃ p ∈ c, p.2), iUnion_mem_pairs hcS hc,
      fun p hp ↦ ⟨Set.subset_biUnion_of_mem hp, Set.subset_biUnion_of_mem hp⟩⟩)
    (∅, ∅) ⟨by simp, sSupIndep_empty, by simp, by simp⟩
  obtain ⟨⟨hmc, hmi, hmg, hms⟩, hmax⟩ := hm
  have huniv : m.1 = Set.univ := by
    refine Set.eq_univ_of_forall fun k ↦ by_contra fun hk ↦ ?_
    obtain ⟨K, hkK, hKc, hK⟩ :=
      (Set.countable_singleton k).exists_countable_superset_forall_subset hfc
    obtain ⟨D, hD, hDs, hDg⟩ := exists_extension hN hGM hf hM htop (fun i ↦ ⟨hGc i, hG i⟩)
      hmc hK hKc
    have hm' : (m.1 ∪ K, insert D m.2) ∈ pairs M N f := by
      refine ⟨fun j hj ↦ hj.elim (fun h ↦ (hmc j h).trans Set.subset_union_left)
          fun h ↦ (hK j h).trans Set.subset_union_right, hmi.insert (hms ▸ hD), ?_, ?_⟩
      · rintro d (rfl | hd)
        exacts [hDg, hmg d hd]
      · rw [sSup_insert, hms, sup_comm, hDs]
    exact hk ((hmax hm' ⟨Set.subset_union_left, Set.subset_insert D m.2⟩).1
      (Set.subset_union_right (hkK (Set.mem_singleton k))))
  refine ⟨m.2, hmi, ?_, hmg⟩
  rw [hms, huniv]
  simp only [Set.mem_univ, iSup_pos, htop, top_inf_eq]

end iSupIndep
