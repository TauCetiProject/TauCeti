/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Multiset
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Tree
import TauCeti.Combinatorics.SimpleGraph.BranchComponents
import Mathlib.Data.Multiset.Basic
import TauCeti.Data.Fintype.Fiber.Basic
import Mathlib.Data.Fintype.Option

/-!
# Pólya's equation for unlabelled rooted trees

Deleting the root of a rooted tree leaves a forest whose components are rooted at the neighbours
of the deleted root. Up to isomorphism, this gives a bijection between rooted trees with `n + 1`
vertices and multisets of rooted trees with total size `n`. The ordinary generating functions
therefore satisfy Pólya's equation, both in exponential and in product form.

## Main definitions

* `TauCeti.CombinatorialClass.rootedTreeChildren`: the multiset of subtrees below the root.

## Main results

* `TauCeti.CombinatorialClass.rootedTreeChildren_bijective`: deleting the root gives a bijection.
* `TauCeti.CombinatorialClass.ogf_rootedTrees`: Pólya's equation over a commutative `ℚ`-algebra.
* `TauCeti.CombinatorialClass.hasProd_ogf_rootedTrees`: the product form over a commutative
  semiring with any topology, using the product topology on power series.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  (73), p. 71.
* F. Bergeron, G. Labelle, P. Leroux, *Combinatorial Species and Tree-like Structures*, Cambridge
  University Press, 1998, §4.1, (3b), p. 278.
-/

public section

open SimpleGraph

namespace TauCeti.CombinatorialClass

private abbrev RT (n : ℕ) := {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}

private def pack {n : ℕ} (p : RT n) : rootedTrees.Carrier := ⟨n, Quot.mk _ p⟩

private noncomputable def rep (t : rootedTrees.Carrier) : RT t.1 := t.2.out

private theorem pack_rep (t : rootedTrees.Carrier) : pack (rep t) = t := by
  rcases t with ⟨n, t⟩
  -- The carrier of rooted trees is the sigma type of the quotients at each size.
  exact congrArg (fun x : Quot (RootedTreeRel n) ↦ (⟨n, x⟩ : rootedTrees.Carrier))
    (Quot.out_eq t)

private theorem pack_eq_of_iso {n m : ℕ} {p : RT n} {q : RT m}
    (φ : p.val.1 ≃g q.val.1) (hφ : φ p.val.2 = q.val.2) : pack p = pack q := by
  have h : n = m := by simpa using Nat.card_congr φ.toEquiv
  subst h
  exact congrArg (fun x : Quot (RootedTreeRel n) ↦ (⟨n, x⟩ : rootedTrees.Carrier))
    (Quot.sound (rootedTreeRel_iff.2 ⟨φ, hφ⟩))

private theorem iso_of_pack_eq {n m : ℕ} {p : RT n} {q : RT m} (h : pack p = pack q) :
    ∃ φ : p.val.1 ≃g q.val.1, φ p.val.2 = q.val.2 := by
  have hn : n = m := congrArg rootedTrees.size h
  subst hn
  have hq : Quot.mk (RootedTreeRel n) p = Quot.mk _ q :=
    eq_of_heq (Sigma.mk.inj_iff.1
      (show (⟨n, Quot.mk (RootedTreeRel n) p⟩ : Σ k, Quot (RootedTreeRel k)) =
        ⟨n, Quot.mk _ q⟩ from h)).2
  exact rootedTreeRel_iff.1 ((equivalence_rootedTreeRel n).eqvGen_iff.1 (Quot.eq.1 hq))

/-- The class `t` is realized by the rooted graph `(G, r)`. -/
private def Realizes (t : rootedTrees.Carrier) {V : Type} (G : SimpleGraph V) (r : V) : Prop :=
  ∃ φ : G ≃g (rep t).val.1, φ r = (rep t).val.2

private theorem Realizes.iso {t u : rootedTrees.Carrier} {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W} {r : V} {s : W}
    (ht : Realizes t G r) (hu : Realizes u H s) (h : t = u) :
    ∃ φ : G ≃g H, φ r = s := by
  subst h
  obtain ⟨φ, hφ⟩ := ht
  obtain ⟨ψ, hψ⟩ := hu
  exact ⟨φ.trans ψ.symm, by simp [hφ, ← hψ]⟩

private theorem Realizes.unique {t u : rootedTrees.Carrier} {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W} {r : V} {s : W}
    (ht : Realizes t G r) (hu : Realizes u H s) (φ : G ≃g H) (hφ : φ r = s) : t = u := by
  obtain ⟨α, hα⟩ := ht
  obtain ⟨β, hβ⟩ := hu
  rw [← pack_rep t, ← pack_rep u]
  refine pack_eq_of_iso ((α.symm.trans φ).trans β) ?_
  simp [← hα, hφ, hβ]

private theorem Realizes.card {t : rootedTrees.Carrier} {V : Type}
    {G : SimpleGraph V} {r : V} (ht : Realizes t G r) : rootedTrees.size t = Nat.card V := by
  obtain ⟨φ, _⟩ := ht
  have h : Nat.card V = t.1 := by simpa using Nat.card_congr φ.toEquiv
  exact h.symm

private theorem Realizes.trans {t : rootedTrees.Carrier} {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W} {r : V} {s : W}
    (ht : Realizes t H s) (φ : G ≃g H) (hφ : φ r = s) : Realizes t G r := by
  obtain ⟨ψ, hψ⟩ := ht
  exact ⟨φ.trans ψ, by simp [hφ, hψ]⟩

private theorem exists_realizes {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) : ∃ t, Realizes t G r := by
  let e := Finite.equivFin V
  let p : RT (Nat.card V) :=
    ⟨(G.comap e.symm, e r), (Iso.comap e.symm G).isTree_iff.mpr hG⟩
  -- The packed representative is realized by the graph itself.
  have hp : Realizes (pack p) p.val.1 p.val.2 :=
    iso_of_pack_eq (pack_rep (pack p)).symm
  refine ⟨pack p, hp.trans (Iso.comap e.symm G).symm ?_⟩
  simp [p]

private noncomputable def rootedClass {V : Type} [Finite V] (G : SimpleGraph V) (r : V)
    (hG : G.IsTree) : rootedTrees.Carrier := (exists_realizes hG r).choose

private theorem realizes_rootedClass {V : Type} [Finite V] {G : SimpleGraph V} {r : V}
    (hG : G.IsTree) : Realizes (rootedClass G r hG) G r :=
  (exists_realizes hG r).choose_spec

private theorem rootedClass_eq {V W : Type} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} {s : W} {hG : G.IsTree} {t : rootedTrees.Carrier}
    (ht : Realizes t H s) (φ : G ≃g H) (hφ : φ r = s) : rootedClass G r hG = t :=
  (realizes_rootedClass hG).unique ht φ hφ

/-! ### Deleting the root -/

private abbrev Cut {n : ℕ} (p : RT n) := ↥({p.val.2}ᶜ : Set (Fin n))

private abbrev cutGraph {n : ℕ} (p : RT n) : SimpleGraph (Cut p) :=
  p.val.1.induce ({p.val.2}ᶜ : Set (Fin n))

private theorem exists_cutRoot {n : ℕ} (p : RT n) (c : (cutGraph p).ConnectedComponent) :
    ∃ v : c, p.val.1.Adj p.val.2 v.val.val := by
  obtain ⟨x, hx⟩ :=
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl p.property p.val.2).surjective c
  rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply] at hx
  exact ⟨⟨⟨x, Set.mem_compl_singleton_iff.mpr (p.val.1.ne_of_adj x.property).symm⟩, hx⟩,
    x.property⟩

private noncomputable def cutRoot {n : ℕ} (p : RT n) (c : (cutGraph p).ConnectedComponent) : c :=
  (exists_cutRoot p c).choose

private theorem cutRoot_adj {n : ℕ} (p : RT n) (c : (cutGraph p).ConnectedComponent) :
    p.val.1.Adj p.val.2 (cutRoot p c).val.val :=
  (exists_cutRoot p c).choose_spec

private theorem cutRoot_unique {n : ℕ} (p : RT n) (c : (cutGraph p).ConnectedComponent)
    (v : c) (hv : p.val.1.Adj p.val.2 v.val.val) : v = cutRoot p c := by
  let E := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl p.property p.val.2
  let a : p.val.1.neighborSet p.val.2 := ⟨v.val.val, hv⟩
  let b : p.val.1.neighborSet p.val.2 := ⟨(cutRoot p c).val.val, cutRoot_adj p c⟩
  have ha : E a = c := by
    dsimp only [E]
    rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply]
    exact v.property
  have hb : E b = c := by
    dsimp only [E]
    rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply]
    exact (cutRoot p c).property
  have h : a = b := E.injective (ha.trans hb.symm)
  exact Subtype.ext (Subtype.ext (congrArg (fun x : p.val.1.neighborSet p.val.2 ↦ x.val) h))

private theorem cut_isTree {n : ℕ} (p : RT n) (c : (cutGraph p).ConnectedComponent) :
    c.toSimpleGraph.IsTree :=
  (p.property.isAcyclic.induce _).isTree_connectedComponent c


private noncomputable def enum {α β : Type} [Finite α] (f : α → β) : Multiset β :=
  letI := Fintype.ofFinite α
  (Finset.univ : Finset α).val.map f

private theorem enum_equiv {α γ β : Type} [Finite α] [Finite γ]
    (e : α ≃ γ) (f : α → β) (g : γ → β) (h : ∀ a, f a = g (e a)) :
    enum f = enum g := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite γ
  have hf : f = g ∘ e := funext h
  rw [enum, enum, hf, ← Multiset.map_map, Multiset.map_univ_val_equiv]

private theorem enum_sum {α β : Type} [Finite α] (f : α → β) (w : β → ℕ) :
    ((enum f).map w).sum = @Finset.sum α ℕ _ (@Finset.univ α (Fintype.ofFinite α))
      (fun a ↦ w (f a)) := by
  let := Fintype.ofFinite α
  rw [enum, Multiset.map_map]
  exact Finset.sum_map_val _ _

/-! ### Attaching a common root -/

section Cone

variable {ι : Type} {V : ι → Type}

private def sigmaGraph (G : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) where
  Adj x y := ∃ (i : ι) (a b : V i), x = ⟨i, a⟩ ∧ y = ⟨i, b⟩ ∧ (G i).Adj a b
  symm := ⟨by
    rintro x y ⟨i, a, b, rfl, rfl, h⟩
    exact ⟨i, b, a, rfl, rfl, h.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨i, a, b, rfl, h, hab⟩
    have : a = b := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    subst this
    exact (G i).loopless.irrefl a hab⟩

private theorem sigmaGraph_adj_same (G : ∀ i, SimpleGraph (V i)) (i : ι) (a b : V i) :
    (sigmaGraph G).Adj ⟨i, a⟩ ⟨i, b⟩ ↔ (G i).Adj a b := by
  constructor
  · rintro ⟨j, x, y, hx, hy, h⟩
    cases hx
    cases hy
    exact h
  · intro h
    exact ⟨i, a, b, rfl, rfl, h⟩

private theorem sigmaGraph_index (G : ∀ i, SimpleGraph (V i)) {x y : Σ i, V i}
    (h : (sigmaGraph G).Adj x y) : x.1 = y.1 := by
  obtain ⟨i, a, b, rfl, rfl, _⟩ := h
  rfl

private def cone (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) :
    SimpleGraph (Option (Σ i, V i)) where
  Adj x y := match x, y with
    | none, none => False
    | none, some y => y.2 = r y.1
    | some x, none => x.2 = r x.1
    | some x, some y => (sigmaGraph G).Adj x y
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact (sigmaGraph G).loopless.irrefl x h⟩

private def coneIncl (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) (i : ι) :
    G i →g cone G r where
  toFun v := some ⟨i, v⟩
  map_rel' {a b} h := (sigmaGraph_adj_same G i a b).2 h

private theorem cone_isTree [Finite ι] [∀ i, Finite (V i)]
    (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) (hG : ∀ i, (G i).IsTree) :
    (cone G r).IsTree := by
  classical
  let := Fintype.ofFinite ι
  have hreach : ∀ x, (cone G r).Reachable none x := by
    rintro (_ | ⟨i, v⟩)
    · exact .refl _
    · have h : (cone G r).Adj none (some ⟨i, r i⟩) := by
        -- The common root is adjacent to the root of each member of the family.
        exact Eq.refl (r i)
      exact h.reachable.trans (((hG i).connected.preconnected (r i) v).map (coneIncl G r i))
  have hconn : (cone G r).Connected :=
    { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨none⟩ }
  let F : ((Σ i, (G i).edgeSet) ⊕ ι) → Sym2 (Option (Σ i, V i)) :=
    Sum.elim (fun x ↦ Sym2.map (fun v ↦ some ⟨x.1, v⟩) x.2.val)
      (fun i ↦ s(none, some ⟨i, r i⟩))
  have hF : ∀ e ∈ (cone G r).edgeSet, e ∈ Set.range F := by
    intro e
    refine Sym2.ind (fun x y h => ?_) e
    rcases x with _ | x <;> rcases y with _ | y
    · exact False.elim h
    · rcases y with ⟨i, v⟩
      have hv : v = r i := h
      subst hv
      exact ⟨.inr i, rfl⟩
    · rcases x with ⟨i, v⟩
      have hv : v = r i := h
      subst hv
      exact ⟨.inr i, Sym2.eq_swap⟩
    · obtain ⟨i, a, b, rfl, rfl, hab⟩ := h
      exact ⟨.inl ⟨i, ⟨s(a, b), hab⟩⟩, rfl⟩
  have hcard : Nat.card (cone G r).edgeSet ≤
      Nat.card ((Σ i, (G i).edgeSet) ⊕ ι) := by
    let f := fun x : (cone G r).edgeSet ↦ (hF x.val x.property).choose
    apply Nat.card_le_card_of_injective f
    intro x y hxy
    apply Subtype.ext
    rw [← (hF x.val x.property).choose_spec, ← (hF y.val y.property).choose_spec]
    exact congrArg F hxy
  refine isTree_iff_connected_and_card.2
    ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  have hsum : Nat.card ((Σ i, (G i).edgeSet) ⊕ ι) = Nat.card (Σ i, V i) := by
    rw [Nat.card_sum, Nat.card_sigma, Nat.card_sigma, Nat.card_eq_fintype_card (α := ι)]
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (isTree_iff_connected_and_card.1 (hG i)).2
  rw [hsum] at hcard
  let := Fintype.ofFinite (Σ i, V i)
  rw [Nat.card_eq_fintype_card (α := Option (Σ i, V i)), Fintype.card_option,
    ← Nat.card_eq_fintype_card]
  omega

end Cone

private noncomputable def childrenOf {n : ℕ} (p : RT n) : Multiset rootedTrees.Carrier :=
  enum fun c : (cutGraph p).ConnectedComponent ↦
    rootedClass c.toSimpleGraph (cutRoot p c) (cut_isTree p c)

/-! ### Recognizing the components of a common-root construction -/

private theorem childrenOf_cone {n : ℕ} (p : RT n) {ι : Type} [Finite ι] {V : ι → Type}
    [∀ i, Finite (V i)] (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)
    (hG : ∀ i, (G i).IsTree) (φ : cone G r ≃g p.val.1) (hφ : φ none = p.val.2) :
    childrenOf p = enum (fun i ↦ rootedClass (G i) (r i) (hG i)) := by
  classical
  let f : (Σ i, V i) → Cut p := fun x ↦
    ⟨φ (some x), by
      rw [Set.mem_compl_singleton_iff, ← hφ]
      exact φ.injective.ne (Option.some_ne_none x)⟩
  have hadj : ∀ x y, (cutGraph p).Adj (f x) (f y) ↔ (sigmaGraph G).Adj x y := by
    intro x y
    exact φ.map_rel_iff
  have hinj : Function.Injective f := by
    intro x y h
    exact Option.some.inj (φ.injective (congrArg Subtype.val h))
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨x, hx⟩ := φ.surjective v.val
    rcases x with _ | x
    · exact (v.property (hx.symm.trans hφ)).elim
    · exact ⟨x, Subtype.ext hx⟩
  let F : sigmaGraph G →g cutGraph p := ⟨f, fun h ↦ (hadj _ _).2 h⟩
  have hindex : ∀ x y : Σ i, V i,
      (cutGraph p).Reachable (f x) (f y) → x.1 = y.1 := by
    intro x y h
    -- Surjectivity lets every walk in the deleted graph be followed by the index.
    have key : ∀ {u v : Cut p}, (cutGraph p).Walk u v →
        ∀ x y, f x = u → f y = v → x.1 = y.1 := by
      intro u v w
      induction w with
      | nil =>
        intro x y hx hy
        exact congrArg Sigma.fst (hinj (hx.trans hy.symm))
      | @cons u v w huv _rest ih =>
        intro x y hx hy
        obtain ⟨z, hz⟩ := hsurj v
        have hxz : (sigmaGraph G).Adj x z := (hadj x z).1 (by simpa [hx, hz] using huv)
        exact (sigmaGraph_index G hxz).trans (ih z y hz hy)
    exact h.elim fun w ↦ key w x y rfl rfl
  let C : ι → (cutGraph p).ConnectedComponent :=
    fun i ↦ (cutGraph p).connectedComponentMk (f ⟨i, r i⟩)
  have hmem : ∀ (i : ι) (v : V i), f ⟨i, v⟩ ∈ C i := by
    intro i v
    apply (ConnectedComponent.mem_supp_iff (C i) _).2
    apply ConnectedComponent.eq.2
    let inc : G i →g sigmaGraph G :=
      ⟨fun a ↦ ⟨i, a⟩, fun h ↦ (sigmaGraph_adj_same G i _ _).2 h⟩
    exact (((hG i).connected.preconnected v (r i)).map (F.comp inc))
  have hCinj : Function.Injective C := by
    intro i j h
    exact hindex ⟨i, r i⟩ ⟨j, r j⟩ (ConnectedComponent.eq.1 h)
  have hCsurj : Function.Surjective C := by
    intro c
    obtain ⟨v, hv⟩ := c.nonempty_supp
    obtain ⟨⟨i, a⟩, rfl⟩ := hsurj v
    exact ⟨i, (hmem i a).symm.trans hv⟩
  let E : ι ≃ (cutGraph p).ConnectedComponent := Equiv.ofBijective C ⟨hCinj, hCsurj⟩
  apply (enum_equiv E _ _ ?_).symm
  intro i
  symm
  let g : V i → C i := fun v ↦ ⟨f ⟨i, v⟩, hmem i v⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      exact eq_of_heq (Sigma.mk.inj_iff.1 (hinj (congrArg Subtype.val h))).2
    · intro v
      obtain ⟨⟨j, a⟩, ha⟩ := hsurj v.val
      have hj : j = i := by
        apply hindex ⟨j, a⟩ ⟨i, r i⟩
        apply ConnectedComponent.eq.1
        rw [ha]
        exact v.property
      subst hj
      exact ⟨a, Subtype.ext ha⟩
  let ψ : G i ≃g (C i).toSimpleGraph :=
    ⟨Equiv.ofBijective g hg, by
      intro a b
      exact (hadj ⟨i, a⟩ ⟨i, b⟩).trans (sigmaGraph_adj_same G i a b)⟩
  refine rootedClass_eq (realizes_rootedClass (hG i)) ψ.symm ?_
  apply ψ.injective
  rw [RelIso.apply_symm_apply]
  symm
  apply cutRoot_unique
  change p.val.1.Adj p.val.2 (φ (some ⟨i, r i⟩))
  rw [← hφ]
  exact φ.map_rel_iff.2 (show (cone G r).Adj none (some ⟨i, r i⟩) from rfl)

/-! ### Every rooted tree is the common-root construction on its components -/

private theorem exists_cone_iso {n : ℕ} (p : RT n) :
    ∃ φ : cone (fun c : (cutGraph p).ConnectedComponent ↦ c.toSimpleGraph) (cutRoot p) ≃g
      p.val.1, φ none = p.val.2 := by
  let f : Option (Σ c : (cutGraph p).ConnectedComponent, c) → Fin n
    | none => p.val.2
    | some ⟨_, v⟩ => v.val.val
  have hinj : Function.Injective f := by
    rintro (_ | ⟨c, v⟩) (_ | ⟨d, w⟩) h
    · rfl
    · exact (w.val.property h.symm).elim
    · exact (v.val.property h).elim
    · have hvw : v.val = w.val := Subtype.ext h
      have hcd : c = d := by
        have hv := (ConnectedComponent.mem_supp_iff c _).1 v.property
        have hw := (ConnectedComponent.mem_supp_iff d _).1 w.property
        rw [← hv, ← hw, hvw]
      subst hcd
      have : v = w := Subtype.ext hvw
      subst this
      rfl
  have hsurj : Function.Surjective f := by
    intro v
    by_cases hv : v = p.val.2
    · exact ⟨none, hv.symm⟩
    · let w : Cut p := ⟨v, hv⟩
      exact ⟨some ⟨(cutGraph p).connectedComponentMk w, ⟨w, rfl⟩⟩, rfl⟩
  refine ⟨⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩, rfl⟩
  rintro (_ | ⟨c, v⟩) (_ | ⟨d, w⟩)
  · simp [f, cone]
  · change p.val.1.Adj p.val.2 w.val.val ↔ w = cutRoot p d
    exact ⟨cutRoot_unique p d w, fun h ↦ h ▸ cutRoot_adj p d⟩
  · change p.val.1.Adj v.val.val p.val.2 ↔ v = cutRoot p c
    rw [adj_comm]
    exact ⟨cutRoot_unique p c v, fun h ↦ h ▸ cutRoot_adj p c⟩
  · change p.val.1.Adj v.val.val w.val.val ↔
      (sigmaGraph (fun c : (cutGraph p).ConnectedComponent ↦ c.toSimpleGraph)).Adj
        ⟨c, v⟩ ⟨d, w⟩
    constructor
    · intro h
      have hcut : (cutGraph p).Adj v.val w.val := h
      have hcd : c = d := by
        rw [← (ConnectedComponent.mem_supp_iff c _).1 v.property,
          ← (ConnectedComponent.mem_supp_iff d _).1 w.property]
        exact ConnectedComponent.connectedComponentMk_eq_of_adj hcut
      subst hcd
      exact (sigmaGraph_adj_same (fun c : (cutGraph p).ConnectedComponent ↦ c.toSimpleGraph)
        c v w).2 hcut
    · rintro ⟨k, a, b, ha, hb, hab⟩
      have hv := congrArg (fun x : Σ c : (cutGraph p).ConnectedComponent, c ↦ x.2.val.val) ha
      have hw := congrArg (fun x : Σ c : (cutGraph p).ConnectedComponent, c ↦ x.2.val.val) hb
      exact hv.symm ▸ hw.symm ▸ hab

private theorem childrenOf_eq_of_iso {n : ℕ} {p q : RT n}
    (h : RootedTreeRel n p q) : childrenOf p = childrenOf q := by
  obtain ⟨φ, hφ⟩ := rootedTreeRel_iff.1 h
  obtain ⟨α, hα⟩ := exists_cone_iso p
  have hp := childrenOf_cone p _ _ (cut_isTree p) α hα
  have hq := childrenOf_cone q _ _ (cut_isTree p) (α.trans φ) (by simp [hα, hφ])
  exact hp.trans hq.symm

/-- The multiset of isomorphism classes of the rooted subtrees obtained by deleting the root of
`t`. Each subtree is rooted at the neighbour of the deleted root that belongs to it. -/
noncomputable def rootedTreeChildren (t : rootedTrees.Carrier) : Multiset rootedTrees.Carrier :=
  Quot.lift childrenOf (fun _ _ h ↦ childrenOf_eq_of_iso h) t.2

private theorem rootedTreeChildren_pack {n : ℕ} (p : RT n) :
    rootedTreeChildren (pack p) = childrenOf p := by
  -- Unfold the carrier synonym to reduce the quotient lift on a representative.
  exact (Quot.lift_mk childrenOf (fun _ _ h ↦ childrenOf_eq_of_iso h) p)


/-- For a rooted tree represented by `p`, deleting its root `p.val.2` gives one child for each
connected component of the graph induced on the remaining vertices. Each child, represented by
`q`, is isomorphic to its component through an isomorphism sending the root of `q` to a neighbour
of `p.val.2`. -/
theorem rootedTreeChildren_apply {n : ℕ}
    (p : {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree})
    [Fintype (p.val.1.induce ({p.val.2}ᶜ : Set (Fin n))).ConnectedComponent] :
    ∃ f : (p.val.1.induce ({p.val.2}ᶜ : Set (Fin n))).ConnectedComponent →
        rootedTrees.Carrier,
      rootedTreeChildren (⟨n, Quot.mk (RootedTreeRel n) p⟩ : rootedTrees.Carrier) =
          Finset.univ.val.map f ∧
      ∀ c : (p.val.1.induce ({p.val.2}ᶜ : Set (Fin n))).ConnectedComponent,
        ∃ m : ℕ, ∃ q : {q : SimpleGraph (Fin m) × Fin m // q.1.IsTree},
          ∃ v : c, ∃ φ : q.val.1 ≃g c.toSimpleGraph,
            f c = (⟨m, Quot.mk (RootedTreeRel m) q⟩ : rootedTrees.Carrier) ∧
              p.val.1.Adj p.val.2 v.val.val ∧ φ q.val.2 = v := by
  let f : (cutGraph p).ConnectedComponent → rootedTrees.Carrier :=
    fun c ↦ rootedClass c.toSimpleGraph (cutRoot p c) (cut_isTree p c)
  refine ⟨f, ?_, ?_⟩
  · -- The explicit representative is the packed tree of the private computation lemma.
    change rootedTreeChildren (pack p) = _
    rw [rootedTreeChildren_pack, childrenOf, enum]
    congr 3
    exact Subsingleton.elim _ _
  · intro c
    obtain ⟨φ, hφ⟩ := realizes_rootedClass (cut_isTree p c)
    refine ⟨(f c).1, rep (f c), cutRoot p c, φ.symm,
      (pack_rep (f c)).symm, cutRoot_adj p c, ?_⟩
    rw [← hφ]
    exact φ.symm_apply_apply _

/-- Deleting the root removes exactly one vertex, so the subtrees below the root of a tree on
`n` vertices have total size one less than `n`. -/
theorem size_rootedTreeChildren (t : rootedTrees.Carrier) :
    rootedTrees.mset.size (rootedTreeChildren t) + 1 = rootedTrees.size t := by
  classical
  rcases t with ⟨n, t⟩
  induction t using Quot.ind with
  | _ p =>
    change rootedTrees.mset.size (rootedTreeChildren (pack p)) + 1 = n
    rw [rootedTreeChildren_pack, size_mset, childrenOf, enum_sum]
    let := Fintype.ofFinite (cutGraph p).ConnectedComponent
    have hs : (∑ c : (cutGraph p).ConnectedComponent,
        rootedTrees.size (rootedClass c.toSimpleGraph (cutRoot p c) (cut_isTree p c))) =
        Nat.card (Cut p) := by
      calc
        _ = ∑ c : (cutGraph p).ConnectedComponent, (c.supp).ncard := by
          apply Finset.sum_congr rfl
          intro c _
          rw [(realizes_rootedClass (cut_isTree p c)).card, ConnectedComponent.ncard_supp]
        _ = _ := (cutGraph p).sum_connectedComponent_ncard_supp
    rw [hs]
    obtain ⟨φ, _⟩ := exists_cone_iso p
    have hcard := Nat.card_congr φ.toEquiv
    let := Fintype.ofFinite (Σ c : (cutGraph p).ConnectedComponent, c)
    rw [Nat.card_eq_fintype_card (α := Option (Σ c : (cutGraph p).ConnectedComponent, c)),
      Fintype.card_option, ← Nat.card_eq_fintype_card,
      ← Nat.card_congr (cutGraph p).verticesEquivSigmaConnectedComponent] at hcard
    simpa using hcard

private theorem enum_toList {α : Type} (s : Multiset α) :
    enum (fun i : Fin s.toList.length ↦ s.toList.get i) = s := by
  rw [enum]
  have hu : @Finset.univ (Fin s.toList.length) (Fintype.ofFinite _) =
      (Finset.univ : Finset (Fin s.toList.length)) := Finset.ext fun _ ↦ by simp
  rw [hu, Fin.univ_val_map, List.ofFn_get]
  exact Multiset.coe_toList s

/-- Every multiset of rooted trees arises by deleting the root of some rooted tree: attach all
members of the multiset to a new common root. -/
theorem rootedTreeChildren_surjective : Function.Surjective rootedTreeChildren := by
  classical
  intro s
  let ι := Fin s.toList.length
  let G : ∀ i : ι, SimpleGraph (Fin (s.toList.get i).1) :=
    fun i ↦ (rep (s.toList.get i)).val.1
  let r : ∀ i : ι, Fin (s.toList.get i).1 := fun i ↦ (rep (s.toList.get i)).val.2
  have hG : ∀ i, (G i).IsTree := fun i ↦ (rep (s.toList.get i)).property
  let t := rootedClass (cone G r) none (cone_isTree G r hG)
  obtain ⟨φ, hφ⟩ := (realizes_rootedClass (G := cone G r) (r := none) (cone_isTree G r hG))
  refine ⟨t, ?_⟩
  rw [← pack_rep t, rootedTreeChildren_pack]
  rw [childrenOf_cone (rep t) G r hG φ hφ]
  calc
    enum (fun i ↦ rootedClass (G i) (r i) (hG i)) =
        enum (fun i : ι ↦ s.toList.get i) := by
      apply enum_equiv (Equiv.refl _)
      intro i
      refine rootedClass_eq (G := G i) (H := G i) ?_ Iso.refl rfl
      have hr : Realizes (pack (rep (s.toList.get i)))
          (rep (s.toList.get i)).val.1 (rep (s.toList.get i)).val.2 :=
        iso_of_pack_eq (pack_rep (pack (rep (s.toList.get i)))).symm
      rwa [pack_rep] at hr
    _ = s := enum_toList s

/-- A multiset of rooted trees determines, up to isomorphism, the tree obtained by attaching all
of them to a new root. -/
theorem rootedTreeChildren_injective : Function.Injective rootedTreeChildren := by
  classical
  rintro ⟨n, t⟩ ⟨m, u⟩ h
  induction t using Quot.ind with
  | _ p =>
  induction u using Quot.ind with
  | _ q =>
    change rootedTreeChildren (pack p) = rootedTreeChildren (pack q) at h
    rw [rootedTreeChildren_pack, rootedTreeChildren_pack] at h
    rw [childrenOf, childrenOf] at h
    let := Fintype.ofFinite (cutGraph p).ConnectedComponent
    let := Fintype.ofFinite (cutGraph q).ConnectedComponent
    obtain ⟨σ, hσ⟩ := Function.exists_equiv_of_map_univ_eq h
    have each : ∀ c : (cutGraph p).ConnectedComponent,
        ∃ ψ : c.toSimpleGraph ≃g (σ c).toSimpleGraph,
          ψ (cutRoot p c) = cutRoot q (σ c) := by
      intro c
      exact (realizes_rootedClass (cut_isTree p c)).iso
        (realizes_rootedClass (cut_isTree q (σ c))) (congrFun hσ c).symm
    choose ψ hψ using each
    let F : (Σ c : (cutGraph p).ConnectedComponent, c) ≃
        (Σ d : (cutGraph q).ConnectedComponent, d) :=
      Equiv.sigmaCongr σ (fun c ↦ (ψ c).toEquiv)
    have hforward : ∀ x y,
        (sigmaGraph (fun c : (cutGraph p).ConnectedComponent ↦ c.toSimpleGraph)).Adj x y →
        (sigmaGraph (fun c : (cutGraph q).ConnectedComponent ↦ c.toSimpleGraph)).Adj
          (F x) (F y) := by
      rintro x y ⟨c, a, b, rfl, rfl, hab⟩
      exact ⟨σ c, ψ c a, ψ c b, rfl, rfl, (ψ c).map_rel_iff.2 hab⟩
    have hbackward : ∀ x y,
        (sigmaGraph (fun c : (cutGraph q).ConnectedComponent ↦ c.toSimpleGraph)).Adj
          (F x) (F y) →
        (sigmaGraph (fun c : (cutGraph p).ConnectedComponent ↦ c.toSimpleGraph)).Adj x y := by
      rintro ⟨c, a⟩ ⟨d, b⟩ ⟨k, u, v, hu, hv, huv⟩
      have hc : σ c = k := congrArg Sigma.fst hu
      have hd : σ d = k := congrArg Sigma.fst hv
      have hcd : c = d := σ.injective (hc.trans hd.symm)
      subst hcd
      have hsame :
          (sigmaGraph (fun c : (cutGraph q).ConnectedComponent ↦ c.toSimpleGraph)).Adj
            ⟨σ c, ψ c a⟩ ⟨σ c, ψ c b⟩ := ⟨k, u, v, hu, hv, huv⟩
      exact (sigmaGraph_adj_same _ c a b).2
        ((ψ c).map_rel_iff.1 ((sigmaGraph_adj_same _ _ _ _).1 hsame))
    have hroot : ∀ c : (cutGraph p).ConnectedComponent,
        ∀ a : c, ψ c a = cutRoot q (σ c) ↔ a = cutRoot p c := by
      intro c a
      rw [← hψ c]
      exact (ψ c).injective.eq_iff
    let Γ : cone (fun c : (cutGraph p).ConnectedComponent ↦ c.toSimpleGraph) (cutRoot p) ≃g
        cone (fun c : (cutGraph q).ConnectedComponent ↦ c.toSimpleGraph) (cutRoot q) :=
      ⟨Equiv.optionCongr F, by
        rintro (_ | ⟨c, a⟩) (_ | ⟨d, b⟩)
        · rfl
        · exact hroot d b
        · exact hroot c a
        · exact ⟨hbackward _ _, hforward _ _⟩⟩
    obtain ⟨α, hα⟩ := exists_cone_iso p
    obtain ⟨β, hβ⟩ := exists_cone_iso q
    refine pack_eq_of_iso ((α.symm.trans Γ).trans β) ?_
    have hα' : α.symm p.val.2 = none := by rw [← hα, RelIso.symm_apply_apply]
    simp only [RelIso.trans_apply, hα']
    change β none = q.val.2
    exact hβ

/-- Deleting the root gives a bijection between rooted trees and finite multisets of rooted
trees, with multiplicities recording repeated isomorphic subtrees. -/
theorem rootedTreeChildren_bijective : Function.Bijective rootedTreeChildren :=
  ⟨rootedTreeChildren_injective, rootedTreeChildren_surjective⟩

/-- The equivalence attaching a new common root to a multiset of rooted trees. Its inverse
deletes the root. -/
noncomputable def msetRootedTreesEquivRootedTrees :
    rootedTrees.mset.Carrier ≃ rootedTrees.Carrier :=
  (Equiv.ofBijective rootedTreeChildren rootedTreeChildren_bijective).symm

@[simp]
theorem rootedTreeChildren_msetRootedTreesEquivRootedTrees (s : rootedTrees.mset.Carrier) :
    rootedTreeChildren (msetRootedTreesEquivRootedTrees s) = s :=
  (Equiv.ofBijective rootedTreeChildren rootedTreeChildren_bijective).apply_symm_apply s

/-- Attaching a new common root to a multiset of rooted trees is the inverse of deleting the
root of a rooted tree. -/
theorem msetRootedTreesEquivRootedTrees_def :
    msetRootedTreesEquivRootedTrees =
      (Equiv.ofBijective rootedTreeChildren rootedTreeChildren_bijective).symm := by
  rfl

private theorem ogf_rootedTrees_eq_X_mul (R : Type*) [Semiring R] :
    rootedTrees.ogf R = PowerSeries.X * rootedTrees.mset.ogf R := by
  have h := ogf_eq_X_pow_mul msetRootedTreesEquivRootedTrees 1 (fun s ↦ by
    have hs := size_rootedTreeChildren (msetRootedTreesEquivRootedTrees s)
    rw [rootedTreeChildren_msetRootedTreesEquivRootedTrees] at hs
    exact hs.symm) R
  simpa using h

/-- **Pólya's equation**: rooted trees have finite sizes, and over every commutative
`ℚ`-algebra `R`, their ordinary generating function satisfies
`T(x) = x exp (∑_{k ≥ 1} T(xᵏ)/k)`. -/
theorem ogf_rootedTrees (R : Type*) [CommRing R] [Algebra ℚ R] :
    rootedTrees.FiniteSizes ∧
      rootedTrees.ogf R = PowerSeries.X *
        (PowerSeries.exp R).subst (PowerSeries.polyaExponent (rootedTrees.ogf R)) := by
  refine ⟨finiteSizes_rootedTrees, ?_⟩
  exact (ogf_rootedTrees_eq_X_mul R).trans
    (congrArg (PowerSeries.X * ·)
      (ogf_mset R finiteSizes_rootedTrees count_rootedTrees_zero))

open scoped PowerSeries.WithPiTopology

/-- The product form of Pólya's equation over a commutative semiring `R` with any topology.
The factor indexed by `n` corresponds to subtrees of size `n + 1`, ranging over all positive
sizes. Multiplying the product by the new root gives the rooted-tree generating function. -/
theorem hasProd_ogf_rootedTrees (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    rootedTrees.ogf R = PowerSeries.X * rootedTrees.mset.ogf R ∧
      HasProd (fun n : ℕ => PowerSeries.mk fun m =>
        if (n + 1) ∣ m then ((rootedTrees.count (n + 1)).multichoose (m / (n + 1)) : R) else 0)
        (rootedTrees.mset.ogf R) :=
  ⟨ogf_rootedTrees_eq_X_mul R,
    (hasProd_ogf_mset R finiteSizes_rootedTrees count_rootedTrees_zero).2⟩

end TauCeti.CombinatorialClass
