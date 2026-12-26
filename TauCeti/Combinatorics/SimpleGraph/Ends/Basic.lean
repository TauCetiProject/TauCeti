/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
import Mathlib.Basic.Finite.Sum
import TauCeti.CategoryTheory.CofilteredSystem
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Counting the ends of a graph by infinite components

An end of a graph `G` chooses, compatibly, a component of the complement of every finite set of
vertices. The components it chooses are infinite. This file counts the ends by counting infinite
components: if every finite set of vertices leaves finitely many components, as in a connected
locally finite graph, then every infinite component carries an end, the number `n(K)` of infinite
components outside `K` is monotone in the finite set `K`, and the number of ends is the supremum of
the `n(K)`. It is enough to take the supremum over a family of finite sets that is cofinal, such as
the balls about a vertex.

Finiteness of the number of components is needed. A star with infinitely many leaves has no end, but
it is itself an infinite component, and removing its centre leaves only finite components.

Mathlib proves that a connected locally finite infinite graph has an end, for vertex types in
`Type`. The results here hold in every universe.

## Main definitions

* `SimpleGraph.infiniteComponentCompl G K`: the set of infinite components of `G` outside `K`.

## Main results

* `SimpleGraph.exists_end_apply_eq`: if every finite set of vertices leaves finitely many
  components, then every infinite component outside a finite set carries an end.
* `SimpleGraph.card_end_eq_iSup`: under the same assumption, the number of ends is the supremum of
  the numbers of infinite components outside finite sets.
* `SimpleGraph.card_end_eq_iSup_of_cofinal`, `SimpleGraph.card_end_eq_iSup_ball`: the supremum may
  be taken over a cofinal family of finite sets that leave finitely many components, and, in a
  connected locally finite graph, over the balls about a vertex.
* `SimpleGraph.card_end_eq_zero_iff`, `SimpleGraph.card_end_eq_one_iff`: if every finite set of
  vertices leaves finitely many components, then the graph has no end if and only if it is finite,
  and it has one end if and only if every finite set of vertices leaves exactly one infinite
  component.
* `SimpleGraph.existsUnique_end_forall_eventually_mem`: a ray defines an end.
* `SimpleGraph.exists_end_apply_eq_of_forall_infinite_neighborSet`: if every vertex has infinitely
  many neighbours, then every component outside a finite set carries an end.
* `SimpleGraph.Iso.card_end_eq`: isomorphic graphs have the same number of ends.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §9.1.
-/

public section

open CategoryTheory Filter Function Opposite Set

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Components outside a set of vertices -/

/-- A function lifted to the components outside `K` takes the value `f hv` at the component of the
vertex `v`. -/
@[simp]
theorem ComponentCompl.lift_mk {K : Set V} {β : Sort*} (f : ∀ ⦃v⦄ (_ : v ∉ K), β)
    (h : ∀ ⦃v w⦄ (hv : v ∉ K) (hw : w ∉ K), G.Adj v w → f hv = f hw) {v : V} (hv : v ∉ K) :
    ComponentCompl.lift f h (G.componentComplMk hv) = f hv :=
  rfl

/-- Two components outside `K` are equal if `p` lies eventually in both of them along a nontrivial
filter. -/
theorem ComponentCompl.eq_of_eventually_mem {α : Type*} {l : Filter α} [l.NeBot] {p : α → V}
    {K : Set V} {C D : G.ComponentCompl K} (hC : ∀ᶠ a in l, p a ∈ C) (hD : ∀ᶠ a in l, p a ∈ D) :
    C = D := by
  obtain ⟨a, haC, haD⟩ := (hC.and hD).exists
  exact ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.2 ⟨_, haC, haD⟩)

/-- A connected graph in which every vertex has finitely many neighbours has finitely many components
outside a finite set of vertices. This is Mathlib's `SimpleGraph.componentCompl_finite` for finite
sets instead of finsets. -/
theorem finite_componentCompl_of_finite (hG : G.Preconnected)
    (hfin : ∀ v, (G.neighborSet v).Finite) {K : Set V} (hK : K.Finite) :
    Finite (G.ComponentCompl K) := by
  have := Fact.mk hG
  let : G.LocallyFinite := fun v ↦ (hfin v).fintype
  rw [← hK.coe_toFinset]
  infer_instance

/-! ### Infinite components -/

/-- The set of infinite components of `G` outside the set `K` of vertices. -/
def infiniteComponentCompl (G : SimpleGraph V) (K : Set V) : Set (G.ComponentCompl K) :=
  {C | C.supp.Infinite}

@[simp]
theorem mem_infiniteComponentCompl_iff {K : Set V} {C : G.ComponentCompl K} :
    C ∈ G.infiniteComponentCompl K ↔ C.supp.Infinite :=
  Iff.rfl

/-- If `K ⊆ L`, the component outside `K` that contains an infinite component outside `L` is
infinite. -/
theorem mapsTo_hom_infiniteComponentCompl {K L : Set V} (h : K ⊆ L) :
    MapsTo (ComponentCompl.hom h) (G.infiniteComponentCompl L) (G.infiniteComponentCompl K) :=
  fun C hC ↦ C.hom_infinite h hC

/-- If finitely many components remain outside a finite set `L`, then finitely many components
remain outside every subset `K` of `L`: each of them contains a component outside `L` or a vertex
of `L`. -/
theorem finite_componentCompl_of_subset {K L : Set V} (h : K ⊆ L) (hL : L.Finite)
    [Finite (G.ComponentCompl L)] : Finite (G.ComponentCompl K) := by
  have := hL.to_subtype
  refine Finite.of_surjective
    (Sum.elim (ComponentCompl.hom h) fun v : {v : L // (v : V) ∉ K} ↦ G.componentComplMk v.property)
    (ComponentCompl.ind fun v hv ↦ ?_)
  by_cases hvL : v ∈ L
  · exact ⟨.inr ⟨⟨v, hvL⟩, hv⟩, rfl⟩
  · exact ⟨.inl (G.componentComplMk hvL), ComponentCompl.hom_mk hvL h⟩

/-! ### Ends and the components they choose -/

/-- The component that an end chooses outside `K` contains the one that it chooses outside a larger
set `L`. -/
theorem hom_end_apply (e : G.end) {K L : Finset V} (h : K ⊆ L) :
    ComponentCompl.hom (Finset.coe_subset.2 h) (e.val (op L)) = e.val (op K) :=
  e.property (opHomOfLE h)

/-- The components chosen by an end are infinite. This is Mathlib's
`SimpleGraph.end_componentCompl_infinite` for vertex types in any universe. -/
theorem end_apply_mem_infiniteComponentCompl (e : G.end) (K : Finset V) :
    e.val (op K) ∈ G.infiniteComponentCompl K :=
  (ComponentCompl.infinite_iff_in_all_ranges _).2 fun L h ↦ ⟨e.val (op L), hom_end_apply e h⟩

/-- Finitely many different ends choose different components outside a large enough finite set. -/
theorem exists_finset_injective_end_apply {ι : Type*} [Finite ι] {e : ι → G.end}
    (he : Injective e) : ∃ K : Finset V, Injective fun i ↦ (e i).val (op K) := by
  obtain ⟨K, hK⟩ := G.componentComplFunctor.eventually_injective_eval_section_of_injective he
  exact ⟨K.unop, hK K (𝟙 K)⟩

/-- The number of ends is at most the supremum of the numbers of infinite components outside finite
sets. No finiteness assumption is needed for this inequality. -/
theorem card_end_le_iSup (G : SimpleGraph V) :
    ENat.card G.end ≤ ⨆ K : Finset V, (G.infiniteComponentCompl K).encard := by
  refine ENat.forall_natCast_le_iff_le.1 fun m hm ↦ ?_
  rw [← Set.encard_univ, Set.le_encard_iff_exists_fin_injective] at hm
  obtain ⟨e, -, he⟩ := hm
  obtain ⟨K, hK⟩ := exists_finset_injective_end_apply he
  exact le_iSup_of_le K ((Set.le_encard_iff_exists_fin_injective _ m).2
    ⟨_, fun i ↦ end_apply_mem_infiniteComponentCompl (e i) K, hK⟩)

/-- If every infinite component outside a finite set `K` is chosen by some end, then their number is
at most the number of ends. -/
theorem encard_infiniteComponentCompl_le_card_end {K : Finset V}
    (h : ∀ C ∈ G.infiniteComponentCompl K, ∃ e : G.end, e.val (op K) = C) :
    (G.infiniteComponentCompl K).encard ≤ ENat.card G.end := by
  choose e he using fun C : G.infiniteComponentCompl K ↦ h C C.property
  exact ENat.card_le_card_of_injective (f := e) fun C D h ↦ Subtype.ext <|
    (he C).symm.trans <| (congrArg (fun e : G.end ↦ e.val (op K)) h).trans (he D)

section Finite

variable [∀ K : Finset V, Finite (G.ComponentCompl K)]

/-- **Every infinite component carries an end.** If every finite set of vertices leaves finitely
many components, then every infinite component outside a finite set is chosen by some end. -/
theorem exists_end_apply_eq {K : Finset V} {C : G.ComponentCompl K}
    (hC : C ∈ G.infiniteComponentCompl K) : ∃ e : G.end, e.val (op K) = C := by
  have (L : (Finset V)ᵒᵖ) : Finite (G.componentComplFunctor.obj L) :=
    inferInstanceAs (Finite (G.ComponentCompl L.unop))
  -- The infinite components are the eventual ranges of the inverse system of all components.
  have h := (G.infinite_iff_in_eventualRange (K := op K) C).1 hC
  rwa [Functor.eventualRange_eq_range_eval_section] at h

/-- If `K ⊆ L` are finite sets of vertices, every infinite component outside `K` contains an
infinite component outside `L`. -/
theorem surjOn_hom_infiniteComponentCompl {K L : Finset V} (h : K ⊆ L) :
    SurjOn (ComponentCompl.hom (Finset.coe_subset.2 h)) (G.infiniteComponentCompl L)
      (G.infiniteComponentCompl K) := fun C hC ↦ by
  obtain ⟨e, rfl⟩ := exists_end_apply_eq hC
  exact ⟨_, end_apply_mem_infiniteComponentCompl e L, hom_end_apply e h⟩

variable (G) in
/-- The number of infinite components outside a finite set `K` is monotone in `K`. -/
theorem monotone_encard_infiniteComponentCompl :
    Monotone fun K : Finset V ↦ (G.infiniteComponentCompl K).encard := fun _ _ h ↦
  (Set.encard_le_encard (surjOn_hom_infiniteComponentCompl h)).trans (Set.encard_image_le _ _)

variable (G) in
/-- **Counting ends by components.** If every finite set of vertices leaves finitely many
components, for instance in a connected locally finite graph, then the number of ends is the
supremum, over all finite sets `K`, of the number of infinite components outside `K`. -/
theorem card_end_eq_iSup :
    ENat.card G.end = ⨆ K : Finset V, (G.infiniteComponentCompl K).encard :=
  (card_end_le_iSup G).antisymm (iSup_le fun _ ↦
    encard_infiniteComponentCompl_le_card_end fun _ ↦ exists_end_apply_eq)

end Finite

/-- **Counting ends along a cofinal family.** Let `F i` be finite sets of vertices such that every
finite set is contained in some `F i`. If each `F i` leaves finitely many components, then the
number of ends is the supremum of the numbers of infinite components outside the `F i`. -/
theorem card_end_eq_iSup_of_cofinal {ι : Type*} {F : ι → Set V} (hfin : ∀ i, (F i).Finite)
    (hF : ∀ K : Finset V, ∃ i, ↑K ⊆ F i) [∀ i, Finite (G.ComponentCompl (F i))] :
    ENat.card G.end = ⨆ i, (G.infiniteComponentCompl (F i)).encard := by
  have (K : Finset V) : Finite (G.ComponentCompl K) := by
    obtain ⟨i, hi⟩ := hF K
    exact finite_componentCompl_of_subset hi (hfin i)
  lift F to ι → Finset V using hfin
  rw [card_end_eq_iSup]
  refine le_antisymm (iSup_le fun K ↦ ?_)
    (iSup_le fun i ↦ le_iSup (fun K : Finset V ↦ (G.infiniteComponentCompl K).encard) (F i))
  obtain ⟨i, hi⟩ := hF K
  exact le_iSup_of_le i (monotone_encard_infiniteComponentCompl G (Finset.coe_subset.1 hi))

/-- **Counting ends by balls.** In a connected locally finite graph, the number of ends is the
supremum over `n` of the number of infinite components outside the ball of radius `n` about any
vertex `v`. -/
theorem card_end_eq_iSup_ball [G.LocallyFinite] (hG : G.Preconnected) (v : V) :
    ENat.card G.end = ⨆ n : ℕ, (G.infiniteComponentCompl (G.ball v n)).encard := by
  have hfin (n : ℕ) : (G.ball v n).Finite := finite_ball (fun _ ↦ Set.toFinite _) v n
  have (n : ℕ) : Finite (G.ComponentCompl (G.ball v n)) :=
    finite_componentCompl_of_finite hG (fun _ ↦ Set.toFinite _) (hfin n)
  refine card_end_eq_iSup_of_cofinal hfin fun K ↦ ⟨K.sup (G.dist · v) + 1, fun w hw ↦ ?_⟩
  rw [mem_ball, ← (hG w v).coe_dist_eq_edist, Nat.cast_lt]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := (G.dist · v)) hw)

/-! ### No ends and one end -/

/-- In an infinite graph, if a finite set of vertices leaves finitely many components, then one of
them is infinite. -/
theorem nonempty_infiniteComponentCompl [Infinite V] {K : Set V} (hK : K.Finite)
    [Finite (G.ComponentCompl K)] : (G.infiniteComponentCompl K).Nonempty := by
  by_contra! h
  have hfin (C : G.ComponentCompl K) : C.supp.Finite :=
    Set.not_infinite.1 fun hC ↦ h.subset (mem_infiniteComponentCompl_iff.2 hC)
  refine hK.infinite_compl ((Set.finite_iUnion hfin).subset fun v hv ↦ ?_)
  exact Set.mem_iUnion.2 ⟨_, G.componentComplMk_mem hv⟩

/-- A graph on a finite vertex set has no end. This is a Mathlib instance for vertex types in
`Type`, here in any universe. -/
theorem card_end_eq_zero_of_finite [Finite V] (G : SimpleGraph V) : ENat.card G.end = 0 := by
  rw [ENat.card_eq_zero_iff_empty]
  exact ⟨fun e ↦ end_apply_mem_infiniteComponentCompl e ∅ (Set.toFinite _)⟩

section Finite

variable [∀ K : Finset V, Finite (G.ComponentCompl K)]

variable (G) in
/-- If every finite set of vertices leaves finitely many components, then the graph has no end if
and only if it is finite. -/
theorem card_end_eq_zero_iff : ENat.card G.end = 0 ↔ Finite V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ card_end_eq_zero_of_finite G⟩
  by_contra hV
  have := not_finite_iff_infinite.1 hV
  obtain ⟨C, hC⟩ := nonempty_infiniteComponentCompl (G := G) (∅ : Finset V).finite_toSet
  exact (ENat.card_eq_zero_iff_empty _).1 h |>.false (exists_end_apply_eq hC).choose

variable (G) in
/-- If every finite set of vertices leaves finitely many components, then the graph has exactly one
end if and only if every finite set of vertices leaves exactly one infinite component. -/
theorem card_end_eq_one_iff :
    ENat.card G.end = 1 ↔ ∀ K : Finset V, ∃! C : G.ComponentCompl K, C.supp.Infinite := by
  constructor
  · intro h K
    have := (ENat.card_le_one_iff_subsingleton _).1 h.le
    obtain ⟨e⟩ := (ENat.one_le_card_iff_nonempty _).1 h.ge
    refine ⟨_, end_apply_mem_infiniteComponentCompl e K, fun C hC ↦ ?_⟩
    obtain ⟨e', rfl⟩ := exists_end_apply_eq hC
    rw [Subsingleton.elim e' e]
  · intro h
    rw [card_end_eq_iSup]
    refine (iSup_congr fun K ↦ Set.encard_eq_one.2 ?_).trans iSup_const
    obtain ⟨C, hC, hu⟩ := h K
    exact ⟨C, Set.eq_singleton_iff_unique_mem.2 ⟨hC, hu⟩⟩

end Finite

/-- An infinite graph has exactly one end if every finite set of vertices is contained in a finite
set `F i` whose complement is connected. -/
theorem card_end_eq_one_of_preconnected_induce_compl [Infinite V] {ι : Type*} {F : ι → Set V}
    (hfin : ∀ i, (F i).Finite) (hF : ∀ K : Finset V, ∃ i, ↑K ⊆ F i)
    (h : ∀ i, (G.induce (F i)ᶜ).Preconnected) : ENat.card G.end = 1 := by
  have (i : ι) : Subsingleton (G.ComponentCompl (F i)) := (h i).subsingleton_connectedComponent
  have : Nonempty ι := ⟨(hF ∅).choose⟩
  rw [card_end_eq_iSup_of_cofinal hfin hF]
  refine (iSup_congr fun i ↦ ?_).trans iSup_const
  exact (Set.encard_le_one_iff_subsingleton.2 Set.subsingleton_of_subsingleton).antisymm
    (Set.one_le_encard_iff_nonempty.2 (nonempty_infiniteComponentCompl (hfin i)))

/-! ### Ends defined by rays -/

/-- **A ray defines an end.** If consecutive vertices of the sequence `p` are adjacent and `p`
leaves every finite set, for instance if `p` is injective, then there is exactly one end whose
chosen components all contain `p n` for large `n`. No finiteness assumption on the graph is
needed. -/
theorem existsUnique_end_forall_eventually_mem {p : ℕ → V} (hp : Tendsto p atTop cofinite)
    (hadj : ∀ n, G.Adj (p n) (p (n + 1))) :
    ∃! e : G.end, ∀ K : Finset V, ∀ᶠ n in atTop, p n ∈ ComponentCompl.supp (e.val (op K)) := by
  have hex (K : (Finset V)ᵒᵖ) : ∃ C : G.ComponentCompl K.unop, ∀ᶠ n in atTop, p n ∈ C := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hp K.unop.finite_toSet.compl_mem_cofinite)
    refine ⟨G.componentComplMk (hN N le_rfl), eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩⟩
    induction n, hn using Nat.le_induction with
    | base => exact G.componentComplMk_mem _
    | succ n hn ih => exact ComponentCompl.mem_of_adj _ _ ih (hN _ (hn.trans n.le_succ)) (hadj n)
  choose e he using hex
  refine ⟨⟨e, fun {K L} f ↦
    ComponentCompl.eq_of_eventually_mem ((he K).mono fun n hn ↦ ?_) (he L)⟩, fun K ↦ he (op K), ?_⟩
  · exact ComponentCompl.subset_hom _ (leOfHom f.unop) hn
  · exact fun e' he' ↦ Subtype.ext <| funext fun K ↦
      ComponentCompl.eq_of_eventually_mem (he' K.unop) (he K)

/-- If every vertex has infinitely many neighbours, then every component outside a finite set is
chosen by some end. -/
theorem exists_end_apply_eq_of_forall_infinite_neighborSet (h : ∀ v, (G.neighborSet v).Infinite)
    {K : Finset V} (C : G.ComponentCompl K) : ∃ e : G.end, e.val (op K) = C := by
  classical
  obtain ⟨v, hv, rfl⟩ := C.exists_eq_mk
  -- Choose greedily a neighbour of the last vertex that is not in `K` and has not been visited yet.
  choose next hadj hnew using fun (s : Finset V) (v : V) ↦ (h v).exists_notMem_finset s
  let q : ℕ → Finset V × V := Nat.rec (K, v) fun _ x ↦ (insert x.2 x.1, next (insert x.2 x.1) x.2)
  have hmono : Monotone fun n ↦ (q n).1 := monotone_nat_of_le_succ fun n ↦ Finset.subset_insert _ _
  have hsub (n : ℕ) : K ⊆ (q n).1 := hmono (Nat.zero_le n)
  have hnot (n : ℕ) : (q n).2 ∉ (q n).1 := by
    cases n with
    | zero => exact hv
    | succ n => exact hnew _ _
  have hinj : Injective fun n ↦ (q n).2 := .of_lt_imp_ne fun m n hmn heq ↦
    hnot n (heq ▸ hmono (Nat.succ_le_of_lt hmn) (Finset.mem_insert_self _ _))
  have hmem (n : ℕ) : (q n).2 ∈ G.componentComplMk hv := by
    induction n with
    | zero => exact G.componentComplMk_mem hv
    | succ n ih =>
      exact ComponentCompl.mem_of_adj _ _ ih
        (fun hK ↦ hnot (n + 1) (hsub (n + 1) (Finset.mem_coe.1 hK))) (hadj _ _)
  obtain ⟨e, he, -⟩ := existsUnique_end_forall_eventually_mem (p := fun n ↦ (q n).2)
    (Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite) fun n ↦ hadj _ _
  exact ⟨e, ComponentCompl.eq_of_eventually_mem (he K) (.of_forall hmem)⟩

/-! ### Isomorphic graphs -/

private theorem card_end_le_of_iso (e : G ≃g H) : ENat.card G.end ≤ ENat.card H.end := by
  let K (L : Finset W) : Finset V := L.map e.symm.toEquiv.toEmbedding
  have hK (L : Finset W) : BijOn e (↑(K L))ᶜ (↑L)ᶜ := by
    convert e.bijective.bijOn_preimage (t := (↑L : Set W)ᶜ) using 1
    ext v
    simp [K, RelIso.symm_apply_eq]
  -- The image of an end chooses, outside `L`, the image of the component outside `e⁻¹(L)`.
  let f (L : Finset W) : G.ComponentCompl (K L) ≃ H.ComponentCompl L :=
    (e.induce (hK L)).connectedComponentEquiv
  have hf (L : Finset W) {v : V} (hv : v ∉ (K L : Set V)) :
      f L (G.componentComplMk hv) = H.componentComplMk ((hK L).mapsTo hv) := by
    simp only [f, Iso.connectedComponentEquiv_apply, ConnectedComponent.map_mk,
      RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding, Iso.coe_induce]
    exact congrArg _ (Subtype.ext (MapsTo.val_restrict_apply (hK L).mapsTo _))
  have hcompat (s : G.end) {L L' : Finset W} (h : L ⊆ L') :
      ComponentCompl.hom (Finset.coe_subset.2 h) (f L' (s.val (op (K L')))) =
        f L (s.val (op (K L))) := by
    rw [← hom_end_apply s (Finset.map_subset_map.2 h)]
    refine ComponentCompl.ind (fun v hv ↦ ?_) (s.val (op (K L')))
    rw [hf, ComponentCompl.hom_mk, ComponentCompl.hom_mk, hf]
  refine ENat.card_le_card_of_injective
    (f := fun s : G.end ↦ (⟨fun L ↦ f L.unop (s.val (op (K L.unop))),
      fun a ↦ hcompat s (leOfHom a.unop)⟩ : H.end)) fun s t hst ↦ Subtype.ext <| funext fun M ↦ ?_
  have hM : M.unop ⊆ K (M.unop.map e.toEquiv.toEmbedding) := fun v hv ↦
    Finset.mem_map.2 ⟨e v, Finset.mem_map_of_mem _ hv, e.symm_apply_apply v⟩
  refine (hom_end_apply s hM).symm.trans (.trans (congrArg _ ?_) (hom_end_apply t hM))
  exact (f _).injective (congrFun (congrArg Subtype.val hst) (op _))

/-- Isomorphic graphs have the same number of ends. -/
theorem Iso.card_end_eq (e : G ≃g H) : ENat.card G.end = ENat.card H.end :=
  (card_end_le_of_iso e).antisymm (card_end_le_of_iso e.symm)

end SimpleGraph
