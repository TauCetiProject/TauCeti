/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Saturation.Basic
public import Mathlib.ModelTheory.ElementaryMaps
import TauCeti.ModelTheory.Saturation.FiniteTypes
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Zorn

/-!
# Universality and uniqueness of saturated structures

A `κ`-saturated structure contains an elementary copy of every elementarily equivalent structure
of cardinality at most `κ` (`FirstOrder.Language.IsSaturated.nonempty_elementaryEmbedding`; Marker,
*Model Theory: An Introduction*, Lemma 4.3.17). Two elementarily equivalent `κ`-saturated
structures of cardinality at most `κ` are isomorphic
(`FirstOrder.Language.IsSaturated.nonempty_equiv`; Marker, Theorem 4.3.20; Tent–Ziegler, *A Course
in Model Theory*, Lemma 5.2.8). In particular, elementarily equivalent countable `ℵ₀`-saturated
structures are isomorphic (`FirstOrder.Language.IsSaturated.nonempty_equiv_of_countable`).

## Implementation notes

Both results build a map out of pairs `(x, y)` that satisfy the same formulas: a set `G` of pairs
is *partial elementary* when the first coordinates of finitely many pairs of `G` satisfy a formula
exactly when their second coordinates do. Such a set is the graph of an injective partial map.
When `G` has fewer than `κ` elements, saturation of `N` lets `G` absorb a pair with any prescribed
first coordinate (`FirstOrder.Language.IsSaturated.exists_realize_formula_iff_sum_unit`), and
saturation of `M` a pair with any prescribed second coordinate. Partial elementary sets are closed
under unions of chains, since a formula mentions only finitely many pairs.

Instead of a transfinite recursion, the elements to be absorbed are enumerated along the initial
ordinal of `κ`, so that each of them is preceded by fewer than `κ` others, and Zorn's lemma is
applied to the partial elementary sets in which every pair has a coordinate all of whose
predecessors are already absorbed. In a maximal such set every pair is indexed by a predecessor of
the first element not absorbed, so there are fewer than `κ` pairs and that element could still be
absorbed. For universality the elements of the small structure are absorbed, for uniqueness those
of both structures; two finite structures that embed elementarily into each other are isomorphic.
-/

public section

open scoped Cardinal

namespace FirstOrder.Language

universe u w

section PartialElementary

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]

variable (L) in
/-- A set `G` of pairs is partial elementary when the first coordinates of the pairs satisfy a
formula with variables in `G` exactly when the second coordinates do. -/
private def PartialElementary (G : Set (M × N)) : Prop :=
  ∀ φ : L.Formula G, φ.Realize (fun p => p.val.1) ↔ φ.Realize (fun p => p.val.2)

/-- The empty set of pairs is partial elementary between elementarily equivalent structures. -/
private theorem partialElementary_empty (h : M ≅[L] N) :
    PartialElementary L (∅ : Set (M × N)) := fun φ => by
  have hφ := h.realize_sentence (φ.relabel fun p => p.property.elim)
  simp only [Sentence.Realize, Formula.realize_relabel] at hφ
  convert hφ using 2 <;> exact funext fun p => p.property.elim

/-- Two pairs of a partial elementary set have the same first coordinate exactly when they have
the same second coordinate. -/
private theorem PartialElementary.fst_eq_iff {G : Set (M × N)} (hG : PartialElementary L G)
    {p q : M × N} (hp : p ∈ G) (hq : q ∈ G) : p.1 = q.1 ↔ p.2 = q.2 := by
  simpa using hG ((Term.var ⟨p, hp⟩).equal (Term.var ⟨q, hq⟩))

/-- Swapping the coordinates of a partial elementary set gives a partial elementary set. -/
private theorem PartialElementary.swap {G : Set (M × N)} (hG : PartialElementary L G) :
    PartialElementary L (Prod.swap ⁻¹' G) := fun φ => by
  have hφ := hG (φ.relabel fun p => ⟨p.val.swap, p.property⟩)
  rw [Formula.realize_relabel, Formula.realize_relabel] at hφ
  exact hφ.symm

/-- The union of a nonempty chain of partial elementary sets is partial elementary: a formula
has finitely many free variables, which lie in one member of the chain. -/
private theorem partialElementary_sUnion {C : Set (Set (M × N))} (hC : IsChain (· ⊆ ·) C)
    (hne : C.Nonempty) (h : ∀ G ∈ C, PartialElementary L G) :
    PartialElementary L (⋃₀ C) := by
  classical
  intro φ
  obtain ⟨G, hGC, hsG⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
    hC.directedOn ((φ.freeVarFinset.finite_toSet).image Subtype.val)
    (by rintro _ ⟨x, -, rfl⟩; exact x.property)
  let f : φ.freeVarFinset → G := fun x => ⟨x.val.val, hsG ⟨x.val, x.property, rfl⟩⟩
  have hφ := h G hGC (φ.restrictFreeVar f)
  exact (BoundedFormula.realize_restrictFreeVar (f := f) _ fun _ => rfl).symm.trans
    (hφ.trans (BoundedFormula.realize_restrictFreeVar (f := f) _ fun _ => rfl))

/-- A partial elementary set of pairs defined at every point of `M` contains the graph of an
elementary embedding. -/
private theorem PartialElementary.exists_elementaryEmbedding {G : Set (M × N)}
    (hG : PartialElementary L G) (hdom : ∀ x, ∃ y, (x, y) ∈ G) :
    ∃ f : M ↪ₑ[L] N, ∀ x, (x, f x) ∈ G := by
  choose f hf using hdom
  refine ⟨⟨f, fun n φ v => ?_⟩, hf⟩
  have hφ := hG (φ.relabel fun i => ⟨(v i, f (v i)), hf (v i)⟩)
  rw [Formula.realize_relabel, Formula.realize_relabel] at hφ
  exact hφ.symm

/-- `IsCoord p z` says that `z`, an element of `M` or of `N`, is the corresponding coordinate of
the pair `p`. -/
private def IsCoord (p : M × N) : M ⊕ N → Prop :=
  Sum.elim (fun x => p.1 = x) (fun y => p.2 = y)

private theorem isCoord_inl {p : M × N} {x : M} : IsCoord p (.inl x) ↔ p.1 = x := Iff.rfl

private theorem isCoord_inr {p : M × N} {y : N} : IsCoord p (.inr y) ↔ p.2 = y := Iff.rfl

/-- Two pairs of a partial elementary set sharing a coordinate are equal. -/
private theorem PartialElementary.eq_of_isCoord {G : Set (M × N)} (hG : PartialElementary L G)
    {p q : M × N} (hp : p ∈ G) (hq : q ∈ G) {z : M ⊕ N} (hpz : IsCoord p z) (hqz : IsCoord q z) :
    p = q := by
  rcases z with x | y
  · have h₁ : p.1 = q.1 := (isCoord_inl.1 hpz).trans (isCoord_inl.1 hqz).symm
    exact Prod.ext h₁ ((hG.fst_eq_iff hp hq).1 h₁)
  · have h₂ : p.2 = q.2 := (isCoord_inr.1 hpz).trans (isCoord_inr.1 hqz).symm
    exact Prod.ext ((hG.fst_eq_iff hp hq).2 h₂) h₂

end PartialElementary

section Extend

variable {L : Language} {κ : Cardinal.{w}} {M N : Type w} [L.Structure M] [L.Structure N]

/-- Forth: a partial elementary set of fewer than `κ` pairs into a `κ`-saturated structure
absorbs a pair with any prescribed first coordinate. -/
private theorem PartialElementary.exists_insert {G : Set (M × N)} (hG : PartialElementary L G)
    (hN : L.IsSaturated κ N) (hGκ : #G < κ) (x : M) :
    ∃ y, PartialElementary L (insert (x, y) G) := by
  classical
  obtain ⟨y, hy⟩ := hN.exists_realize_formula_iff_sum_unit hGκ hG x
  refine ⟨y, fun φ => ?_⟩
  -- A pair of `insert (x, y) G` is either a pair of `G` or the new pair.
  let g : ↥(insert (x, y) G) → G ⊕ Unit := fun p =>
    if hp : p.val ∈ G then Sum.inl ⟨p.val, hp⟩ else Sum.inr ()
  have hg : ∀ p : ↥(insert (x, y) G),
      Sum.elim (fun q : G => q.val) (fun _ => (x, y)) (g p) = p.val := fun ⟨p, hp⟩ => by
    simp only [g]
    split_ifs with h
    · rfl
    · exact ((Set.mem_insert_iff.1 hp).resolve_right h).symm
  have h₁ : (fun p : ↥(insert (x, y) G) => p.val.1) =
      Sum.elim (fun p : G => p.val.1) (fun _ => x) ∘ g := by
    funext p
    rw [Function.comp_apply, ← hg p]
    generalize g p = q
    cases q <;> rfl
  have h₂ : (fun p : ↥(insert (x, y) G) => p.val.2) =
      Sum.elim (fun p : G => p.val.2) (fun _ => y) ∘ g := by
    funext p
    rw [Function.comp_apply, ← hg p]
    generalize g p = q
    cases q <;> rfl
  rw [h₁, h₂, ← Formula.realize_relabel, ← Formula.realize_relabel]
  exact hy _

/-- Back: a partial elementary set of fewer than `κ` pairs out of a `κ`-saturated structure
absorbs a pair with any prescribed second coordinate. -/
private theorem PartialElementary.exists_insert_swap {G : Set (M × N)}
    (hG : PartialElementary L G) (hM : L.IsSaturated κ M) (hGκ : #G < κ) (y : N) :
    ∃ x, PartialElementary L (insert (x, y) G) := by
  have hGκ' : #(Prod.swap ⁻¹' G) < κ := by
    rwa [← Set.image_swap_eq_preimage_swap, Cardinal.mk_image_eq Prod.swap_injective]
  obtain ⟨x, hx⟩ := hG.swap.exists_insert hM hGκ' y
  refine ⟨x, ?_⟩
  convert hx.swap using 1
  ext ⟨a, b⟩
  simp [Prod.swap, and_comm]

/-- **Zorn's lemma for partial elementary sets.** Let `σ i`, for `i` in a set enumerated in order
type at most `κ.ord`, be elements of `M` or `N` to be absorbed. If every partial elementary set of
fewer than `κ` pairs absorbs a pair with any prescribed coordinate `σ i`, then some partial
elementary set has every `σ i` as a coordinate. -/
private theorem exists_partialElementary_forall_isCoord {I : Type*} (σ : I → M ⊕ N)
    (g : I ↪ κ.ord.ToType) (h₀ : PartialElementary L (∅ : Set (M × N)))
    (hext : ∀ G : Set (M × N), PartialElementary L G → #G < κ →
      ∀ i, ∃ p, IsCoord p (σ i) ∧ PartialElementary L (insert p G)) :
    ∃ G : Set (M × N), PartialElementary L G ∧ ∀ i, ∃ p ∈ G, IsCoord p (σ i) := by
  classical
  -- Each pair has a coordinate `σ i` such that every `σ j` enumerated before it is absorbed.
  let S : Set (Set (M × N)) := {G | PartialElementary L G ∧
    ∀ p ∈ G, ∃ i, IsCoord p (σ i) ∧ ∀ j, g j < g i → ∃ q ∈ G, IsCoord q (σ j)}
  have hS₀ : ∅ ∈ S := ⟨h₀, by simp⟩
  obtain ⟨G, -, hG⟩ := zorn_subset_nonempty S (fun C hCS hC hne => ⟨⋃₀ C,
    ⟨partialElementary_sUnion hC hne fun G hG => (hCS hG).1, fun p ⟨G', hG'C, hp⟩ =>
      ((hCS hG'C).2 p hp).imp fun _ ⟨hi, hlt⟩ => ⟨hi, fun j hj =>
        (hlt j hj).imp fun _ ⟨hq, hqj⟩ => ⟨⟨G', hG'C, hq⟩, hqj⟩⟩⟩,
    fun _ => Set.subset_sUnion_of_mem⟩) ∅ hS₀
  obtain ⟨hGe, hGlow⟩ := hG.prop
  refine ⟨G, hGe, ?_⟩
  by_contra! hU
  -- The first `σ i` that is not absorbed.
  obtain ⟨i, hiU, himin⟩ := (InvImage.wf g wellFounded_lt).has_min
    {i | ∀ p ∈ G, ¬IsCoord p (σ i)} hU
  choose w hw hwlow using hGlow
  have hbelow : ∀ p (hp : p ∈ G), g (w p hp) < g i := fun p hp => by
    rcases lt_trichotomy (g (w p hp)) (g i) with hlt | heq | hgt
    · exact hlt
    · exact absurd (g.injective heq ▸ hw p hp) (hiU p hp)
    · obtain ⟨q, hq, hqi⟩ := hwlow p hp i hgt
      exact absurd hqi (hiU q hq)
  -- The pairs of `G` are indexed by the earlier enumerated elements, so there are fewer than `κ`.
  have hGκ : #G < κ := by
    refine lt_of_le_of_lt (Cardinal.mk_le_of_injective (f := fun p : G =>
      (⟨g (w _ p.property), hbelow _ p.property⟩ : Set.Iio (g i)))
      fun ⟨p, hp⟩ ⟨q, hq⟩ hpq => ?_) ?_
    · have hpq' : w p hp = w q hq := g.injective (congrArg Subtype.val hpq)
      exact Subtype.ext (hGe.eq_of_isCoord hp hq (hw p hp) (hpq' ▸ hw q hq))
    · exact (Cardinal.mk_Iio_lt (g i) (by simp)).trans_eq (Cardinal.mk_ord_toType κ)
  obtain ⟨p, hpi, hpe⟩ := hext G hGe hGκ i
  have hmem : insert p G ∈ S := by
    refine ⟨hpe, fun q hq => ?_⟩
    rcases Set.mem_insert_iff.1 hq with rfl | hq
    · refine ⟨i, hpi, fun j hj => ?_⟩
      by_contra! hjU
      exact himin j (fun r hr => hjU r (Set.mem_insert_of_mem _ hr)) hj
    · exact ⟨w q hq, hw q hq, fun j hj =>
        (hwlow q hq j hj).imp fun _ ⟨hr, hrj⟩ => ⟨Set.mem_insert_of_mem _ hr, hrj⟩⟩
  exact hiU p (hG.mem_of_prop_insert hmem) hpi

end Extend

namespace IsSaturated

variable {L : Language} {κ : Cardinal.{w}}

/-- **Universality of saturated structures.** A `κ`-saturated structure contains an elementary
copy of every elementarily equivalent structure of cardinality at most `κ`. -/
theorem nonempty_elementaryEmbedding {M : Type w} [L.Structure M] (h : L.IsSaturated κ M)
    {N : Type u} [L.Structure N] (hNM : N ≅[L] M)
    (hN : Cardinal.lift.{w} #N ≤ Cardinal.lift.{u} κ) :
    Nonempty (N ↪ₑ[L] M) := by
  rw [← Cardinal.mk_ord_toType κ, Cardinal.lift_mk_le'] at hN
  obtain ⟨g⟩ := hN
  -- Transport `N` to the range of `g`, which lives in the universe of `κ`.
  let e : N ≃ Set.range g := _root_.Equiv.ofInjective g g.injective
  let : L.Structure (Set.range g) := e.inducedStructure
  let E : N ≃[L] Set.range g := e.inducedStructureEquiv
  -- Absorb every element of the range of `g`, in the order of `κ.ord`.
  obtain ⟨G, hG, hdom⟩ := exists_partialElementary_forall_isCoord (M := Set.range g) (N := M)
    Sum.inl ⟨Subtype.val, Subtype.val_injective⟩
    (partialElementary_empty ((StrongHomClass.elementarilyEquivalent E).symm.trans hNM))
    fun G hG hGκ x => (hG.exists_insert h hGκ x).elim fun y hy => ⟨(x, y), isCoord_inl.2 rfl, hy⟩
  obtain ⟨f, -⟩ := hG.exists_elementaryEmbedding fun x =>
    (hdom x).elim fun p ⟨hp, hpx⟩ => ⟨p.2, isCoord_inl.1 hpx ▸ hp⟩
  exact ⟨f.comp E.toElementaryEmbedding⟩

/-- **Uniqueness of saturated structures.** Elementarily equivalent `κ`-saturated structures of
cardinality at most `κ` are isomorphic. -/
theorem nonempty_equiv {M N : Type w} [L.Structure M] [L.Structure N] (hM : L.IsSaturated κ M)
    (hN : L.IsSaturated κ N) (hMN : M ≅[L] N) (hMκ : #M ≤ κ) (hNκ : #N ≤ κ) :
    Nonempty (M ≃[L] N) := by
  classical
  obtain hκ | hκ := le_or_gt ℵ₀ κ
  · -- Absorb every element of `M` and of `N`, in the order of `κ.ord`.
    have hsum : #(M ⊕ N) ≤ #κ.ord.ToType := by
      simpa using Cardinal.add_le_of_le hκ hMκ hNκ
    obtain ⟨g⟩ := (Cardinal.le_def _ _).1 hsum
    obtain ⟨G, hG, hcov⟩ := exists_partialElementary_forall_isCoord id g
      (partialElementary_empty hMN) fun G hG hGκ z => match z with
        | .inl x => (hG.exists_insert hN hGκ x).elim fun y hy =>
            ⟨(x, y), isCoord_inl.2 rfl, hy⟩
        | .inr y => (hG.exists_insert_swap hM hGκ y).elim fun x hx =>
            ⟨(x, y), isCoord_inr.2 rfl, hx⟩
    obtain ⟨f, hf⟩ := hG.exists_elementaryEmbedding fun x =>
      (hcov (.inl x)).elim fun p ⟨hp, hpx⟩ => ⟨p.2, isCoord_inl.1 hpx ▸ hp⟩
    have hsurj : Function.Surjective f := fun y => by
      obtain ⟨p, hp, hpy⟩ := hcov (.inr y)
      exact ⟨p.1, isCoord_inr.1 hpy ▸ (hG.fst_eq_iff (hf p.1) hp).1 rfl⟩
    exact ⟨⟨_root_.Equiv.ofBijective f ⟨f.injective, hsurj⟩, f.toEmbedding.map_fun',
      f.toEmbedding.map_rel'⟩⟩
  · -- Finite structures embedding elementarily into each other are isomorphic.
    have : Finite M := Cardinal.mk_lt_aleph0_iff.1 (hMκ.trans_lt hκ)
    have : Finite N := Cardinal.mk_lt_aleph0_iff.1 (hNκ.trans_lt hκ)
    obtain ⟨f⟩ := hN.nonempty_elementaryEmbedding hMN (by simpa using hMκ)
    obtain ⟨f'⟩ := hM.nonempty_elementaryEmbedding hMN.symm (by simpa using hNκ)
    have hbij : Function.Bijective f :=
      Function.Injective.bijective_of_nat_card_le f.injective
        (Nat.card_le_card_of_injective f' f'.injective)
    exact ⟨⟨_root_.Equiv.ofBijective f hbij, f.toEmbedding.map_fun', f.toEmbedding.map_rel'⟩⟩

/-- **Uniqueness of countable saturated structures.** Elementarily equivalent countable
`ℵ₀`-saturated structures are isomorphic. -/
theorem nonempty_equiv_of_countable {M N : Type w} [L.Structure M] [L.Structure N]
    [Countable M] [Countable N] (hM : L.IsSaturated (ℵ₀ : Cardinal.{w}) M)
    (hN : L.IsSaturated (ℵ₀ : Cardinal.{w}) N) (hMN : M ≅[L] N) : Nonempty (M ≃[L] N) :=
  hM.nonempty_equiv hN hMN Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0

end IsSaturated

end FirstOrder.Language
