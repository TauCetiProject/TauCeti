/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Saturation.FiniteTypes
public import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Data.Finset.Max

/-!
# Universality of saturated structures

A `κ`-saturated structure `M` is `κ`-universal: every structure `N` elementarily equivalent to
`M` with at most `κ` elements embeds elementarily into `M`
(`FirstOrder.Language.IsSaturated.exists_elementaryEmbedding`). This is Marker,
*Model Theory: An Introduction*, Lemma 4.3.17.

The proof well-orders `N` so that every proper initial segment has fewer than `κ` elements, and
defines the embedding by well-founded recursion, matching each element of `N` with an element of
`M` by the one-step extension `FirstOrder.Language.IsSaturated.exists_realize_formula_iff_sum_unit`.
Agreement on all formulas passes to unions of chains because a formula has finitely many free
variables (`FirstOrder.Language.Formula.realize_iff_of_forall_finset`).

Marker states the lemma for infinite `κ`; the proof here needs no such hypothesis.
-/

public section

open scoped Cardinal

namespace FirstOrder.Language

universe w w'

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]

/-- Two parameter families agree on all formulas once they agree on all formulas over every
finite subfamily, since a formula has finitely many free variables. -/
theorem Formula.realize_iff_of_forall_finset {ι : Type*} {a : ι → N} {b : ι → M}
    (h : ∀ (s : Finset ι) (φ : L.Formula s), φ.Realize (a ∘ (↑)) ↔ φ.Realize (b ∘ (↑)))
    (φ : L.Formula ι) : φ.Realize a ↔ φ.Realize b := by
  classical
  have := h φ.freeVarFinset (φ.restrictFreeVar id)
  unfold Formula.Realize at this ⊢
  rwa [BoundedFormula.realize_restrictFreeVar (f := id) (v := a ∘ Subtype.val) a fun _ => rfl,
    BoundedFormula.realize_restrictFreeVar (f := id) (v := b ∘ Subtype.val) b fun _ => rfl]
    at this

namespace IsSaturated

/-- Agreement of a map `g` with the inclusion of `S` on all formulas follows from agreement on
sets containing each finite part of `S`. -/
private theorem realize_iff_of_forall_finset_subset {S : Set N} {g : N → M}
    (h : ∀ s : Finset S, ∃ T : Set N, (∀ x ∈ s, (x : N) ∈ T) ∧
      ∀ φ : L.Formula T, φ.Realize ((↑) : T → N) ↔ φ.Realize (g ∘ (↑)))
    (φ : L.Formula S) : φ.Realize ((↑) : S → N) ↔ φ.Realize (g ∘ (↑)) := by
  refine Formula.realize_iff_of_forall_finset (fun s ψ => ?_) φ
  obtain ⟨T, hsT, hT⟩ := h s
  let f : s → T := fun x => ⟨x.val.val, hsT x.val x.property⟩
  exact (Formula.realize_relabel (g := f)).symm.trans
    ((hT (ψ.relabel f)).trans (Formula.realize_relabel (g := f)))

/-- Over no parameters, every map agrees with the inclusion on all formulas, by elementary
equivalence. -/
private theorem realize_iff_of_empty (hNM : N ≅[L] M) (g : N → M)
    (φ : L.Formula (∅ : Set N)) : φ.Realize ((↑) : (∅ : Set N) → N) ↔ φ.Realize (g ∘ (↑)) := by
  have := hNM.realize_sentence (φ.relabel (isEmptyElim : (∅ : Set N) → Empty))
  simp only [Sentence.Realize, Formula.realize_relabel] at this
  convert this using 2 <;> exact Subsingleton.elim _ _

/-- Agreement over `S` together with one more element `n` gives agreement over every set
contained in `S ∪ {n}`. -/
private theorem realize_iff_of_subset_insert {S T : Set N} {n : N} {g : N → M}
    (hT : ∀ x ∈ T, x ∈ S ∨ x = n)
    (h : ∀ φ : L.Formula (S ⊕ Unit), φ.Realize (Sum.elim (↑) fun _ => n) ↔
      φ.Realize (Sum.elim (g ∘ (↑)) fun _ => g n))
    (φ : L.Formula T) : φ.Realize ((↑) : T → N) ↔ φ.Realize (g ∘ (↑)) := by
  classical
  let f : T → S ⊕ Unit := fun x =>
    if hx : x.val ∈ S then Sum.inl ⟨x.val, hx⟩ else Sum.inr ()
  have hf : ∀ x, Sum.elim ((↑) : S → N) (fun _ => n) (f x) = x.val := fun x => by
    by_cases hx : x.val ∈ S
    · simp [f, hx]
    · simp [f, hx, ((hT x.val x.property).resolve_left hx).symm]
  have hgf : Sum.elim (g ∘ ((↑) : S → N)) (fun _ : Unit => g n) =
      g ∘ Sum.elim (↑) fun _ : Unit => n := by
    funext x; cases x <;> rfl
  have := h (φ.relabel f)
  rw [Formula.realize_relabel, Formula.realize_relabel, hgf] at this
  convert this using 2 <;> funext x <;> simp [hf]

variable {κ : Cardinal.{w}}

/-- Through an injection into the initial ordinal of `κ`, every element of `N` has fewer than
`κ` predecessors. -/
private theorem mk_setOf_lt_lt {N : Type w} (e : N ↪ κ.ord.ToType) (n : N) :
    #{m | e m < e n} < κ :=
  calc #{m | e m < e n} ≤ #(Set.Iio (e n)) :=
        Cardinal.mk_preimage_of_injective e (Set.Iio (e n)) e.injective
    _ < #κ.ord.ToType := Cardinal.mk_Iio_lt _ (by simp)
    _ = κ := Cardinal.mk_ord_toType κ

/-- `exists_elementaryEmbedding` for `N` in the universe of `κ`. -/
private theorem exists_elementaryEmbedding_aux {N : Type w} [L.Structure N]
    (h : L.IsSaturated κ M) (hNM : N ≅[L] M) (hN : #N ≤ κ) : Nonempty (N ↪ₑ[L] M) := by
  classical
  -- Well-order `N` by an injection into the initial ordinal of `κ`.
  obtain ⟨e⟩ : Nonempty (N ↪ κ.ord.ToType) := (Cardinal.le_def _ _).1 (by simpa using hN)
  let I : N → Set N := fun n => {m | e m < e n}
  -- Each element is sent to a match for it over its predecessors, if they agree on formulas.
  let step (n : N) (rec : ∀ m, e m < e n → M) : M :=
    haveI : Nonempty M := hNM.nonempty (Mn := ⟨n⟩)
    Classical.epsilon fun y : M =>
      (∀ φ : L.Formula (I n), φ.Realize ((↑) : I n → N) ↔
          φ.Realize fun m : I n => rec m.val m.property) →
        ∀ φ : L.Formula (I n ⊕ Unit), φ.Realize (Sum.elim (↑) fun _ => n) ↔
          φ.Realize (Sum.elim (fun m : I n => rec m.val m.property) fun _ => y)
  have hwf : WellFounded fun a b : N => e a < e b := InvImage.wf e wellFounded_lt
  let g : N → M := hwf.fix step
  have hg (n : N) : g n = step n fun m _ => g m := hwf.fix_eq step n
  let Agree (S : Set N) : Prop :=
    ∀ φ : L.Formula S, φ.Realize ((↑) : S → N) ↔ φ.Realize (g ∘ (↑))
  -- A finite part of a set is bounded by its largest element, or is empty.
  have hfin (S : Set N) (hS : ∀ m ∈ S, Agree {x | e x ≤ e m}) : Agree S :=
    realize_iff_of_forall_finset_subset fun s => by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨∅, by simp, realize_iff_of_empty hNM g⟩
      · obtain ⟨m, -, hmax⟩ := s.exists_max_image (fun x => e x.val) hs
        exact ⟨{x | e x ≤ e m.val}, hmax, hS m.val m.property⟩
  have hJ (n : N) : Agree {m | e m ≤ e n} := by
    refine hwf.induction (C := fun n => Agree {m | e m ≤ e n}) n fun n ih => ?_
    have hIn : Agree (I n) := hfin _ fun m hm => ih m hm
    have : Nonempty M := hNM.nonempty (Mn := ⟨n⟩)
    obtain ⟨y, hy⟩ := h.exists_realize_formula_iff_sum_unit (mk_setOf_lt_lt e n) hIn n
    refine realize_iff_of_subset_insert (S := I n)
      (fun x (hx : e x ≤ e n) => Or.imp_right (fun hx => e.injective hx) hx.lt_or_eq) ?_
    rw [hg n]
    exact Classical.epsilon_spec (p := fun y : M =>
      (∀ φ : L.Formula (I n), φ.Realize ((↑) : I n → N) ↔ φ.Realize (g ∘ (↑))) →
        ∀ φ : L.Formula (I n ⊕ Unit), φ.Realize (Sum.elim (↑) fun _ => n) ↔
          φ.Realize (Sum.elim (g ∘ (↑)) fun _ => y)) ⟨y, fun _ => hy⟩ hIn
  have huniv : Agree Set.univ := hfin _ fun m _ => hJ m
  refine ⟨⟨g, fun k φ x => ?_⟩⟩
  have := huniv (φ.relabel fun i => (⟨x i, trivial⟩ : (Set.univ : Set N)))
  rw [Formula.realize_relabel, Formula.realize_relabel] at this
  exact this.symm

/-- A `κ`-saturated structure is `κ`-universal: every elementarily equivalent structure with at
most `κ` elements, in any universe, embeds elementarily into it. -/
theorem exists_elementaryEmbedding {N : Type w'} [L.Structure N] (h : L.IsSaturated κ M)
    (hNM : N ≅[L] M) (hN : Cardinal.lift.{w} #N ≤ Cardinal.lift.{w'} κ) :
    Nonempty (N ↪ₑ[L] M) := by
  -- Move `N` to the universe of `κ` along an equivalence, which is an elementary embedding.
  obtain ⟨e⟩ : Nonempty (N ↪ κ.ord.ToType) := Cardinal.lift_mk_le'.1 (by simpa using hN)
  have : Small.{w} N := small_of_injective e.injective
  let := _root_.Equiv.inducedStructure (L := L) (equivShrink N)
  let E : N ≃[L] Shrink.{w} N := _root_.Equiv.inducedStructureEquiv (equivShrink N)
  obtain ⟨f⟩ := exists_elementaryEmbedding_aux h
    ((StrongHomClass.elementarilyEquivalent E).symm.trans hNM)
    ((Cardinal.mk_le_of_injective (e.injective.comp (equivShrink N).symm.injective)).trans
      (Cardinal.mk_ord_toType κ).le)
  exact ⟨f.comp E.toElementaryEmbedding⟩

/-- An `ℵ₀`-saturated structure is countably universal: every countable elementarily equivalent
structure, in any universe, embeds elementarily into it. -/
theorem exists_elementaryEmbedding_of_countable {N : Type w'} [L.Structure N] [Countable N]
    (h : L.IsSaturated (ℵ₀ : Cardinal.{w}) M) (hNM : N ≅[L] M) : Nonempty (N ↪ₑ[L] M) :=
  h.exists_elementaryEmbedding hNM (by simp)

end IsSaturated

end FirstOrder.Language
