/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Saturation.FiniteTypes
public import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Data.Finset.Max
import TauCeti.ModelTheory.Semantics
import TauCeti.SetTheory.Cardinal.Arithmetic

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

variable {L : Language} {M : Type*} [L.Structure M]

namespace IsSaturated

variable {κ : Cardinal.{w}}

/-- `exists_elementaryEmbedding` for `N` in the universe of `κ`. -/
private theorem exists_elementaryEmbedding_aux {N : Type w} [L.Structure N]
    (h : L.IsSaturated κ M) (hNM : N ≅[L] M) (hN : #N ≤ κ) : Nonempty (N ↪ₑ[L] M) := by
  classical
  -- Well-order `N` by an injection into the initial ordinal of `κ`.
  obtain ⟨e⟩ : Nonempty (N ↪ κ.ord.ToType) := (Cardinal.le_def _ _).1 (by simpa using hN)
  let I : N → Set N := fun n => {m | e m < e n}
  -- `Match n r y`: if `r` agrees with the predecessors of `n` on formulas, then `y` matches `n`
  -- over them.
  let Match (n : N) (r : I n → M) (y : M) : Prop :=
    (∀ φ : L.Formula (I n), φ.Realize ((↑) : I n → N) ↔ φ.Realize r) →
      ∀ φ : L.Formula (I n ⊕ Unit), φ.Realize (Sum.elim (↑) fun _ => n) ↔
        φ.Realize (Sum.elim r fun _ => y)
  -- Each element is sent to a match for it over its predecessors, if they agree on formulas.
  let step (n : N) (rec : ∀ m, e m < e n → M) : M :=
    haveI : Nonempty M := hNM.nonempty (Mn := ⟨n⟩)
    Classical.epsilon (Match n fun m => rec m.val m.property)
  have hwf : WellFounded fun a b : N => e a < e b := InvImage.wf e wellFounded_lt
  let g : N → M := hwf.fix step
  have hg (n : N) : g n = step n fun m _ => g m := hwf.fix_eq step n
  let Agree (S : Set N) : Prop :=
    ∀ φ : L.Formula S, φ.Realize ((↑) : S → N) ↔ φ.Realize (g ∘ (↑))
  -- A finite part of a set is bounded by its largest element, or is empty.
  have hfin (S : Set N) (hS : ∀ m ∈ S, Agree {x | e x ≤ e m}) : Agree S :=
    Formula.realize_iff_of_forall_finset_subset fun s => by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨∅, by simp, hNM.realize_formula_iff_of_empty g⟩
      · obtain ⟨m, -, hmax⟩ := s.exists_max_image (fun x => e x.val) hs
        exact ⟨{x | e x ≤ e m.val}, hmax, hS m.val m.property⟩
  have hJ (n : N) : Agree {m | e m ≤ e n} := by
    refine hwf.induction (C := fun n => Agree {m | e m ≤ e n}) n fun n ih => ?_
    have hIn : Agree (I n) := hfin _ fun m hm => ih m hm
    have : Nonempty M := hNM.nonempty (Mn := ⟨n⟩)
    obtain ⟨y, hy⟩ := h.exists_realize_formula_iff_sum_unit (Cardinal.mk_preimage_Iio_ord_lt e n) hIn n
    refine Formula.realize_iff_of_subset_insert (S := I n)
      (fun x (hx : e x ≤ e n) => Or.imp_right (fun hx => e.injective hx) hx.lt_or_eq) ?_
    rw [hg n]
    -- After `hg n`, the valuation `fun m => g m.val` in `step` is `g ∘ (↑)` by definition.
    exact Classical.epsilon_spec (p := Match n (g ∘ (↑))) ⟨y, fun _ => hy⟩ hIn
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
