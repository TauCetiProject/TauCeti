/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Order
import Mathlib.Data.Finset.Sort
import Mathlib.ModelTheory.Skolem
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.OrderIsoNat
import TauCeti.ModelTheory.Ultrapower

/-!
# Ordered structures from the order of a type, and non-well-founded models

Mathlib's `FirstOrder.Language.orderStructure` makes a type with `≤` a structure in the language
of orders, but it is not an instance, and neither it nor a structure in an expanded language
`L.sum Language.order` is known to be an `OrderedStructure`. This file supplies both instances.
Thus, after installing `orderStructure M` and an `L`-structure on `M`, for example
`FirstOrder.Ring.compatibleRingOfRing M` for the language of rings, the expanded structure on `M`
interprets `≤` as the order of `M`, and results stated for ordered structures apply to it.
The age of every infinite linear order is the class of all finite linear orders, and a
well-ordered structure in an ordered language has no automorphism but the identity.

It also shows that well-foundedness is not first-order: in any ordered language `L`, every
infinite linearly ordered `L`-structure is elementarily equivalent to a linearly ordered
`L`-structure that is not well-founded, and when `L` has countably many symbols, to a countable
one in any universe. An infinite linear order contains a strictly monotone or strictly antitone
sequence, so in an ultrapower over a nonprincipal ultrafilter on `ℕ` its shifted copies form a
strictly decreasing sequence, and by Łoś's theorem the ultrapower is elementarily equivalent to
the original structure. When `L` is countable, a countable elementary substructure containing this
sequence, given by the downward Löwenheim–Skolem theorem, yields the required countable model in
any universe via `Shrink`. Consequently, for an infinite countable well-ordered `L`-structure `M`
in a countable ordered language `L`, no first-order `L`-theory has, among countable linearly
ordered structures, exactly the copies of `M` as its models.

## Main results

* `FirstOrder.Language.order_age_eq_of_infinite`: the age of an infinite linear order consists of
  all finite linear orders.
* `FirstOrder.Language.Equiv.subsingleton_of_subsingleton_orderIso`: ordered structures with at
  most one order isomorphism between them have at most one isomorphism between them; in
  particular a well-ordered structure in an ordered language is rigid.
* `FirstOrder.Language.exists_elementarilyEquivalent_not_wellFoundedLT`: every infinite linearly
  ordered structure in an ordered language is elementarily equivalent to a linearly ordered
  structure in the same universe that is not well-founded.
* `FirstOrder.Language.exists_countable_elementarilyEquivalent_not_wellFoundedLT`: in a countable
  ordered language, every infinite linearly ordered structure is elementarily equivalent to a
  countable linearly ordered structure, in any universe, that is not well-founded.
* `FirstOrder.Language.not_exists_theory_model_iff_nonempty_equiv`: in a countable ordered
  language, no first-order theory has as its countable linearly ordered models exactly the
  structures isomorphic to a given infinite countable well-ordered structure.
* `TauCeti.not_exists_theory_model_iff_nonempty_orderIso`: for an infinite countable well-order
  `M`, no first-order theory in the language of orders has as its countable linearly ordered
  models exactly the orders isomorphic to `M`.
-/

public section

universe u v w w'

namespace FirstOrder.Language

/-- The theory of linear orders in any ordered language is finite. -/
@[simp]
theorem finite_linearOrderTheory (L : Language) [L.IsOrdered] : L.linearOrderTheory.Finite := by
  simp [linearOrderTheory, partialOrderTheory, preorderTheory]

/-- The order structure of a type interprets the order symbol `≤` as the order of the type. -/
instance orderedStructure_orderStructure (M : Type*) [LE M] :
    @OrderedStructure Language.order M _ _ (orderStructure M) :=
  @OrderedStructure.mk _ _ _ _ (orderStructure M) fun _ ↦ Iff.rfl

/-- A type with an explicitly given linear order models the theory of linear orders under the
corresponding order structure. -/
theorem orderStructure_model_of_linearOrder {X : Type*} (lo : LinearOrder X) :
    @Theory.Model _ X (@orderStructure X lo.toLE) Language.order.linearOrderTheory := by
  let := lo
  let := orderStructure X
  infer_instance

/-- Expanding a language by the order symbol preserves the interpretation of `≤`. -/
instance orderedStructure_sum {L : Language} {M : Type*} [L.Structure M] [LE M]
    [Language.order.Structure M] [Language.order.OrderedStructure M] :
    (L.sum Language.order).OrderedStructure M :=
  -- The order symbol of `L.sum Language.order` is `Sum.inr leSymb`.
  ⟨fun x ↦ (congrFun (relMap_sumInr (L₁ := L) leSymb) x).to_iff.trans (relMap_leSymb x)⟩

/-- The age of an infinite linear order, as a structure in the language of orders, is the class
of all finite linear orders. This generalizes `FirstOrder.Language.dlo_age`, for dense linear
orders. -/
theorem order_age_eq_of_infinite (M : Type w) [Language.order.Structure M]
    [M ⊨ Language.order.linearOrderTheory] [Infinite M] :
    Language.order.age M = {N : CategoryTheory.Bundled.{w} Language.order.Structure |
      Finite N ∧ N ⊨ Language.order.linearOrderTheory} := by
  classical
  ext N
  refine ⟨fun ⟨hF, h⟩ => ⟨hF.finite, Theory.IsUniversal.models_of_embedding h.some⟩,
    fun ⟨hF, h⟩ => ⟨Structure.FG.of_finite, ?_⟩⟩
  let := Language.order.linearOrderOfModels M
  let := Language.order.linearOrderOfModels N
  exact ⟨StrongHomClass.toEmbedding (nonempty_orderEmbedding_of_finite_infinite N M).some⟩

/-- Two ordered structures in an ordered language with at most one order isomorphism between them
have at most one isomorphism between them, since an isomorphism is an order isomorphism. For
instance, a well-ordered structure is rigid, by `OrderIso.subsingleton_of_wellFoundedLT`. -/
instance Equiv.subsingleton_of_subsingleton_orderIso {L : Language} [L.IsOrdered] {M N : Type*}
    [L.Structure M] [LE M] [L.OrderedStructure M] [L.Structure N] [LE N] [L.OrderedStructure N]
    [Subsingleton (M ≃o N)] : Subsingleton (M ≃[L] N) := by
  let := StrongHomClass.toOrderIsoClass L M N (M ≃[L] N)
  refine ⟨fun f g => ?_⟩
  have h := Subsingleton.elim (OrderIso.ofClass f) (OrderIso.ofClass g)
  ext x
  simpa using DFunLike.congr_fun h x

section NonWellFounded

open Cardinal Filter Structure

/-- **Well-foundedness is not first-order.** Every infinite linearly ordered structure in an
ordered language is elementarily equivalent to a linearly ordered structure in the same universe
that is not well-founded. -/
theorem exists_elementarilyEquivalent_not_wellFoundedLT (L : Language.{u, v}) [L.IsOrdered]
    (M : Type w) [L.Structure M] [LinearOrder M] [L.OrderedStructure M] [Infinite M] :
    ∃ (N : Type w) (_ : L.Structure N) (_ : LinearOrder N) (_ : L.OrderedStructure N),
      (M ≅[L] N) ∧ ¬ WellFoundedLT N := by
  classical
  -- A family of sequences in `M` that is strictly decreasing in its first index eventually:
  -- shifted copies of a strictly monotone sequence, or a strictly antitone one.
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ → M, ∀ i, ∀ᶠ n in atTop, x (i + 1) n < x i n := by
    obtain ⟨f, hf | hf⟩ := Infinite.exists_strictMono_or_strictAnti M
    · refine ⟨fun i n => f (n - i), fun i => ?_⟩
      filter_upwards [eventually_gt_atTop i] with n hn
      exact hf (by omega)
    · exact ⟨fun i _ => f i, fun i => .of_forall fun _ => hf (Nat.lt_succ_self i)⟩
  let u := hyperfilter ℕ
  let P := (u : Filter ℕ).Product fun _ => M
  have hMP : M ≅[L] P := (Ultraproduct.diagonal L u M).elementarilyEquivalent
  have : P ⊨ L.linearOrderTheory := hMP.theory_model
  let : LinearOrder P := L.linearOrderOfModels P
  let a : ℕ → P := fun i => (x i : P)
  have hrel (i j : ℕ) : a i ≤ a j ↔ ∀ᶠ n in (u : Filter ℕ), x i n ≤ x j n := by
    have h := Ultraproduct.realize_formula_cast (u := u) (M := fun _ => M)
      ((leSymb : L.Relations 2).formula₂ (.var 0) (.var 1)) ![x i, x j]
    simp only [Formula.realize_rel₂, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      relMap_leSymb] at h
    exact h
  refine ⟨P, inferInstance, inferInstance, inferInstance, hMP, fun _ =>
    not_strictAnti_of_wellFoundedLT a (strictAnti_nat_of_succ_lt fun i => ?_)⟩
  have hi : ∀ᶠ n in (u : Filter ℕ), x (i + 1) n < x i n := Nat.hyperfilter_le_atTop (hx i)
  refine lt_iff_le_not_ge.mpr ⟨(hrel _ _).mpr (hi.mono fun _ h => h.le), fun h => ?_⟩
  obtain ⟨n, h₁, h₂⟩ := ((hrel _ _).mp h).and hi |>.exists
  exact h₂.not_ge h₁

/-- **Well-foundedness is not first-order (countable model).** Every infinite linearly ordered
structure in a countable ordered language is elementarily equivalent to a countable linearly
ordered structure, in any universe, that is not well-founded. -/
theorem exists_countable_elementarilyEquivalent_not_wellFoundedLT (L : Language.{u, v})
    [L.IsOrdered] [Countable L.Symbols] (M : Type w) [L.Structure M] [LinearOrder M]
    [L.OrderedStructure M] [Infinite M] :
    ∃ (N : Type w') (_ : L.Structure N) (_ : LinearOrder N) (_ : L.OrderedStructure N),
      Countable N ∧ (M ≅[L] N) ∧ ¬ WellFoundedLT N := by
  obtain ⟨P, _, _, _, hMP, hwfP⟩ := exists_elementarilyEquivalent_not_wellFoundedLT L M
  obtain ⟨⟨a, ha⟩⟩ : Nonempty { f : ℕ → P // ∀ n, f (n + 1) < f n } :=
    not_isEmpty_iff.mp fun h => hwfP (wellFounded_iff_isEmpty_descending_chain.mpr h)
  have : Infinite P := hMP.infinite
  obtain ⟨S, hS, hcard⟩ := exists_elementarySubstructure_card_eq L (Set.range a)
    (ℵ₀ : Cardinal.{w}) le_rfl (by simpa using Cardinal.mk_range_le_lift (f := a))
    (by simpa [Language.card] using
      Cardinal.lift_le.{w}.mpr (Cardinal.mk_le_aleph0_iff.mpr ‹Countable L.Symbols›))
    (by simp)
  have hSc : Countable S := Cardinal.mk_le_aleph0_iff.mp (by simpa using hcard.le)
  have hwfS : ¬ WellFoundedLT S := fun _ =>
    not_strictAnti_of_wellFoundedLT (fun i => (⟨a i, hS ⟨i, rfl⟩⟩ : S))
      (strictAnti_nat_of_succ_lt ha)
  have : L.OrderedStructure S := inferInstanceAs (L.OrderedStructure S.toSubstructure)
  let : L.Structure (Shrink.{w'} S) := (equivShrink.{w'} S).inducedStructure
  have : L.OrderedStructure (Shrink.{w'} S) :=
    ⟨fun x => by simp [Equiv.inducedStructure_RelMap, ← orderIsoShrink_symm_apply]⟩
  refine ⟨Shrink.{w'} S, inferInstance, inferInstance, inferInstance,
    Countable.of_equiv S (equivShrink.{w'} S),
    hMP.trans (S.elementarilyEquivalent.symm.trans
      (StrongHomClass.elementarilyEquivalent (equivShrink.{w'} S).inducedStructureEquiv)),
    fun _ => hwfS (orderIsoShrink.{w'} S).toOrderEmbedding.wellFoundedLT⟩

/-- **Infinite well-ordered structures are not first-order axiomatizable among countable
structures.** In any countable ordered language `L`, for an infinite countable well-ordered
`L`-structure `M`, no first-order `L`-theory has as its countable linearly ordered models, in any
universe, exactly the `L`-structures isomorphic to `M`. -/
theorem not_exists_theory_model_iff_nonempty_equiv (L : Language.{u, v}) [L.IsOrdered]
    [Countable L.Symbols] (M : Type w) [L.Structure M] [LinearOrder M] [L.OrderedStructure M]
    [WellFoundedLT M] [Infinite M] [Countable M] :
    ¬ ∃ T : L.Theory, ∀ (N : Type w') [L.Structure N] [LinearOrder N]
      [L.OrderedStructure N] [Countable N], N ⊨ T ↔ Nonempty (M ≃[L] N) := by
  rintro ⟨T, hT⟩
  let : L.Structure (Shrink.{w'} M) := (equivShrink.{w'} M).inducedStructure
  have : L.OrderedStructure (Shrink.{w'} M) :=
    ⟨fun x => by simp [Equiv.inducedStructure_RelMap, ← orderIsoShrink_symm_apply]⟩
  have hMM' : M ≅[L] Shrink.{w'} M :=
    StrongHomClass.elementarilyEquivalent (equivShrink.{w'} M).inducedStructureEquiv
  have : Countable (Shrink.{w'} M) := Countable.of_equiv M (equivShrink.{w'} M)
  have : Shrink.{w'} M ⊨ T := (hT (Shrink.{w'} M)).mpr ⟨(equivShrink.{w'} M).inducedStructureEquiv⟩
  have : M ⊨ T := hMM'.theory_model_iff.mpr inferInstance
  obtain ⟨N, _, _, _, _, hMN, hwf⟩ :=
    exists_countable_elementarilyEquivalent_not_wellFoundedLT.{u, v, w, w'} L M
  obtain ⟨f⟩ := (hT N).mp hMN.theory_model
  let := StrongHomClass.toOrderIsoClass L N M (N ≃[L] M)
  exact hwf (OrderIso.ofClass f.symm).toOrderEmbedding.wellFoundedLT

end NonWellFounded

end FirstOrder.Language

namespace TauCeti

open FirstOrder FirstOrder.Language

/-- **Infinite well-orders are not first-order axiomatizable among countable structures.** For
an infinite countable well-order `M`, no first-order theory in the language of orders has as its
countable linearly ordered models, in any universe, exactly the orders isomorphic to `M`. Contrast
`TauCeti.exists_sentenceω_realize_iff_nonempty_orderIso` in `TauCeti.ModelTheory.Scott.WellOrder`,
which gives a single `Lω₁ω` sentence with this property. -/
theorem not_exists_theory_model_iff_nonempty_orderIso (M : Type w) [LinearOrder M]
    [WellFoundedLT M] [Infinite M] [Countable M] :
    ¬ ∃ T : Language.order.Theory, ∀ (N : Type w') [Language.order.Structure N] [LinearOrder N]
      [Language.order.OrderedStructure N] [Countable N], N ⊨ T ↔ Nonempty (M ≃o N) := by
  rintro ⟨T, hT⟩
  let := orderStructure M
  refine not_exists_theory_model_iff_nonempty_equiv.{0, 0, w, w'} Language.order M
    ⟨T, fun N _ _ _ _ => (hT N).trans ⟨fun ⟨e⟩ => ⟨StrongHomClass.toEquiv e⟩, fun ⟨e⟩ => ?_⟩⟩
  let := StrongHomClass.toOrderIsoClass Language.order M N (M ≃[Language.order] N)
  exact ⟨OrderIso.ofClass e⟩

end TauCeti
