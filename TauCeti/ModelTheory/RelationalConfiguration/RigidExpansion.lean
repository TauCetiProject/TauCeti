/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.WellOrder
public import TauCeti.SetTheory.Descriptive.Antichain

/-!
# Expansions of a fixed well-order by a unary predicate

On a countable carrier, the order types in an analytic family of coded well-orders are bounded
below the first uncountable ordinal. Yet a single order type can already support continuum many
isomorphism classes. On any infinite carrier, with one additional unary symbol, the codes assigning
a prescribed well-order to the binary symbol contain a continuous Cantor family of pairwise
non-isomorphic codes
(`FirstOrder.Language.Relations.hasCantorAntichainOn_setOf_codeRel_eq`).

The construction varies the predicate on a countably infinite sequence of distinct elements.
Rigidity of the fixed well-order prevents a relabelling from identifying distinct choices.
-/

public section

open FirstOrder FirstOrder.Language

open TauCeti.RelationalConfiguration

namespace FirstOrder.Language.Relations

variable {L : Language} [L.IsRelational] {V : Type*} [Infinite V]

/-- Every fixed well-order on an infinite carrier admits a continuous Cantor family of
pairwise non-isomorphic expansions in the presence of a unary predicate. -/
theorem hasCantorAntichainOn_setOf_codeRel_eq (lt : L.Relations 2) (P : L.Relations 1)
    (r : V → V → Prop) [IsWellOrder V r] :
    (isoSetoid L V).HasCantorAntichainOn {c | codeRel lt c = r} := by
  let i := Infinite.natEmbedding V
  let a := fun n => atom P ![i n]
  have ha : Function.Injective a := (atom_unary_injective P).comp i.injective
  let S := relStructure lt r (i 0)
  let c := @ofStructure L V S
  let f := fun b : ℕ → Bool => TauCeti.RelationalConfiguration.mk (Function.extend a b c.eval)
  have read (b : ℕ → Bool) (n : ℕ) : (f b).eval (a n) = b n :=
    (eval_mk _ _).trans (ha.extend_apply b c.eval n)
  have unchanged {t : Atom L V} (ht : ¬ ∃ n, a n = t) (b : ℕ → Bool) :
      (f b).eval t = c.eval t :=
    (eval_mk _ _).trans (Function.extend_apply' b c.eval t ht)
  have fixed (b : ℕ → Bool) : codeRel lt (f b) = r := by
    funext x y
    have h : ¬ ∃ n, a n = atom lt ![x, y] := by
      rintro ⟨n, hn⟩
      have : 1 = (2 : ℕ) := congrArg Sigma.fst (atom_eq_atom_iff.1 hn).1
      contradiction
    rw [codeRel_iff, unchanged h, ← codeRel_iff]
    exact propext ((@codeRel_ofStructure L V S lt x y).trans (relMap_relStructure_self lt r _ x y))
  refine Setoid.hasCantorAntichainOn_iff.2 ⟨f, continuous_iff.2 ?_, fixed, ?_⟩
  · intro t
    by_cases ht : ∃ n, a n = t
    · obtain ⟨n, rfl⟩ := ht
      simpa only [read] using (continuous_apply n : Continuous fun b : ℕ → Bool => b n)
    · simp only [unchanged ht, continuous_const]
  · intro b b' hne hiso
    have hb : f b ∈ wellOrderClass lt := by
      rw [mem_wellOrderClass, fixed]
      infer_instance
    have he := (isoSetoid_iff_eq_of_codeRel_eq hb ((fixed b).trans (fixed b').symm)).1 hiso
    apply hne
    funext n
    rw [← read b n, he, read]

/-- A unary predicate in addition to the distinguished binary symbol suffices for the class
of coded well-orders to contain a Cantor antichain for isomorphism. -/
theorem hasCantorAntichainOn_wellOrderClass (lt : L.Relations 2) (P : L.Relations 1) :
    (isoSetoid L V).HasCantorAntichainOn (wellOrderClass lt) := by
  apply (lt.hasCantorAntichainOn_setOf_codeRel_eq P (WellOrderingRel (α := V))).mono
  intro c hc
  rw [Set.mem_ofPred_eq] at hc
  rw [mem_wellOrderClass, hc]
  infer_instance

end FirstOrder.Language.Relations
