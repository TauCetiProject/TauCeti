/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Scott.Height
import TauCeti.GroupTheory.Perm.Basic

/-!
# Scott height of structures in unary languages

In a relational language whose relation symbols all have arity at most one, such as the language
of one unary predicate, a structure is a set with each element coloured by the unary relations it
satisfies. Two tuples with the same atomic type have the same equality pattern and the same
colours entry by entry, so a colour-preserving permutation carries one to the other, and every
colour-preserving permutation is an automorphism. Tuples with the same atomic type are therefore
back-and-forth equivalent at every level: such a structure stabilizes internally at zero, and its
Scott height is at most `ω`, whatever its cardinality.

The bound `ω` cannot be lowered uniformly: pure sets, the structures of the empty language, of
`m` elements have Scott height `m + 1` (`TauCeti.scottHeight_empty_eq_natCard_add_one`).

## Main results

* `TauCeti.exists_equiv_comp_eq_of_sameAtomicType_of_unary`: tuples with the same atomic type lie
  in one automorphism orbit.
* `TauCeti.selfStabilizesCompletely_zero_of_unary`: such a structure stabilizes internally at zero.
* `TauCeti.selfStabilizationOrdinal_eq_zero_of_unary` and
  `TauCeti.internalScottRank_eq_one_of_unary` give its stabilization ordinal and internal rank.
* `TauCeti.scottHeight_le_omega0_of_unary`: its Scott height is at most `ω`.
-/

public section

universe u v w o

namespace TauCeti

open FirstOrder Language Structure
open scoped Ordinal

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, IsEmpty (L.Relations (n + 2))]
  {M : Type w} [L.Structure M]

/-- **Tuples of the same atomic type are automorphic in a unary language.** If every relation
symbol of `L` has arity at most one, two tuples of `M` with the same atomic type are related by an
automorphism of `M`: a permutation preserving the unary relations, which exists because
corresponding entries satisfy the same unary relations and the tuples have the same equality
pattern. -/
theorem exists_equiv_comp_eq_of_sameAtomicType_of_unary {n : ℕ} {a b : Fin n → M}
    (h : SameAtomicType (L := L) a b) : ∃ e : M ≃[L] M, e ∘ a = b := by
  -- a permutation preserving the unary relations satisfied by each element carries `a` to `b`
  obtain ⟨σ, hσ, hab⟩ := exists_perm_apply_eq_of_eq_iff
    (fun x (R : L.Relations 1) => RelMap R (Function.const (Fin 1) x)) h.eq_iff
    fun i => funext fun R => propext <| by
      simpa only [Function.comp_const] using h.rel_iff R (Function.const (Fin 1) i)
  refine ⟨{ toEquiv := σ, map_fun' := fun f => isEmptyElim f, map_rel' := ?_ }, funext hab⟩
  intro k R x
  match k, R, x with
  | 0, _, x => rw [Subsingleton.elim (σ.toFun ∘ x) x]
  | 1, R, x =>
    have hx : x = Function.const (Fin 1) (x 0) := funext fun i => by
      rw [Subsingleton.elim i 0, Function.const_apply]
    rw [hx, Function.comp_const]
    exact Iff.of_eq (congrFun (hσ (x 0)) R)
  | _ + 2, R, _ => exact isEmptyElim R

variable (M)

/-- A structure in a language whose relation symbols have arity at most one stabilizes internally
at zero: tuples with the same atomic type are back-and-forth equivalent at every level. -/
theorem selfStabilizesCompletely_zero_of_unary :
    SelfStabilizesCompletely (L := L) M (0 : Ordinal.{o}) :=
  selfStabilizesCompletely_of_exists_equiv M fun _ _ _ h =>
    exists_equiv_comp_eq_of_sameAtomicType_of_unary (BFEquiv.zero.mp h)

/-- The least internal stabilization ordinal of a unary structure is zero. -/
@[simp]
theorem selfStabilizationOrdinal_eq_zero_of_unary :
    selfStabilizationOrdinal (L := L) M = 0 :=
  le_antisymm (selfStabilizationOrdinal_le M (selfStabilizesCompletely_zero_of_unary M)) bot_le

/-- Every structure in a relational language of arity at most one has internal Scott rank one,
even when the different unary profiles occur with different multiplicities. -/
@[simp]
theorem internalScottRank_eq_one_of_unary : internalScottRank (L := L) M = 1 := by
  refine le_antisymm (internalScottRank_le_succ_selfStabilizationOrdinal.trans ?_)
    one_le_internalScottRank
  rw [selfStabilizationOrdinal_eq_zero_of_unary, zero_add]

/-- **Scott height in a unary language.** A structure in a language whose relation symbols have
arity at most one has Scott height at most `ω`, whatever its cardinality. -/
theorem scottHeight_le_omega0_of_unary : scottHeight (L := L) M ≤ ω :=
  scottHeight_le <| by
    simpa only [zero_add] using
      (selfStabilizesCompletely_zero_of_unary (L := L) M).stabilizesCompletely_add_omega0

end TauCeti
