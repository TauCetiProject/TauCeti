/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Scott.AshKnight
public import TauCeti.ModelTheory.Scott.Height
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.ModelTheory.Scott.AtomicDiagram
import Mathlib.Data.Fin.Tuple.Reflection

/-!
# Scott height of structures in unary languages

In a relational language whose relation symbols all have arity at most one, such as the language
of one unary predicate, a structure is a set with each element coloured by the unary relations it
satisfies. Two tuples with the same atomic type have the same equality pattern and the same
colours entry by entry, so a colour-preserving permutation carries one to the other, and every
colour-preserving permutation is an automorphism. Tuples with the same atomic type are therefore
back-and-forth equivalent at every level: such a structure stabilizes internally at zero, its
Ash–Knight rank is zero, and its Scott height is at most `ω`, whatever its cardinality.

The bound `ω` cannot be lowered uniformly: pure sets, the structures of the empty language, of
`m` elements have Scott height `m + 1` (`TauCeti.scottHeight_empty_eq_natCard_add_one`).

If the language additionally has finitely many relation symbols, every automorphism orbit is
defined without parameters by the finitary atomic diagram (`Σ^in_0`), so the parameterless Scott
rank is `1`, again whatever the cardinality.

## Main results

* `TauCeti.exists_equiv_comp_eq_of_sameAtomicType_of_unary`: tuples with the same atomic type lie
  in one automorphism orbit.
* `TauCeti.selfStabilizesCompletely_zero_of_unary`: such a structure stabilizes internally at zero.
* `TauCeti.selfStabilizationOrdinal_eq_zero_of_unary` and
  `TauCeti.internalScottRank_eq_one_of_unary` give its stabilization ordinal and internal rank.
* `TauCeti.scottHeight_le_omega0_of_unary`: its Scott height is at most `ω`.
* `TauCeti.ashKnightRank_eq_zero_of_unary`: its Ash–Knight rank is `0`.
* `TauCeti.parameterlessScottRank_eq_one_of_unary`: when the language is also finite, its
  parameterless Scott rank is `1`.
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
  obtain ⟨σ, hσ, hab⟩ :=
    exists_perm_apply_eq_of_eq_iff L.unaryProfile h.eq_iff h.unaryProfile_eq
  refine ⟨{ toEquiv := σ, map_fun' := fun f => isEmptyElim f, map_rel' := ?_ }, funext hab⟩
  intro k R x
  match k, R, x with
  | 0, _, x => rw [Subsingleton.elim (σ.toFun ∘ x) x]
  | 1, R, x =>
    have hx : x = ![x 0] := (FinVec.etaExpand_eq x).symm
    rw [hx, Equiv.toFun_as_coe]
    simpa only [mem_unaryProfile, Matrix.cons_fin_one, Function.comp_def] using
      Set.ext_iff.mp (hσ (x 0)) R
  | _ + 2, R, _ => exact isEmptyElim R

variable (M)

/-- A structure in a language whose relation symbols have arity at most one stabilizes internally
at zero: tuples with the same atomic type are back-and-forth equivalent at every level. -/
theorem selfStabilizesCompletely_zero_of_unary :
    SelfStabilizesCompletely (L := L) M (0 : Ordinal.{o}) :=
  selfStabilizesCompletely_of_exists_equiv M fun _ _ _ h =>
    exists_equiv_comp_eq_of_sameAtomicType_of_unary (BFEquiv.zero.mp h)

/-- The least internal stabilization ordinal of a unary structure is zero. -/
theorem selfStabilizationOrdinal_eq_zero_of_unary :
    selfStabilizationOrdinal (L := L) M = 0 :=
  le_antisymm (selfStabilizationOrdinal_le M (selfStabilizesCompletely_zero_of_unary M)) bot_le

/-- Every structure in a relational language of arity at most one has internal Scott rank one,
even when the different unary profiles occur with different multiplicities. -/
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

/-- Every structure in a relational language of arity at most one has Ash–Knight rank `0`. -/
theorem ashKnightRank_eq_zero_of_unary : ashKnightRank (L := L) M = 0 := by
  have h := ashKnightRank_le_two_mul_selfStabilizationOrdinal (L := L) M
  rw [selfStabilizationOrdinal_eq_zero_of_unary M, mul_zero] at h
  exact le_antisymm h bot_le

/-- **Parameterless Scott rank in a finite unary language.** Every structure, of any cardinality,
in a finite relational language whose relation symbols all have arity at most one has
parameterless Scott rank `1`. -/
theorem parameterlessScottRank_eq_one_of_unary [Finite (Σ k, L.Relations k)] :
    parameterlessScottRank (L := L) M = 1 := by
  have h0 : OrbitsDefinableBySigmaInf (L := L) M (0 : Ordinal.{w}) :=
    (orbitsDefinableBySigmaInf_def M _).mpr fun n a => by
      refine ⟨(firstOrderAtomicDiagram (L := L) a).toOmega,
        BoundedFormulaInf.isSigmaInf_zero.mpr (isQF_firstOrderAtomicDiagram a).isFinitaryQF_toInf,
        fun b => ?_⟩
      rw [BoundedFormula.realize_toInf, realize_firstOrderAtomicDiagram_iff_sameAtomicType]
      exact ⟨exists_equiv_comp_eq_of_sameAtomicType_of_unary,
        fun ⟨σ, hσ⟩ => hσ ▸ (σ.bfLe (0 : Ordinal.{0}) a).sameAtomicType⟩
  have hpos : 0 < parameterlessScottRank (L := L) M :=
    (parameterlessScottRank_pos_iff M).mpr ⟨0, h0⟩
  exact le_antisymm (parameterlessScottRank_le zero_lt_one (h0.mono bot_le))
    (Order.one_le_iff_pos.mpr hpos)

end TauCeti
