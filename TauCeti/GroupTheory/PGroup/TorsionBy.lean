/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Rank
public import TauCeti.Algebra.Module.Torsion.Subgroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.Rank
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PrimeTorsion
import TauCeti.LinearAlgebra.FreeModule.ModN

/-!
# Torsion subgroups of abelian `p`-groups

In an abelian `p`-group `G`, the subgroup `G[p]` detects triviality: a subgroup of `G` meeting
`G[p]` only in zero is zero. If `G` is finite and `p` is prime, then `G[p]` has `p ^ d` elements,
where `d` is the least number of generators of `G`. A finite `p`-group with at most `p` elements
killed by `p` is cyclic; this is the additive form of
`IsPGroup.isCyclic_of_card_ker_powMonoidHom_le`.

## Main results

* `IsAddPGroup.eq_bot_of_disjoint_torsionBy`: a subgroup meeting `G[p]` trivially is zero.
* `IsAddPGroup.isAddCyclic_of_natCard_torsionBy_le`: a finite `p`-group with at most `p`
  elements killed by `p` is cyclic.
* `IsAddPGroup.natCard_torsionBy_eq_pow_rank`: a finite `p`-group has `p ^ d` elements killed by
  `p`, where `d` is its least number of generators.
* `IsAddPGroup.iSup_torsionBy_pow_eq_top`: the subgroups killed by powers of `p` exhaust
  an abelian `p`-group.
-/

public section

open AddSubgroup

namespace IsAddPGroup

variable {p : ℕ} {G : Type*} [AddCommGroup G]

/-- In a `p`-group, a subgroup meeting the `p`-torsion trivially is zero. Here `p` need not be
prime. -/
theorem eq_bot_of_disjoint_torsionBy (hG : IsAddPGroup p G) {H : AddSubgroup G}
    (h : Disjoint H G[p]) : H = ⊥ := by
  -- Injectivity out of the `p`-group `H` is detected on the elements killed by `p`, and those
  -- lie in `H ⊓ G[p] = 0`. So the zero map on `H` is injective, and `H` is trivial.
  have hinj := (hG.to_addSubgroup H).injective_of_eq_zero_of_nsmul_eq_zero_of_map_eq_zero
    (0 : H →+ H) fun z hz _ ↦ Subtype.ext <| (mem_bot.1 <| h.le_bot
      ⟨z.property, torsionBy.nsmul_iff.2 (by simpa using congrArg Subtype.val hz)⟩).trans
        (ZeroMemClass.coe_zero H).symm
  refine eq_bot_iff.2 fun x hx ↦ mem_bot.2 ?_
  simpa using congrArg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := 0) (by simp))

/-- A finite `p`-group with at most `p` elements killed by `p` is cyclic. This is the additive
form of `IsPGroup.isCyclic_of_card_ker_powMonoidHom_le`. -/
theorem isAddCyclic_of_natCard_torsionBy_le [Fact p.Prime] [Finite G] (hG : IsAddPGroup p G)
    (h : Nat.card G[p] ≤ p) : IsAddCyclic G := by
  -- `IsAddPGroup p G` is by definition `IsPGroup p (Multiplicative G)`, and there `G[p]` is the
  -- kernel of the `p`-th power map.
  have hG' : IsPGroup p (Multiplicative G) := hG
  refine isCyclic_multiplicative_iff.1 (hG'.isCyclic_of_card_ker_powMonoidHom_le ?_)
  refine (Nat.card_congr (Multiplicative.toAdd.subtypeEquiv fun x ↦ ?_)).trans_le h
  rw [MonoidHom.mem_ker, powMonoidHom_apply, torsionBy.nsmul_iff, ← toAdd_pow, ← toAdd_one,
    Multiplicative.toAdd.apply_eq_iff_eq]

/-- **The number of elements killed by `p` and the number of generators.** In a finite abelian
`p`-group `G`, the subgroup `G[p]` has `p ^ d` elements, where `d` is the least number of generators
of `G`: it has as many elements as `G ⧸ pG`. -/
theorem natCard_torsionBy_eq_pow_rank [Finite G] (hp : p.Prime) (hG : IsAddPGroup p G) :
    Nat.card G[p] = p ^ AddGroup.rank G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (ModN G p) := Finite.of_surjective _ (ModN.mkQ_surjective p)
  calc Nat.card G[p]
      = Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) p).range) := by
        rw [← TauCeti.ker_nsmulAddMonoidHom_eq_torsionBy, ← AddSubgroup.index_range,
          AddSubgroup.index]
    _ = Nat.card (ModN G p) := (Nat.card_congr (ModN.quotientRangeNSMulAddEquiv G p).toEquiv).symm
    _ = p ^ AddGroup.rank G := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hG.rank_eq_finrank_modN hp]

/-- The subgroups killed by powers of `p` exhaust an abelian `p`-group. -/
theorem iSup_torsionBy_pow_eq_top (hG : IsAddPGroup p G) :
    ⨆ n : ℕ, AddSubgroup.torsionBy G ((p : ℤ) ^ n) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨n, hn⟩ := hG x
  apply AddSubgroup.mem_iSup_of_mem n
  rwa [← Int.natCast_pow, AddSubgroup.torsionBy.nsmul_iff]

end IsAddPGroup
