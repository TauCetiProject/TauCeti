/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import TauCeti.Algebra.Module.Torsion.Subgroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Group.Exponent
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Data.Nat.GCD
import TauCeti.GroupTheory.PGroup.Basic

/-!
# Torsion subgroups of abelian `p`-groups

In an abelian `p`-group `G`, every torsion subgroup `G[q]` with `q ≠ 0` lies in `G[p ^ q]`: the
part of `q` prime to `p` acts invertibly on `p`-primary elements. So finiteness of `G[p]` makes
every `G[q]` with `q ≠ 0` finite. The subgroup `G[p]` also detects triviality: a subgroup of `G`
meeting `G[p]` only in zero is zero. For a finite `p`-group, the order of `G` is at most
`#G[p] ^ k` where `p ^ k` is the exponent, so a finite `p`-group with at most `p` elements
killed by `p` is cyclic.

## Main results

* `IsAddPGroup.torsionBy_le_torsionBy_pow`: `G[q] ≤ G[p ^ q]` for `q ≠ 0`.
* `IsAddPGroup.finite_torsionBy`: finite `G[p]` gives finite `G[q]` for every `q ≠ 0`.
* `IsAddPGroup.eq_bot_of_disjoint_torsionBy`: a subgroup meeting `G[p]` trivially is zero.
* `IsAddPGroup.isAddCyclic_of_natCard_torsionBy_le`: a finite `p`-group with at most `p`
  elements killed by `p` is cyclic.
-/

public section

open AddSubgroup

namespace IsAddPGroup

variable {p : ℕ} {G : Type*} [AddCommGroup G]

/-- In a `p`-group, an element killed by `q ≠ 0` is killed by `p ^ q`. Here `p` need not be
prime. -/
theorem torsionBy_le_torsionBy_pow (hG : IsAddPGroup p G) {q : ℕ} (hq : q ≠ 0) :
    G[q] ≤ G[(p ^ q : ℕ)] := by
  -- Write `q = a * c` with `a ∣ p ^ q` and `c` prime to `p`.
  obtain ⟨a, c, hac, ⟨b, hb⟩, hc⟩ := Nat.exists_eq_mul_dvd_pow_coprime hq p
  intro x hx
  exact torsionBy.nsmul_iff.2 <|
    TauCeti.AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent hc.symm
      (by rw [hb, mul_right_comm, mul_nsmul, ← hac, torsionBy.nsmul_iff.1 hx, smul_zero])
      (AddCommMonoid.mem_primaryComponent.2 (hG x))

/-- A `p`-group with finite `p`-torsion has finite `q`-torsion for every `q ≠ 0`. Here `p` need
not be prime. -/
theorem finite_torsionBy (hG : IsAddPGroup p G) [Finite G[p]] {q : ℕ} (hq : q ≠ 0) :
    Finite G[q] :=
  haveI := finite_torsionBy_pow (A := G) (p := p) q
  Finite.of_injective _ (inclusion_injective (hG.torsionBy_le_torsionBy_pow hq))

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

/-- A finite `p`-group with at most `p` elements killed by `p` is cyclic. -/
theorem isAddCyclic_of_natCard_torsionBy_le [Fact p.Prime] [Finite G] (hG : IsAddPGroup p G)
    (h : Nat.card G[p] ≤ p) : IsAddCyclic G := by
  -- The order is at most `#G[p] ^ k ≤ p ^ k`, where `p ^ k` is the exponent.
  obtain ⟨k, hk⟩ := hG.exists_exponent_eq_pow
  have htop : G[(p ^ k : ℕ)] = ⊤ := TauCeti.torsionBy_eq_top_of_forall_nsmul_eq_zero
    fun x ↦ hk ▸ AddMonoid.exponent_nsmul_eq_zero x
  have hcard : Nat.card G ≤ AddMonoid.exponent G := by
    calc Nat.card G = Nat.card G[(p ^ k : ℕ)] := by rw [htop, AddSubgroup.card_top]
      _ ≤ Nat.card G[p] ^ k := natCard_torsionBy_pow_le p k
      _ ≤ AddMonoid.exponent G := hk ▸ Nat.pow_le_pow_left h k
  exact IsAddCyclic.of_exponent_eq_card
    (le_antisymm (Nat.le_of_dvd Nat.card_pos AddGroup.exponent_dvd_nat_card) hcard)

end IsAddPGroup
