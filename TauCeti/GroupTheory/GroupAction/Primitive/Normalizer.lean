/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.GroupTheory.AlmostSimple
import Mathlib.GroupTheory.Coset.Card
import TauCeti.GroupTheory.GroupAction.Primitive.Basic
import TauCeti.GroupTheory.GroupAction.Regular.Basic
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# The normalizer of a primitive group

Let a group `G` act on `Ω`, and let `T` be a subgroup of `G` that acts primitively and not freely
on `Ω`, such that `T` and its centralizer act faithfully; for instance a primitive subgroup of
`Equiv.Perm Ω` that is not semiregular. The centralizer of `T` is then trivial
(`Subgroup.centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul`), so conjugation embeds the
normalizer `N` of `T` in the automorphism group of `T`, and `Nat.card N` divides
`Nat.card (MulAut T)`, with no finiteness hypothesis. Every subgroup of `G` in which `T` is normal
lies in `N`, by Mathlib's `Subgroup.le_normalizer_of_normal_subgroupOf`. If `T` is moreover a
simple group, then every subgroup `H` of `G` with `T ≤ H ≤ N` is almost simple, and its socle is
the copy of `T` in `H`. Such a `T` is not commutative, since a commutative group acting faithfully
and transitively acts freely.

The embedding of `N` in `MulAut T` need not be surjective: the simple group of order `168` acting
on the seven points of the Fano plane is its own normalizer in the symmetric group, while its
automorphism group has order `336`. Without the hypothesis that `T` does not act freely, the
cyclic group of order `5` acting on itself is primitive and is its own centralizer.

## Main results

* `Subgroup.normalizerMonoidHom_injective_of_isPreprimitive`: conjugation embeds the normalizer of
  `T` in `MulAut T`.
* `Subgroup.natCard_normalizer_dvd_natCard_mulAut`: the order of the normalizer of `T` divides
  the order of `MulAut T`.
* `Subgroup.isAlmostSimple_of_le_normalizer`, `Subgroup.socle_eq_of_le_normalizer`: for a simple
  `T`, a subgroup between `T` and its normalizer is almost simple with socle `T`.
-/

public section

open MulAction

namespace Subgroup

variable {G Ω : Type*} [Group G] [MulAction G Ω] (T : Subgroup G) [FaithfulSMul T Ω]
  [FaithfulSMul (centralizer (T : Set G)) Ω] [IsPreprimitive T Ω]

/-- **Conjugation embeds the normalizer of a primitive group in its automorphism group.** Let `T`
be a subgroup that acts primitively and not freely, such that `T` and its centralizer act
faithfully. Then `Subgroup.normalizerMonoidHom T` is injective. When the whole group acts
faithfully, so does every subgroup. -/
theorem normalizerMonoidHom_injective_of_isPreprimitive (hT : ¬IsCancelSMul T Ω) :
    Function.Injective T.normalizerMonoidHom := by
  rw [← MonoidHom.ker_eq_bot_iff, normalizerMonoidHom_ker,
    centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul T hT, bot_subgroupOf]

/-- Let `T` be a subgroup that acts primitively and not freely, such that `T` and its
centralizer act faithfully. Then the order of the normalizer of `T` divides the order of the
automorphism group of `T`. No finiteness is assumed. When the whole group acts faithfully, so does
every subgroup. -/
theorem natCard_normalizer_dvd_natCard_mulAut (hT : ¬IsCancelSMul T Ω) :
    Nat.card (normalizer (T : Set G)) ∣ Nat.card (MulAut T) :=
  card_dvd_of_injective _ (normalizerMonoidHom_injective_of_isPreprimitive T hT)

/-- In a subgroup `H` containing a subgroup `T` that acts primitively and not freely, such that
`T` and its centralizer act faithfully, the copy of `T` has trivial centralizer. -/
private theorem centralizer_subgroupOf_eq_bot (hT : ¬IsCancelSMul T Ω) {H : Subgroup G}
    (hTH : T ≤ H) : centralizer (T.subgroupOf H : Set H) = ⊥ := by
  rw [centralizer_subgroupOf_of_le hTH,
    centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul T hT, bot_subgroupOf]

/-- **Overgroups of a simple primitive group in its normalizer are almost simple.** Let `T` be a
simple subgroup that acts primitively and not freely, such that `T` and its centralizer act
faithfully. Then every subgroup `H` with `T ≤ H ≤ normalizer T` is almost simple. When the whole
group acts faithfully, so does every subgroup. -/
theorem isAlmostSimple_of_le_normalizer [IsSimpleGroup T] (hT : ¬IsCancelSMul T Ω)
    {H : Subgroup G} (hTH : T ≤ H) (hHN : H ≤ normalizer (T : Set G)) :
    TauCeti.IsAlmostSimple H :=
  -- `T` is not commutative: a commutative group acting faithfully and transitively acts freely.
  TauCeti.isAlmostSimple_def.2 ⟨T.subgroupOf H, (normal_subgroupOf_iff_le_normalizer hTH).2 hHN,
    (subgroupOfEquivOfLe hTH).isSimpleGroup_congr.2 ‹_›,
    fun h ↦ have := (subgroupOfEquivOfLe hTH).isMulCommutative.1 h
      hT isCancelSMul_of_isMulCommutative,
    centralizer_subgroupOf_eq_bot T hT hTH⟩

/-- Let `T` be a simple subgroup that acts primitively and not freely, such that `T` and its
centralizer act faithfully. Then the socle of a subgroup `H` with `T ≤ H ≤ normalizer T` is the
copy of `T` in `H`. When the whole group acts faithfully, so does every subgroup. -/
theorem socle_eq_of_le_normalizer [IsSimpleGroup T] (hT : ¬IsCancelSMul T Ω) {H : Subgroup G}
    (hTH : T ≤ H) (hHN : H ≤ normalizer (T : Set G)) : socle H = T.subgroupOf H :=
  have := (normal_subgroupOf_iff_le_normalizer hTH).2 hHN
  have := (subgroupOfEquivOfLe hTH).isSimpleGroup_congr.2 ‹IsSimpleGroup T›
  socle_eq_of_centralizer_eq_bot (centralizer_subgroupOf_eq_bot T hT hTH)

end Subgroup
