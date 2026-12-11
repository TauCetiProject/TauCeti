/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Basic

/-!
# The Weyl quotient of a subgroup of a group with a Tits system

Let `(B, N)` be a Tits system in a group `G` with Weyl group `W = N / (B ∩ N)`, and let `P` be a
subgroup of `G`. The subgroups `B ∩ P` and `N ∩ P` of `P` are the candidates for a Tits system on
`P`: this is how the standard parabolic subgroups and the groups of fixed points of an
endomorphism of `G` inherit their Tits systems. Before such a system exists, its Weyl group is
already determined: `B ∩ N ∩ P` is normal in `N ∩ P`, and the inclusion of `N ∩ P` in `N` induces
an injective homomorphism

```text
(N ∩ P) / (B ∩ N ∩ P) →* W,
```

whose range consists of the elements of `W` with a representative in `P`. A set of simple
reflections for `P` can therefore be chosen in `W`.

## Main declarations

* `TauCeti.TitsSystem.normal_subgroupOf_subgroupOf`: `B ∩ N ∩ P` is normal in `N ∩ P`.
* `TauCeti.TitsSystem.subgroupWeylHom`: the homomorphism `(N ∩ P) / (B ∩ N ∩ P) →* W`.
* `TauCeti.TitsSystem.subgroupWeylHom_injective` and
  `TauCeti.TitsSystem.mem_range_subgroupWeylHom_iff`: it is injective, and its range consists of
  the classes of the elements of `N ∩ P`.
-/

public section

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G) (P : Subgroup G)

/-- For a subgroup `P`, the subgroup `B ∩ N ∩ P` of `N ∩ P` is the preimage of `B ∩ N` under the
inclusion of `N ∩ P` in `N`. -/
theorem subgroupOf_subgroupOf_eq_comap :
    (T.subgroupB.subgroupOf P).subgroupOf (T.subgroupN.subgroupOf P) =
      T.intersection.comap (P.subtype.subgroupComap T.subgroupN) := by
  ext n
  exact Iff.rfl

/-- For a subgroup `P`, the subgroup `B ∩ N ∩ P` is normal in `N ∩ P`. -/
instance normal_subgroupOf_subgroupOf :
    ((T.subgroupB.subgroupOf P).subgroupOf (T.subgroupN.subgroupOf P)).Normal := by
  rw [T.subgroupOf_subgroupOf_eq_comap P]
  exact Subgroup.Normal.comap inferInstance _

/-- The homomorphism `(N ∩ P) / (B ∩ N ∩ P) →* N / (B ∩ N)` from the Weyl quotient of a subgroup
`P` to the Weyl group, induced by the inclusion of `N ∩ P` in `N`. -/
def subgroupWeylHom :
    T.subgroupN.subgroupOf P ⧸ (T.subgroupB.subgroupOf P).subgroupOf (T.subgroupN.subgroupOf P) →*
      T.WeylGroup :=
  QuotientGroup.map _ _ (P.subtype.subgroupComap T.subgroupN)
    (T.subgroupOf_subgroupOf_eq_comap P).le

/-- The homomorphism from the Weyl quotient of a subgroup sends the class of an element of
`N ∩ P` to its class in the Weyl group. -/
@[simp]
theorem subgroupWeylHom_mk (n : T.subgroupN.subgroupOf P) :
    T.subgroupWeylHom P (QuotientGroup.mk n) =
      QuotientGroup.mk (P.subtype.subgroupComap T.subgroupN n) :=
  QuotientGroup.map_mk ..

/-- The homomorphism from the Weyl quotient of a subgroup to the Weyl group is injective. -/
theorem subgroupWeylHom_injective : Function.Injective (T.subgroupWeylHom P) :=
  (QuotientGroup.map_injective_iff _ _ _ _).mpr (T.subgroupOf_subgroupOf_eq_comap P).ge

/-- An element of the Weyl group comes from the Weyl quotient of a subgroup `P` exactly when it
has a representative in `P`. -/
theorem mem_range_subgroupWeylHom_iff {w : T.WeylGroup} :
    w ∈ (T.subgroupWeylHom P).range ↔
      ∃ n : T.subgroupN, (n : G) ∈ P ∧ QuotientGroup.mk n = w := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨P.subtype.subgroupComap T.subgroupN n, n.val.property, (T.subgroupWeylHom_mk P n).symm⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨QuotientGroup.mk ⟨⟨n, hn⟩, n.property⟩, T.subgroupWeylHom_mk P _⟩

end TauCeti.TitsSystem
