/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Basic
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# The Weyl quotient of the preimage of a Tits system

Let `(B, N)` be a Tits system in a group `G` with Weyl group `W = N / (B ∩ N)`, and let
`f : H →* G` be a group homomorphism. The preimages `f⁻¹(B)` and `f⁻¹(N)` are the candidates for a
Tits system on `H`. Before such a system exists, its Weyl group is already determined:
`f⁻¹(B) ∩ f⁻¹(N)` is normal in `f⁻¹(N)`, and `f` induces an injective homomorphism

```text
f⁻¹(N) / (f⁻¹(B) ∩ f⁻¹(N)) →* W,
```

whose range consists of the elements of `W` with a representative in the range of `f`. A set of
simple reflections for `H` can therefore be chosen in `W`.

The main case is the inclusion `P.subtype` of a subgroup `P` of `G`, where the preimages are
`T.subgroupB.subgroupOf P` and `T.subgroupN.subgroupOf P`, that is, `B ∩ P` and `N ∩ P`: this is
how the standard parabolic subgroups and the groups of fixed points of an endomorphism of `G`
inherit their Tits systems. Pulling a Tits system back along a homomorphism `f` with
`G = f(H) (B ∩ N)` (`TauCeti.TitsSystem.comap`) is the other case.

## Main declarations

* `TauCeti.TitsSystem.normal_comap_subgroupOf_comap`: `f⁻¹(B) ∩ f⁻¹(N)` is normal in `f⁻¹(N)`.
* `TauCeti.TitsSystem.comapWeylGroupHom`: the homomorphism `f⁻¹(N) / (f⁻¹(B) ∩ f⁻¹(N)) →* W`.
* `TauCeti.TitsSystem.comapWeylGroupHom_injective` and
  `TauCeti.TitsSystem.mem_range_comapWeylGroupHom_iff`: it is injective, and its range consists of
  the classes of the elements of `N` in the range of `f`.
* `TauCeti.TitsSystem.closure_preimage_comapWeylGroupHom`: the preimage of a set generating its
  range generates the Weyl quotient of the preimage.
-/

public section

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G) {H : Type*} [Group H] (f : H →* G)

/-- For a homomorphism `f`, the subgroup `f⁻¹(B) ∩ f⁻¹(N)` of `f⁻¹(N)` is the preimage of `B ∩ N`
under the homomorphism `f⁻¹(N) →* N` induced by `f`. -/
theorem comap_subgroupOf_comap_eq_comap :
    (T.subgroupB.comap f).subgroupOf (T.subgroupN.comap f) =
      T.intersection.comap (f.subgroupComap T.subgroupN) := by
  ext n
  exact Iff.rfl

/-- For a homomorphism `f`, the subgroup `f⁻¹(B) ∩ f⁻¹(N)` is normal in `f⁻¹(N)`. -/
instance normal_comap_subgroupOf_comap :
    ((T.subgroupB.comap f).subgroupOf (T.subgroupN.comap f)).Normal := by
  rw [T.comap_subgroupOf_comap_eq_comap f]
  exact Subgroup.Normal.comap inferInstance _

/-- The homomorphism `f⁻¹(N) / (f⁻¹(B) ∩ f⁻¹(N)) →* N / (B ∩ N)` to the Weyl group induced by a
homomorphism `f` into a group with a Tits system `(B, N)`. For the inclusion of a subgroup `P`,
this is the homomorphism `(N ∩ P) / (B ∩ N ∩ P) →* N / (B ∩ N)`. -/
def comapWeylGroupHom :
    T.subgroupN.comap f ⧸ (T.subgroupB.comap f).subgroupOf (T.subgroupN.comap f) →*
      T.WeylGroup :=
  QuotientGroup.map _ _ (f.subgroupComap T.subgroupN)
    (T.comap_subgroupOf_comap_eq_comap f).le

/-- The homomorphism of Weyl quotients induced by `f` sends the class of an element `n` of
`f⁻¹(N)` to the class of `f n` in the Weyl group. -/
@[simp]
theorem comapWeylGroupHom_mk (n : T.subgroupN.comap f) :
    T.comapWeylGroupHom f (QuotientGroup.mk n) =
      QuotientGroup.mk (f.subgroupComap T.subgroupN n) :=
  QuotientGroup.map_mk ..

/-- The homomorphism of Weyl quotients induced by a homomorphism is injective. -/
theorem comapWeylGroupHom_injective : Function.Injective (T.comapWeylGroupHom f) :=
  (QuotientGroup.map_injective_iff _ _ _ _).mpr
    (T.comap_subgroupOf_comap_eq_comap f).ge

/-- An element of the Weyl group comes from the Weyl quotient of the preimage under `f` exactly
when it has a representative in the range of `f`. -/
theorem mem_range_comapWeylGroupHom_iff {w : T.WeylGroup} :
    w ∈ (T.comapWeylGroupHom f).range ↔
      ∃ n : T.subgroupN, (n : G) ∈ f.range ∧ QuotientGroup.mk n = w := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨f.subgroupComap T.subgroupN n, ⟨n, rfl⟩, (T.comapWeylGroupHom_mk f n).symm⟩
  · rintro ⟨n, ⟨x, hx⟩, rfl⟩
    exact ⟨QuotientGroup.mk ⟨x, Subgroup.mem_comap.mpr (hx ▸ n.property)⟩,
      (T.comapWeylGroupHom_mk f _).trans (congrArg _ (Subtype.ext hx))⟩

/-- If a set `R` of Weyl elements generates the range of the homomorphism of Weyl quotients induced
by `f`, then the classes that this homomorphism maps into `R` generate the Weyl quotient of the
preimage under `f`. -/
theorem closure_preimage_comapWeylGroupHom {R : Set T.WeylGroup}
    (hR : Subgroup.closure R = (T.comapWeylGroupHom f).range) :
    Subgroup.closure (T.comapWeylGroupHom f ⁻¹' R) = ⊤ := by
  rw [MonoidHom.closure_preimage_eq_of_injective _ (T.comapWeylGroupHom_injective f)
    ((Subgroup.closure_le _).mp hR.le), hR, MonoidHom.comap_range_self]

end TauCeti.TitsSystem
