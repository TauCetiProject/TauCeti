/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Descent, prestacks and stacks for fibred categories

Let `p : 𝒳 ⥤ 𝒮` be a fibred functor. A cleavage `L` of `p` gives the pseudofunctor
`L.pseudofunctor : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat` of fibres and pullback functors, and descent data
for `p` along a family `f i : X i ⟶ S` are Mathlib's `Pseudofunctor.DescentData` of
`L.pseudofunctor`: objects `ξ i` of the fibres over `X i` with gluing morphisms between their
pullbacks to any `Y` mapping to two of the `X i` over `S`
([Stacks, Tag 02ZC](https://stacks.math.columbia.edu/tag/02ZC)). When the relevant fibre products
exist, Mathlib's `Pseudofunctor.DescentData'.descentDataEquivalence` identifies them with the
description by isomorphisms `pr₀^* ξ i ⟶ pr₁^* ξ j` on overlaps satisfying the cocycle condition.

These descent data do not depend on the cleavage: the comparison strong transformation
`Cleavage.pseudofunctorStrongTrans` between the pseudofunctors of two cleavages has identity
components, so it induces an equivalence of descent categories
(`Functor.Cleavage.isEquivalence_mapDescentData_pseudofunctorStrongTrans`), compatible with the
functors from the fibre over `S`. Hence the prestack and stack conditions do not depend on the
cleavage either (`Functor.Cleavage.isPrestack_pseudofunctor_iff`,
`Functor.Cleavage.isStack_pseudofunctor_iff`), and this defines prestacks and stacks among fibred
categories (`Functor.IsPrestack`, `Functor.IsStack`;
[Stacks, Tag 026F](https://stacks.math.columbia.edu/tag/026F)). By Mathlib's definitions, `p` is
a prestack (resp. stack) for `J` when, for every covering sieve, the functor from a fibre to the
descent category of the sieve is fully faithful (resp. an equivalence).

A cartesian functor between fibred categories whose functors on fibres are equivalences preserves
and reflects these conditions
(`BasedFunctor.isPrestack_iff_of_isEquivalence_fiberFunctor`,
`BasedFunctor.isStack_iff_of_isEquivalence_fiberFunctor`).

The descent data, prestacks and stacks are Mathlib's `Pseudofunctor.DescentData`,
`Pseudofunctor.IsPrestack` and `Pseudofunctor.IsStack`, by Joël Riou and Christian Merten.

## References

* [Stacks Project, Section 02ZC](https://stacks.math.columbia.edu/tag/02ZC)
* [Stacks Project, Section 026F](https://stacks.math.columbia.edu/tag/026F)
-/

public section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Opposite Pseudofunctor

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] (p : 𝒳 ⥤ 𝒮)
  [p.IsFibered]

namespace Cleavage

variable {p} (L L' : p.Cleavage)

/-- Descent data for the pseudofunctors of two cleavages are equivalent. -/
instance isEquivalence_mapDescentData_pseudofunctorStrongTrans {ι : Type w} {S : 𝒮} {X : ι → 𝒮}
    (f : ∀ i, X i ⟶ S) : ((L.pseudofunctorStrongTrans L').mapDescentData f).IsEquivalence :=
  StrongTrans.isEquivalence_mapDescentData _ f fun _ ↦ inferInstance

/-- The pseudofunctor of one cleavage is a prestack iff that of another is. -/
lemma isPrestack_pseudofunctor_iff (J : GrothendieckTopology 𝒮) :
    L.pseudofunctor.IsPrestack J ↔ L'.pseudofunctor.IsPrestack J :=
  isPrestack_iff_of_isEquivalence (L.pseudofunctorStrongTrans L') fun _ ↦ inferInstance

/-- The pseudofunctor of one cleavage is a stack iff that of another is. -/
lemma isStack_pseudofunctor_iff (J : GrothendieckTopology 𝒮) :
    L.pseudofunctor.IsStack J ↔ L'.pseudofunctor.IsStack J :=
  isStack_iff_of_isEquivalence (L.pseudofunctorStrongTrans L') fun _ ↦ inferInstance

end Cleavage

variable (J : GrothendieckTopology 𝒮)

/-- A fibred functor `p` is a prestack for `J` if the pseudofunctor of one (equivalently, any,
by `Cleavage.isPrestack_iff`) cleavage of `p` is a prestack: morphisms descend along
`J`-coverings. -/
class IsPrestack : Prop where
  isPrestack_pseudofunctor : (IsPreFibered.cleavage p).pseudofunctor.IsPrestack J

/-- A fibred functor `p` is a stack for `J` if the pseudofunctor of one (equivalently, any, by
`Cleavage.isStack_iff`) cleavage of `p` is a stack: morphisms and objects descend along
`J`-coverings. -/
class IsStack : Prop where
  isStack_pseudofunctor : (IsPreFibered.cleavage p).pseudofunctor.IsStack J

variable {p J}

/-- `p` is a prestack iff the pseudofunctor of a given cleavage is. -/
lemma Cleavage.isPrestack_iff (L : p.Cleavage) :
    p.IsPrestack J ↔ L.pseudofunctor.IsPrestack J :=
  ⟨fun h ↦ (isPrestack_pseudofunctor_iff _ L J).1 h.isPrestack_pseudofunctor,
    fun h ↦ ⟨(isPrestack_pseudofunctor_iff _ L J).2 h⟩⟩

/-- `p` is a stack iff the pseudofunctor of a given cleavage is. -/
lemma Cleavage.isStack_iff (L : p.Cleavage) :
    p.IsStack J ↔ L.pseudofunctor.IsStack J :=
  ⟨fun h ↦ (isStack_pseudofunctor_iff _ L J).1 h.isStack_pseudofunctor,
    fun h ↦ ⟨(isStack_pseudofunctor_iff _ L J).2 h⟩⟩

instance (L : p.Cleavage) [p.IsPrestack J] : L.pseudofunctor.IsPrestack J :=
  L.isPrestack_iff.1 inferInstance

instance (L : p.Cleavage) [p.IsStack J] : L.pseudofunctor.IsStack J :=
  L.isStack_iff.1 inferInstance

/-- A stack is a prestack. -/
instance [p.IsStack J] : p.IsPrestack J :=
  (IsPreFibered.cleavage p).isPrestack_iff.2 inferInstance

end CategoryTheory.Functor

namespace CategoryTheory.BasedFunctor

open Opposite Pseudofunctor CategoryTheory.Functor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 𝒴 : BasedCategory.{v₂, u₂} 𝒮}
  [𝒳.p.IsFibered] [𝒴.p.IsFibered] (F : 𝒳 ⥤ᵇ 𝒴) [F.IsCartesian] (J : GrothendieckTopology 𝒮)

/-- When the functors on fibres of a cartesian functor are equivalences, so are the components of
the induced strong transformation between the pseudofunctors of cleavages. -/
lemma isEquivalence_pseudofunctorStrongTrans_app (L : 𝒳.p.Cleavage) (L' : 𝒴.p.Cleavage)
    (h : ∀ S, (F.fiberFunctor S).IsEquivalence) (U : 𝒮) :
    ((F.pseudofunctorStrongTrans L L').app (.mk (op U))).toFunctor.IsEquivalence := by
  rw [pseudofunctorStrongTrans_app, Functor.toCatHom_toFunctor]
  exact h U

/-- A cartesian functor whose functors on fibres are equivalences preserves and reflects the
prestack condition. -/
lemma isPrestack_iff_of_isEquivalence_fiberFunctor (h : ∀ S, (F.fiberFunctor S).IsEquivalence) :
    𝒳.p.IsPrestack J ↔ 𝒴.p.IsPrestack J := by
  rw [(IsPreFibered.cleavage 𝒳.p).isPrestack_iff, (IsPreFibered.cleavage 𝒴.p).isPrestack_iff]
  exact isPrestack_iff_of_isEquivalence (F.pseudofunctorStrongTrans _ _)
    (isEquivalence_pseudofunctorStrongTrans_app F _ _ h)

/-- A cartesian functor whose functors on fibres are equivalences preserves and reflects the
stack condition. -/
lemma isStack_iff_of_isEquivalence_fiberFunctor (h : ∀ S, (F.fiberFunctor S).IsEquivalence) :
    𝒳.p.IsStack J ↔ 𝒴.p.IsStack J := by
  rw [(IsPreFibered.cleavage 𝒳.p).isStack_iff, (IsPreFibered.cleavage 𝒴.p).isStack_iff]
  exact isStack_iff_of_isEquivalence (F.pseudofunctorStrongTrans _ _)
    (isEquivalence_pseudofunctorStrongTrans_app F _ _ h)

end CategoryTheory.BasedFunctor
