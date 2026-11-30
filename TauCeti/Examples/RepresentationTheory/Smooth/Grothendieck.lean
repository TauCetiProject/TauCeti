/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.NumberTheory.Padics.QuotientTower
public import TauCeti.RepresentationTheory.Smooth.Grothendieck
public import TauCeti.RepresentationTheory.Smooth.Induction

/-!
# Examples for the Grothendieck abelian category of smooth representations

We exercise the Grothendieck abelian structure on `SmoothRep A G` established in
`TauCeti.RepresentationTheory.Smooth.Grothendieck` and its companion modules:

* For every carrier universe `w`, `SmoothRep.{w} A G` satisfies `AB5OfSize.{w, w}` (filtered
  colimits with objects and morphisms in universe `w` are exact) and `AB4OfSize.{w}` (coproducts
  indexed by types in universe `w` are exact). Whenever `A` and `G` are `w`-small,
  `IsGrothendieckAbelian.{w} (SmoothRep.{w} A G)` gives `EnoughInjectives` and `HasExt.{w}`, while
  `HasDerivedCategory.standard` comes from the abelian structure `Abelian (SmoothRep A G)`.
* For a locally profinite group `G` and `w`-small `A` and `G`, the coproduct
  `∐ U, SmoothRep.cosetRep.{w} A U` over compact open subgroups is a separator of
  `SmoothRep.{w} A G`, and whenever `G` is `w`-small (independently of the universe of `A`),
  restriction `SmoothRep.resFunctor.{w} A (U : Subgroup G).subtype continuous_subtypeVal` to any
  open subgroup preserves injective objects.
* For `G = ℤ_p` (written multiplicatively) over `ℤ` (and even over `ULift.{1} ℤ`),
  `SmoothRep.{0} _ (Multiplicative ℤ_[p])` is Grothendieck abelian with enough injectives,
  `Type 0` `Ext` groups, a `w = 0` compact-open separator, `cosetHomEquiv`, and
  injective-preserving restriction to `ker (ℤ_p → ℤ_p ⧸ p ℤ_p)`.
-/

public section

open CategoryTheory Limits Representation

universe w u v

namespace TauCeti.Examples.SmoothRepGrothendieck

section General

variable (A : Type u) [CommRing A] (G : Type v) [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- Smooth representations satisfy AB5 (for filtered diagrams with objects and morphisms in universe
`w`) and AB4 (for coproducts indexed by types in universe `w`) in every carrier universe `w`. -/
example : AB5OfSize.{w, w} (SmoothRep.{w} A G) := inferInstance
example : AB4OfSize.{w} (SmoothRep.{w} A G) := inferInstance

/-- Smooth representations form a Grothendieck abelian category with enough injectives and
`(max u v)`-small `Ext` groups. -/
example : IsGrothendieckAbelian.{max u v} (SmoothRep.{max u v} A G) := inferInstance
example : EnoughInjectives (SmoothRep.{max u v} A G) := inferInstance
example : HasExt.{max u v} (SmoothRep.{max u v} A G) := inferInstance

/-- The standard derived category exists for `SmoothRep.{max u v} A G` from its abelian
structure. -/
noncomputable example : HasDerivedCategory (SmoothRep.{max u v} A G) :=
  HasDerivedCategory.standard _

/-- For locally profinite `G` and `w`-small `A` and `G`, the coproduct of `cosetRep.{w} A U` over
compact open subgroups is a separator of `SmoothRep.{w} A G`. -/
example [Small.{w} A] [Small.{w} G] [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] :
    IsSeparator (C := SmoothRep.{w} A G)
      (∐ fun U : {U : OpenSubgroup G // IsCompact (U : Set G)} ↦ SmoothRep.cosetRep.{w} A U.val) :=
  SmoothRep.isSeparator_coproduct_compactOpen A G

/-- When `G` is `w`-small (independently of the universe of `A`), restriction to an open subgroup
`U ≤ G` preserves injective smooth representations. -/
example [Small.{w} G] (U : OpenSubgroup G) :
    (SmoothRep.resFunctor.{w} A (U : Subgroup G).subtype
      continuous_subtypeVal).PreservesInjectiveObjects :=
  inferInstance

/-- Morphisms `cosetRep.{w} A U ⟶ V` are `A`-linearly equivalent to the `U`-invariants `V^U`
whenever `A` and `G` are `w`-small. -/
noncomputable example [Small.{w} A] [Small.{w} G] (U : OpenSubgroup G)
    (V : SmoothRep.{w} A G) :
    (SmoothRep.cosetRep.{w} A U ⟶ V) ≃ₗ[A]
      Representation.invariants (V.obj.ρ.comp (U : Subgroup G).subtype) :=
  SmoothRep.cosetHomEquiv U V

end General

section PadicGroup

variable (p : ℕ) [Fact p.Prime]

/-- Smooth `ℤ`-representations of `ℤ_p` form a Grothendieck abelian category in universe `0`. -/
example : IsGrothendieckAbelian.{0} (SmoothRep.{0} ℤ (Multiplicative ℤ_[p])) := inferInstance

/-- Smooth `ℤ`-representations of `ℤ_p` have enough injectives and `Type 0` `Ext` groups. -/
example : EnoughInjectives (SmoothRep.{0} ℤ (Multiplicative ℤ_[p])) := inferInstance
example : HasExt.{0} (SmoothRep.{0} ℤ (Multiplicative ℤ_[p])) := inferInstance

/-- Even over `ULift.{1} ℤ`, smooth representations of `ℤ_p` in universe `0` have
`IsGrothendieckAbelian`, an open-subgroup separator, and injective-preserving open-subgroup
restriction. -/
example : IsGrothendieckAbelian.{0} (SmoothRep.{0} (ULift.{1} ℤ) (Multiplicative ℤ_[p])) :=
  inferInstance
example :
    IsSeparator (C := SmoothRep.{0} (ULift.{1} ℤ) (Multiplicative ℤ_[p]))
      (∐ fun U : OpenSubgroup (Multiplicative ℤ_[p]) ↦
        SmoothRep.cosetRep.{0} (ULift.{1} ℤ) U) :=
  SmoothRep.isSeparator_coproduct_openSubgroup (ULift.{1} ℤ) (Multiplicative ℤ_[p])
example :
    (SmoothRep.resFunctor.{0} (ULift.{1} ℤ)
      ((FiniteQuotientTower.padicTower p).ker 1).toSubgroup.subtype
      continuous_subtypeVal).PreservesInjectiveObjects :=
  inferInstance

/-- Restriction of smooth `ℤ`-representations of `ℤ_p` to the open congruence subgroup `p ℤ_p`
preserves injective objects. -/
example :
    (SmoothRep.resFunctor.{0} ℤ
      ((FiniteQuotientTower.padicTower p).ker 1).toSubgroup.subtype
      continuous_subtypeVal).PreservesInjectiveObjects :=
  SmoothRep.preservesInjectiveObjects_resFunctor_openSubgroup ℤ
    ((FiniteQuotientTower.padicTower p).ker 1).toOpenSubgroup

end PadicGroup

end TauCeti.Examples.SmoothRepGrothendieck
