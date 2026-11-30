/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.NumberTheory.Padics.QuotientTower
public import TauCeti.RepresentationTheory.Smooth.Grothendieck
public import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# Examples for the Grothendieck abelian category of smooth representations

We exercise the Grothendieck abelian structure on `SmoothRep A G` established in
`TauCeti.RepresentationTheory.Smooth.Grothendieck`:

* In full generality, `SmoothRep.{w} A G` satisfies `AB5OfSize.{w, w}` and `AB4OfSize.{w}`, and
  whenever `A` and `G` are `w`-small, `IsGrothendieckAbelian.{w} (SmoothRep.{w} A G)` supplies
  `EnoughInjectives`, `HasExt.{w}`, and the derived category.
* For a locally profinite group `G`, the coproduct `∐ U, A[G ⧸ U]` over compact open subgroups is
  a separator of `SmoothRep.{max u v} A G`, and restriction to any open subgroup preserves
  injective objects.
* For `G = ℤ_p` (written multiplicatively) over `ℤ`, `SmoothRep.{0} ℤ (Multiplicative ℤ_[p])` is
  Grothendieck abelian with enough injectives and `w = 0` `Ext` groups, and restriction to the
  open congruence subgroup `ker (ℤ_p → ℤ_p ⧸ p ℤ_p)` preserves injective smooth representations.
-/

public section

open CategoryTheory Limits Representation
open scoped MonoidAlgebra

universe w u v

namespace TauCeti.Examples.SmoothRepGrothendieck

section General

variable (A : Type u) [CommRing A] (G : Type v) [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- Smooth representations satisfy AB5 and AB4 in every universe `w`. -/
example : AB5OfSize.{w, w} (SmoothRep.{w} A G) := inferInstance
example : AB4OfSize.{w} (SmoothRep.{w} A G) := inferInstance

/-- Smooth representations form a Grothendieck abelian category with enough injectives and
`(max u v)`-small `Ext` groups. -/
example : IsGrothendieckAbelian.{max u v} (SmoothRep.{max u v} A G) := inferInstance
example : EnoughInjectives (SmoothRep.{max u v} A G) := inferInstance
example : HasExt.{max u v} (SmoothRep.{max u v} A G) := inferInstance

/-- The standard derived category exists for `SmoothRep.{max u v} A G`. -/
noncomputable example : HasDerivedCategory (SmoothRep.{max u v} A G) :=
  HasDerivedCategory.standard _

/-- For locally profinite `G`, the coproduct of `A[G ⧸ U]` over compact open subgroups is a
separator of `SmoothRep.{max u v} A G`. -/
example [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] :
    IsSeparator (C := SmoothRep.{max u v} A G)
      (∐ fun U : {U : OpenSubgroup G // IsCompact (U : Set G)} ↦
        SmoothRep.of (ofMulAction A G (G ⧸ (U.val : Subgroup G)))) :=
  SmoothRep.isSeparator_coproduct_compactOpen A G

/-- Restriction to an open subgroup `U ≤ G` preserves injective smooth representations. -/
example (U : OpenSubgroup G) :
    (SmoothRep.resFunctor.{max u v} A (U : Subgroup G)).PreservesInjectiveObjects :=
  inferInstance

/-- Morphisms `A[G ⧸ U] ⟶ V` are `A`-linearly equivalent to the `U`-invariants `V^U`. -/
noncomputable example (U : OpenSubgroup G) (V : SmoothRep.{max u v} A G) :
    (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))) ⟶ V) ≃ₗ[A]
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

/-- Restriction of smooth `ℤ`-representations of `ℤ_p` to the open congruence subgroup
`p ℤ_p` preserves injective objects. -/
example :
    (SmoothRep.resFunctor.{0} ℤ
      ((FiniteQuotientTower.padicTower p).ker 1).toSubgroup).PreservesInjectiveObjects :=
  SmoothRep.preservesInjectiveObjects_resFunctor ℤ
    ((FiniteQuotientTower.padicTower p).ker 1).toOpenSubgroup

end PadicGroup

end TauCeti.Examples.SmoothRepGrothendieck
