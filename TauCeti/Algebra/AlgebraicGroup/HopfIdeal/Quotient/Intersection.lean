/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic

/-!
# Properties of intersections of closed subgroups

An isomorphism-invariant property of a scheme-theoretic intersection can be tested
inside either subgroup. This lets one apply subgroup constructions in a smaller
ambient group while keeping the conclusion in the original coordinate algebra.
-/

public section

open TauCeti TauCeti.HopfIdeal

namespace CategoryTheory.ObjectProperty

universe u v

/-- Test a property of the intersection cut out by `I ⊔ J` by restricting the equations
of `J` to the closed subgroup cut out by `I`. -/
theorem prop_quotient_sup_iff {R : Type u} [CommRing R]
    (P : ObjectProperty (_root_.CommHopfAlgCat.{v} R)) [P.IsClosedUnderIsomorphisms]
    {H : _root_.CommHopfAlgCat.{v} R} (I J : HopfIdeal R H) :
    P (CommHopfAlgCat.quotient H (I ⊔ J)) ↔
      P (CommHopfAlgCat.quotient (CommHopfAlgCat.quotient H I)
        (J.map (Bialgebra.Quotient.mkBialgHom I.toIdeal))) := by
  have h := P.prop_iff_of_iso (_root_.CommHopfAlgCat.Hom.quotientIsoOfSurjective
    (CommHopfAlgCat.mkQuotient H I) (CommHopfAlgCat.mkQuotient_surjective H I)
    (J.map (Bialgebra.Quotient.mkBialgHom I.toIdeal)))
  simp only [CommHopfAlgCat.hom_mkQuotient, comapOfSurjective_map, kerOfSurjective_mkBialgHom,
    sup_comm J I] at h
  exact h

end CategoryTheory.ObjectProperty
