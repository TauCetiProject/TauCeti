/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness

/-!
# Split simple families that generate under finite products and retracts

A split simple family (`TauCeti.IsSplitSimpleFamily`) decomposes every object as a finite biproduct
of members. Over a local commutative ring it is enough that the members generate the category under
finite products and retracts (`TauCeti.IsSplitSimpleFamily.of_forall_prop`). The members then have
local endomorphism rings, and a retract of a finite biproduct of such objects is the biproduct of
some of them, by the exchange argument. Idempotents are not assumed to split.

This form of the condition can be checked in the additive and idempotent envelope of a linear
category, where every object is a retract of a finite biproduct of objects of the category.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.IsSplitSimpleFamily

variable {R : Type*} [CommRing R] [IsLocalRing R]
variable {C : Type*} [Category* C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C}

/-- **Generation under finite products and retracts suffices for a split simple family over a local
ring**: let the endomorphisms of each `S i` be the scalars, let there be no nonzero morphisms
between distinct members, and suppose that every property of objects that is stable under retracts
and finite products and holds for each `S i` holds for all objects. Then `S` is a split simple
family. -/
theorem of_forall_prop (hS : ∀ i, Function.Bijective (algebraMap R (End (S i))))
    (o : HomOrthogonal S)
    (h : ∀ (P : ObjectProperty C) [P.IsStableUnderRetracts] [P.IsClosedUnderFiniteProducts],
      (∀ i, P (S i)) → ∀ X, P X) : IsSplitSimpleFamily R S where
  bijective_algebraMap := hS
  homOrthogonal := o
  exists_iso_biproduct := by
    let P : ObjectProperty C := fun X ↦
      ∃ (κ : Type) (_ : Fintype κ) (f : κ → ι), Nonempty (X ≅ ⨁ fun k ↦ S (f k))
    have : P.IsStableUnderRetracts := ⟨fun {X Y} r ⟨κ, _, f, ⟨e⟩⟩ ↦ by
      obtain ⟨m, σ, -, e'⟩ := exists_iso_biproduct_comp_of_retract (fun k ↦ S (f k))
        (fun k ↦ (RingEquiv.ofBijective _ (hS (f k))).isLocalRing) (r.trans (Retract.ofIso e))
      exact ⟨Fin m, inferInstance, fun i ↦ f (σ i), e'⟩⟩
    have : P.IsClosedUnderFiniteProducts := ⟨fun J _ ↦ ⟨fun X ⟨p⟩ ↦ by
      have := Fintype.ofFinite J
      choose κ hκ f e using fun j : J ↦ p.prop_diag_obj ⟨j⟩
      exact ⟨Σ j, κ j, inferInstance, fun x ↦ f x.1 x.2,
        ⟨p.isLimit.conePointsIsoOfNatIso (biproduct.isLimit fun j ↦ ⨁ fun k ↦ S (f j k))
          (Discrete.natIso fun j ↦ (e j.as).some) ≪≫ biproductBiproductIso _ _⟩⟩⟩⟩
    exact h P fun i ↦ ⟨Unit, inferInstance, fun _ ↦ i, ⟨(biproductUniqueIso fun _ ↦ S i).symm⟩⟩

end TauCeti.IsSplitSimpleFamily
