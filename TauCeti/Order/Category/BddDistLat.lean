/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.Order.Category.BddDistLat

/-!
# Filtered colimits of bounded distributive lattices

The forgetful functor from bounded distributive lattices to types reflects filtered colimits: a
cocone over a filtered diagram of bounded distributive lattices whose underlying cocone of types
is a colimit is a colimit cocone in `BddDistLat` (`BddDistLat.isColimitOfIsColimitForget`).

Any two elements of such a colimit come from a common stage of the diagram, where the bounded
lattice homomorphisms of the cocone carry their join and meet to the join and meet in the colimit.
Hence the map of sets out of the colimit induced by a cocone of bounded lattice homomorphisms is
itself a bounded lattice homomorphism. This is how a compatible family of bounded lattice
homomorphisms out of the stages is glued to a single one out of the colimit, as needed for
instance to describe the prime filters of a filtered colimit of lattices.
-/

public section

universe u v w

open CategoryTheory Limits

namespace BddDistLat

variable {J : Type v} [Category.{w} J] {F : J ⥤ BddDistLat.{u}}
  {c : Cocone F} (hc : IsColimit ((forget BddDistLat).mapCocone c))

/-- The map of sets out of the cone point induced by a cocone `s`, through the colimit of types. -/
private noncomputable def descFun (s : Cocone F) : c.pt → s.pt :=
  fun x ↦ hc.desc ((forget BddDistLat).mapCocone s) x

private lemma descFun_ι_app (s : Cocone F) {j : J} (a : F.obj j) :
    descFun hc s (c.ι.app j a) = s.ι.app j a :=
  ConcreteCategory.congr_hom (hc.fac ((forget BddDistLat).mapCocone s) j) a

variable [IsFilteredOrEmpty J]

/-- The induced map of sets out of the cone point is a bounded lattice homomorphism, since any two
elements of the cone point come from a common stage. -/
private noncomputable def descHom (s : Cocone F) : BoundedLatticeHom c.pt s.pt where
  toFun := descFun hc s
  map_sup' x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ : ∃ (j : J) (a b : F.obj j), c.ι.app j a = x ∧ c.ι.app j b = y :=
      Types.FilteredColimit.jointly_surjective_of_isColimit₂ hc x y
    have h : c.ι.app j a ⊔ c.ι.app j b = c.ι.app j (a ⊔ b) :=
      (map_sup (c.ι.app j).hom a b).symm
    rw [h, descFun_ι_app, descFun_ι_app, descFun_ι_app, map_sup]
  map_inf' x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ : ∃ (j : J) (a b : F.obj j), c.ι.app j a = x ∧ c.ι.app j b = y :=
      Types.FilteredColimit.jointly_surjective_of_isColimit₂ hc x y
    have h : c.ι.app j a ⊓ c.ι.app j b = c.ι.app j (a ⊓ b) :=
      (map_inf (c.ι.app j).hom a b).symm
    rw [h, descFun_ι_app, descFun_ι_app, descFun_ι_app, map_inf]
  map_top' := by
    obtain ⟨j, -⟩ := Types.jointly_surjective_of_isColimit hc (⊤ : c.pt)
    rw [← map_top (c.ι.app j).hom, descFun_ι_app, map_top]
  map_bot' := by
    obtain ⟨j, -⟩ := Types.jointly_surjective_of_isColimit hc (⊥ : c.pt)
    rw [← map_bot (c.ι.app j).hom, descFun_ι_app, map_bot]

/-- A cocone over a filtered diagram of bounded distributive lattices is a colimit cocone as soon
as its underlying cocone of types is a colimit cocone. -/
noncomputable def isColimitOfIsColimitForget : IsColimit c where
  desc s := ofHom (descHom hc s)
  fac s j := by
    ext a
    exact descFun_ι_app hc s a
  uniq s m hm := by
    ext x
    obtain ⟨j, a, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
    exact (ConcreteCategory.congr_hom (hm j) a).trans (descFun_ι_app hc s a).symm

end BddDistLat
