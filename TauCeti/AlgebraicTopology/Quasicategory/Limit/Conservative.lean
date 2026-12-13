/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Reflecting colimits along conservative functors

A conservative functor reflects a colimit if the diagram admits a colimit that the functor
preserves. In the proof of Barr–Beck–Lurie this applies to a simplicial bar resolution, whose
augmentation becomes a colimit after applying the right adjoint. The argument only needs
preservation for the given diagram.

## References

* J. Lurie, *Higher Algebra*, Theorem 4.7.3.5.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

variable {X Y K : SSet.{u}}

namespace coslice

variable {p : K ⟶ X} {c d : (coslice p) _⦋0⦌}

/-- A cocone receiving a comparison from a colimit is itself a colimit if and only if the
map on cone points is an equivalence. -/
theorem IsColimit.isColimit_iff_isEquivalence_map_π [Quasicategory X]
    (hc : IsColimit p c) (e : Edge c d) :
    IsColimit p d ↔ (e.map (π p)).IsEquivalence := by
  rw [Edge.isEquivalence_map_iff_of_leftFibration]
  exact ⟨fun hd ↦ hc.isEquivalence hd e,
    fun he ↦ (isColimit_iff _).2 (he.isInitialVertex_iff.1 ((isColimit_iff _).1 hc))⟩

/-- **Reflection of colimits by conservative functors.** Suppose a colimit cocone remains
a colimit after applying a conservative functor and restricting along a map of diagram shapes.
If the same operation takes another cocone to a colimit, it was a colimit already. -/
theorem IsColimit.of_map [Quasicategory X] {L : SSet.{u}} {q : L ⟶ Y}
    (i : L ⟶ K) (f : X ⟶ Y) [(mapHomotopyCategory f).ReflectsIsomorphisms]
    (h : i ≫ p ≫ f = q) (hc : IsColimit p c)
    (hfc : IsColimit q ((map i f h).app _ c)) (hfd : IsColimit q ((map i f h).app _ d)) :
    IsColimit p d := by
  obtain ⟨e⟩ := hc.nonempty_edge d
  rw [hc.isColimit_iff_isEquivalence_map_π e, Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  apply (isIso_iff_of_reflects_iso _ (mapHomotopyCategory f)).1
  have he := (hfc.isEquivalence hfd (e.map (map i f h))).map (π q)
  have he' : ((e.map (π p)).map f).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 he
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (map_π i f h) _) e.edge
  exact he'.isIso_homotopyCategoryHomMk

end coslice

end SSet
