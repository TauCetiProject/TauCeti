/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Isom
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

/-- Initiality is invariant under equivalence. Both evaluations from the quasicategory of
equivalences are trivial fibrations, so they detect initiality of the vertex given by the edge. -/
theorem Edge.IsEquivalence.isInitialVertex_iff [Quasicategory X]
    {x y : X _⦋0⦌} {e : Edge x y} (he : e.IsEquivalence) :
    X.IsInitialVertex x ↔ X.IsInitialVertex y := by
  let v : (isom X : SSet) _⦋0⦌ := ⟨(ihomObj₀Equiv Δ[1] X).symm (yonedaEquiv.symm e.edge), by
    rw [mem_isom_obj_zero_iff, Equiv.apply_symm_apply]
    apply (Edge.isEquivalence_iff_of_edge_eq (e' := e) ?_).2 he
    have h : stdSimplex.edge 1 0 1 (Fin.zero_le _) = yonedaEquiv (𝟙 Δ[1]) := by
      ext i
      fin_cases i <;> rfl
    rw [Edge.mk'_edge, h, ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]⟩
  have h (i : Fin 2) := isInitialVertex_app_iff_of_rlp_monomorphisms (isom.rlp_evalAt i) v
  have hv (i : Fin 2) : X.IsInitialVertex
      ((yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm i)) ↔ IsInitialVertex v := by
    rw [← evalAt_app_ihomObj₀Equiv_symm]
    exact h i
  simpa only [e.yonedaEquiv_symm_edge_app_zero, e.yonedaEquiv_symm_edge_app_one] using
    (hv 0).trans (hv 1).symm

/-- Left fibrations out of quasicategories reflect equivalences. -/
theorem Edge.isEquivalence_map_iff_of_leftFibration [Quasicategory X] (q : X ⟶ Y)
    [LeftFibration q] {x y : X _⦋0⦌} (e : Edge x y) :
    (e.map q).IsEquivalence ↔ e.IsEquivalence := by
  rw [← isEquivalence_opEquiv_iff (e.map q), isEquivalence_iff_of_edge_eq (opEquiv_map_edge e q),
    isEquivalence_map_iff_of_rightFibration, isEquivalence_opEquiv_iff]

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
