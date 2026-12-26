/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject

/-!
# Compact objects and universal arrows

A left adjoint takes compact objects to compact objects if its right adjoint preserves the
corresponding filtered colimits. We prove the pointwise version, requiring only a universal
arrow from the given object to the right adjoint. In particular, no choice of universal arrows
at the other objects is needed.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

variable {B C : SSet.{u}} {κ : Cardinal.{w}}

private lemma IsCardinalCompact.isWeakHomotopyEquivalence_map_of_eq
    (κ : Cardinal.{w}) {x : C _⦋0⦌} [IsCardinalCompact x κ] {K : SSet.{u}}
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ] {p : K ⟶ C}
    {c : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c) {q : join K Δ[0] ⟶ C}
    (h : join.inl K Δ[0] ≫ q = p) (hq : (coslice.objEquiv c).val = q) :
    IsWeakHomotopyEquivalence (comma.map (join.inl K Δ[0]) h (b := x)) := by
  subst q
  exact isWeakHomotopyEquivalence_map κ hc

/-- If `G` preserves `κ`-filtered colimits and `x` is `κ`-compact, then the object
underlying any universal arrow from `x` to `G` is `κ`-compact, provided the source of
`G` admits the requisite colimits. -/
theorem IsInitialVertex.isCardinalCompact_of_comma [Quasicategory C] {G : B ⟶ C}
    {x : C _⦋0⦌} {u : (comma G x) _⦋0⦌} (hu : (comma G x).IsInitialVertex u)
    [IsCardinalCompact x κ] [PreservesCardinalFilteredColimits G κ]
    [HasCardinalFilteredColimits B κ] : IsCardinalCompact ((comma.π G x).app _ u) κ where
  hasCardinalFilteredColimits := inferInstance
  isWeakHomotopyEquivalence_map K _ _ p c hc := by
    apply (comma.isWeakHomotopyEquivalence_map_iff_of_isInitialVertex G hu _ _).2
    have hG := PreservesCardinalFilteredColimits.isColimit_map (f := G) κ
      (Category.id_comp (p ≫ G)) hc
    refine IsCardinalCompact.isWeakHomotopyEquivalence_map_of_eq κ hG _ ?_
    rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp]

end SSet
