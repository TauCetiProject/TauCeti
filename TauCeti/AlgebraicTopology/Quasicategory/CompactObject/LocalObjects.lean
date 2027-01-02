/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.CoslicePrecomposition
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Orthogonality
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.CommaMap
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join

/-!
# Filtered colimits of local objects

For an edge between κ-compact objects, mapping-space orthogonality is closed
under small κ-filtered colimits. The argument compares the two coslices over
the index and over the cone on the index. The map over the index is a
fibrewise weak equivalence and the comparison maps are weak equivalences by
compactness. The total space over the cone detects the test at the colimit.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

variable {C K : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{w}} {p : K ⟶ C}
  [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ] {c : (coslice p) _⦋0⦌}

variable (κ) in
/-- Orthogonality to a single edge between κ-compact objects is closed under
small κ-filtered colimits. -/
theorem Edge.isWeakHomotopyEquivalence_precomp_of_isColimit {x y : C _⦋0⦌}
    (e : Edge x y) [IsCardinalCompact x κ] [IsCardinalCompact y κ]
    (hc : coslice.IsColimit p c)
    (h : ∀ t : K _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.precomp (p.app _ t) e)) :
    IsWeakHomotopyEquivalence (rightMappingSpace.precomp ((coslice.π p).app _ c) e) := by
  obtain ⟨k, hk, he⟩ := e.exists_coslice_map_precomp
  have h₀ := comma.isWeakHomotopyEquivalence_mapCoslice k hk p (fun t ↦ (he _).1 (h t))
  have h₁ := (IsWeakHomotopyEquivalence.iff_of_comm
    (comma.mapCoslice_map k hk (coslice.objEquiv c).val (join.inl K Δ[0])
      (coslice.objEquiv c).property)
    (IsCardinalCompact.isWeakHomotopyEquivalence_map κ hc)
    (IsCardinalCompact.isWeakHomotopyEquivalence_map κ hc)).1 h₀
  rw [he, ← coslice.objEquiv_coe_app_inr]
  refine (comma.isWeakHomotopyEquivalence_mapCoslice_iff k hk (coslice.objEquiv c).val ?_).1 h₁
  rw [← eq_const_yonedaEquiv]
  exact join.rightAnodyneExtensions_inr K

/-- A marking whose edges all have κ-compact source and target. -/
@[expose] def HasCompactEndpoints (W : Set (C _⦋1⦌)) (κ : Cardinal.{w}) : Prop :=
  ∀ ⦃x y : C _⦋0⦌⦄ (e : Edge x y), e.edge ∈ W → IsCardinalCompact x κ ∧ IsCardinalCompact y κ

variable {W : Set (C _⦋1⦌)}

omit [C.Quasicategory] in
/-- The compact endpoint condition persists at every larger cardinal. -/
theorem HasCompactEndpoints.of_le {κ' : Cardinal.{w}} (h : HasCompactEndpoints W κ)
    (hκ : κ ≤ κ') : HasCompactEndpoints W κ' := by
  intro x y e he
  obtain ⟨_, _⟩ := h e he
  exact ⟨IsCardinalCompact.of_le x hκ, IsCardinalCompact.of_le y hκ⟩

/-- Objects local for a collection of maps between κ-compact objects are
closed under small κ-filtered colimits. -/
theorem HasCompactEndpoints.isLocalObject_of_isColimit (h : HasCompactEndpoints W κ)
    (hc : coslice.IsColimit p c) (hp : ∀ t : K _⦋0⦌, IsLocalObject W (p.app _ t)) :
    IsLocalObject W ((coslice.π p).app _ c) := by
  intro x y e he
  obtain ⟨_, _⟩ := h e he
  exact e.isWeakHomotopyEquivalence_precomp_of_isColimit κ hc fun t ↦ hp t e he

end SSet
