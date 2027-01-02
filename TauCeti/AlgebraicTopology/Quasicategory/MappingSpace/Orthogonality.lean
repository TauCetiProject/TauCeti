/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Precomposition
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component

/-!
# Mapping-space orthogonality in a quasicategory

Local objects test edges by precomposition on right mapping spaces. Testing just
the two endpoints detects equivalences.
-/

public section

open CategoryTheory Simplicial CartesianMonoidalCategory

universe u

namespace SSet

open HomotopyCategory

variable {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}

namespace rightMappingSpace

/-- Precomposition on components of right mapping spaces is composition in the
homotopy category. -/
@[simp]
theorem π₀Equiv_mapπ₀_precomp (z : X _⦋0⦌) (e : Edge x y)
    (c : π₀ (X.rightMappingSpace y z : SSet.{u})) :
    π₀Equiv x z (mapπ₀ (precomp z e) c) = homMk e ≫ π₀Equiv y z c := by
  induction c with
  | mk s =>
    simp only [mapπ₀_mk, π₀Equiv_mk]
    obtain ⟨H, hH⟩ := exists_homotopy_precomp_toSliceModel z e
    refine homMk_eq_homMk_comp_homMk (s₀ := (precomp z e).app _ s) (s₁ := s)
      (H.component s) e ?_
    rw [Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc, hH,
      lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- Orthogonality on mapping spaces implies orthogonality on homotopy classes. -/
theorem bijective_comp_of_precomp (z : X _⦋0⦌) (e : Edge x y)
    (h : IsWeakHomotopyEquivalence (precomp z e)) :
    Function.Bijective (fun f : mk y ⟶ mk z ↦ homMk e ≫ f) := by
  have hb := (π₀Equiv x z).bijective.comp
    ((IsWeakHomotopyEquivalence.bijective_mapπ₀ (precomp z e)).comp (π₀Equiv y z).symm.bijective)
  simpa only [Function.comp_def, π₀Equiv_mapπ₀_precomp, Equiv.apply_symm_apply] using hb

end rightMappingSpace

open rightMappingSpace

/-- Testing precomposition into both endpoints suffices to detect an equivalence. -/
theorem Edge.isEquivalence_of_precomp (e : Edge x y)
    (hx : IsWeakHomotopyEquivalence (precomp x e))
    (hy : IsWeakHomotopyEquivalence (precomp y e)) : e.IsEquivalence := by
  obtain ⟨g, hg⟩ := (bijective_comp_of_precomp x e hx).2 (𝟙 _)
  change homMk e ≫ g = 𝟙 _ at hg
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  refine ⟨g, hg, (bijective_comp_of_precomp y e hy).1 ?_⟩
  change homMk e ≫ g ≫ homMk e = homMk e ≫ 𝟙 _
  rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

/-- A vertex is local for a collection of edges if precomposition by any of
these edges induces a weak equivalence on mapping spaces into it. -/
@[expose] def IsLocalObject (W : Set (X _⦋1⦌)) (z : X _⦋0⦌) : Prop :=
  ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.edge ∈ W → IsWeakHomotopyEquivalence (precomp z e)

namespace IsLocalObject

variable {W W' : Set (X _⦋1⦌)}

/-- Locality is contravariant in the collection of test edges. -/
theorem mono {z : X _⦋0⦌} (hz : IsLocalObject W z) (h : W' ⊆ W) : IsLocalObject W' z :=
  fun _ _ e he ↦ hz e (h he)

/-- A test edge between two local objects is an equivalence. -/
theorem isEquivalence (hx : IsLocalObject W x) (hy : IsLocalObject W y)
    (e : Edge x y) (he : e.edge ∈ W) : e.IsEquivalence :=
  e.isEquivalence_of_precomp (hx e he) (hy e he)

end IsLocalObject

end SSet
