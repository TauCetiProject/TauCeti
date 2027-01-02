/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.LocalObjects
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.LocalObjects
public import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit

/-!
# Filtered colimits in a full subquasicategory of local objects

For a marking between κ-compact objects, an ambient colimit of a small
κ-filtered diagram of local objects lifts to a colimit of the original
diagram. When the ambient colimits exist the inclusion preserves them.
No localization functor is required.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet.HasCompactEndpoints

variable {C : SSet.{u}} [C.Quasicategory] {W : Set (C _⦋1⦌)} {κ : Cardinal.{w}}
    (h : HasCompactEndpoints W κ)

include h

section

variable {K : SSet.{u}} [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]
  (p : K ⟶ (localObjects W : SSet.{u}))

/-- Every ambient colimit cocone lifts exactly to a colimit cocone of
the diagram in the local subquasicategory. -/
theorem exists_isColimit_map_eq (c : (coslice (p ≫ (localObjects W).ι)) _⦋0⦌)
    (hc : coslice.IsColimit (p ≫ (localObjects W).ι) c) :
    ∃ d : (coslice p) _⦋0⦌, coslice.IsColimit p d ∧
      (coslice.map (𝟙 K) (localObjects W).ι (Category.id_comp _)).app _ d = c :=
  coslice.exists_isColimit_map_fullEnhancedSubcategory_ι_eq (IsLocalObject W) p c hc
    (h.isLocalObject_of_isColimit hc fun t ↦
      (mem_localObjects_obj_zero_iff _).1 (p.app _ t).property)

/-- In the presence of an ambient colimit the inclusion both preserves
and reflects the universal property of each cocone. -/
theorem isColimit_map_iff [HasCardinalFilteredColimits C κ] (c : (coslice p) _⦋0⦌) :
    coslice.IsColimit (p ≫ (localObjects W).ι)
      ((coslice.map (𝟙 K) (localObjects W).ι (Category.id_comp _)).app _ c) ↔
      coslice.IsColimit p c := by
  obtain ⟨d, hd⟩ := HasCardinalFilteredColimits.exists_isColimit κ (p ≫ (localObjects W).ι)
  exact coslice.isColimit_map_fullEnhancedSubcategory_ι_iff (IsLocalObject W) p d hd
    (h.isLocalObject_of_isColimit hd fun t ↦
      (mem_localObjects_obj_zero_iff _).1 (p.app _ t).property) c

end

variable [HasCardinalFilteredColimits C κ]

/-- Existence of small κ-filtered colimits descends to local objects. -/
theorem hasCardinalFilteredColimits : HasCardinalFilteredColimits (localObjects W : SSet) κ where
  exists_isColimit _ _ _ p := by
    obtain ⟨d, hd⟩ := HasCardinalFilteredColimits.exists_isColimit κ (p ≫ (localObjects W).ι)
    obtain ⟨c, hc, -⟩ := h.exists_isColimit_map_eq p d hd
    exact ⟨c, hc⟩

/-- The inclusion of the local objects preserves small κ-filtered colimits. -/
theorem preservesCardinalFilteredColimits :
    PreservesCardinalFilteredColimits (localObjects W).ι κ where
  isColimit_map K _ _ p q hq c hc := by
    rw [Category.id_comp] at hq
    subst q
    exact (h.isColimit_map_iff p c).2 hc

/-- The full subquasicategory inclusion is accessible. -/
theorem isAccessibleFunctor :
    IsAccessibleFunctor.{w} (localObjects W).ι := by
  have := h.preservesCardinalFilteredColimits
  exact PreservesCardinalFilteredColimits.isAccessibleFunctor _ κ

end SSet.HasCompactEndpoints
