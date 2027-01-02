/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
import Mathlib.CategoryTheory.ShrinkYoneda

/-!
# Small indexing shapes and accessibility

Small colimits are defined using universe lifts of indexing simplicial sets. Filtered colimits
instead use a smallness bound on the type of all simplices. Shrinking the indexing shape degree by
degree gives an isomorphism of simplicial sets, so that the same colimit and preservation results
apply with the latter bound. In particular every functor preserving small colimits is accessible,
even if its source does not have all small colimits.
-/

public section

universe w u

open CategoryTheory Simplicial

namespace SSet

variable {K C D : SSet.{max w u}}

/-- A simplicial set whose simplices form a small type is isomorphic to the universe lift
of a simplicial set in that smaller universe. -/
theorem exists_iso_uliftFunctor_obj (K : SSet.{max w u}) [Small.{w} (Σ n : ℕ, K _⦋n⦌)] :
    ∃ L : SSet.{w}, Nonempty (uliftFunctor.{u}.obj L ≅ K) := by
  have : FunctorToTypes.Small.{w} K := by
    rintro ⟨⟨n⟩⟩
    exact small_of_injective (f := Sigma.mk (β := fun m : ℕ ↦ K _⦋m⦌) n)
      (sigma_mk_injective)
  refine ⟨FunctorToTypes.shrink.{w} K, ⟨NatIso.ofComponents
    (fun i ↦ Equiv.toIso (Equiv.ulift.trans (equivShrink.{w} (K.obj i)).symm)) ?_⟩⟩
  intro i j f
  ext x
  change (equivShrink.{w} (K.obj j)).symm (equivShrink.{w} (K.obj j)
      (K.map f ((equivShrink.{w} (K.obj i)).symm x.down))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- A cocomplete simplicial set admits colimits of diagrams indexed by any simplicial set
with a small type of simplices. -/
theorem HasColimitsOfSize.exists_isColimit_of_small [C.HasColimitsOfSize.{w, u}]
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] (p : K ⟶ C) : ∃ c, coslice.IsColimit p c := by
  obtain ⟨L, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} K
  exact (coslice.exists_isColimit_iff_of_isIso e.hom (𝟙 C) rfl).1
    (HasColimitsOfSize.exists_isColimit _)

/-- Preservation of small colimits also applies to diagrams indexed by a simplicial set
with a small type of simplices. -/
theorem PreservesColimitsOfSize.isColimit_map_of_small (F : C ⟶ D)
    [PreservesColimitsOfSize.{w, u} F] [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    {p : K ⟶ C} {q : K ⟶ D} (h : 𝟙 K ≫ p ≫ F = q) {c : (coslice p) _⦋0⦌}
    (hc : coslice.IsColimit p c) :
    coslice.IsColimit q ((coslice.map (𝟙 K) F h).app _ c) := by
  obtain ⟨L, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} K
  have hp : e.hom ≫ p ≫ 𝟙 C = e.hom ≫ p := by simp
  have hq : e.hom ≫ q ≫ 𝟙 D = e.hom ≫ q := by simp
  have h' : 𝟙 _ ≫ (e.hom ≫ p) ≫ F = e.hom ≫ q := by simp [← h]
  have eq : coslice.map (𝟙 K) F h ≫ coslice.map e.hom (𝟙 D) hq =
      coslice.map e.hom (𝟙 C) hp ≫ coslice.map (𝟙 _) F h' := by
    rw [coslice.map_comp, coslice.map_comp]
    simp
  rw [← coslice.isColimit_map_iff_of_isIso e.hom (𝟙 D) hq, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, eq, NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact PreservesColimitsOfSize.isColimit_map h'
    ((coslice.isColimit_map_iff_of_isIso e.hom (𝟙 C) hp c).2 hc)

/-- Cocompleteness implies existence of small filtered colimits at every cardinal. -/
lemma HasColimitsOfSize.hasCardinalFilteredColimits (C : SSet.{max w u})
    [C.HasColimitsOfSize.{w, u}] (κ : Cardinal.{w}) : HasCardinalFilteredColimits C κ where
  exists_isColimit _ _ _ p := exists_isColimit_of_small.{w, u} p

/-- A functor preserving small colimits preserves small filtered colimits at every cardinal. -/
lemma PreservesColimitsOfSize.preservesCardinalFilteredColimits (F : C ⟶ D)
    [PreservesColimitsOfSize.{w, u} F] (κ : Cardinal.{w}) :
    PreservesCardinalFilteredColimits F κ where
  isColimit_map _ _ _ _ _ h _ hc := isColimit_map_of_small.{w, u} F h hc

/-- Every functor preserving small colimits is accessible. -/
theorem PreservesColimitsOfSize.isAccessibleFunctor (F : C ⟶ D)
    [PreservesColimitsOfSize.{w, u} F] : IsAccessibleFunctor.{w} F :=
  have := preservesCardinalFilteredColimits.{w, u} F Cardinal.aleph0
  PreservesCardinalFilteredColimits.isAccessibleFunctor F Cardinal.aleph0

end SSet
