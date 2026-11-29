/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.JointlySurjective

/-!
# Joint surjectivity under isomorphic functors to types and in generated sites

Mathlib's `Types.jointlySurjectivePrecoverage.comap F` declares a family of maps covering when
it is jointly surjective after applying a functor `F : C ⥤ Type u`
(`Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff`). This file shows that joint
surjectivity of a family under `F` depends on `F` only up to natural isomorphism
(`CategoryTheory.Iso.forall_exists_mem_range_map_iff`), and that joint surjectivity under `F`
propagates from the generators of a coverage `K` to every sieve in `K.toGrothendieck`
(`CategoryTheory.Coverage.exists_mem_range_map_of_mem_toGrothendieck`).
-/

public section

universe u w

namespace CategoryTheory

namespace Iso

/-- Joint surjectivity of a family of maps under a functor to types is invariant under natural
isomorphism of the functor. -/
theorem forall_exists_mem_range_map_iff {C : Type*} [Category* C] {F F' : C ⥤ Type u}
    (e : F ≅ F') {X : C} {ι : Type*} {Y : ι → C} (f : ∀ i, Y i ⟶ X) :
    (∀ s : F.obj X, ∃ i, s ∈ Set.range (F.map (f i))) ↔
      ∀ s : F'.obj X, ∃ i, s ∈ Set.range (F'.map (f i)) := by
  suffices H : ∀ {F F' : C ⥤ Type u}, (F ≅ F') →
      (∀ s : F.obj X, ∃ i, s ∈ Set.range (F.map (f i))) →
        ∀ s : F'.obj X, ∃ i, s ∈ Set.range (F'.map (f i)) from ⟨H e, H e.symm⟩
  intro F F' e h s
  obtain ⟨i, t, ht⟩ := h (e.inv.app X s)
  refine ⟨i, e.hom.app _ t, ?_⟩
  rw [← NatTrans.naturality_apply, ht, Iso.inv_hom_id_app_apply]

end Iso

namespace Coverage

/-- If every covering presieve in a coverage `K` is jointly surjective under `F : C ⥤ Type w`,
then every covering sieve in `K.toGrothendieck` is jointly surjective under `F`. -/
theorem exists_mem_range_map_of_mem_toGrothendieck {C : Type*} [Category* C]
    {K : Coverage C} (F : C ⥤ Type w)
    (hK : ∀ {X : C} {R : Presieve X}, R ∈ K X →
      ∀ x : F.obj X, ∃ (Y : C) (f : Y ⟶ X), R f ∧ x ∈ Set.range (F.map f))
    {X : C} {S : Sieve X} (hS : S ∈ K.toGrothendieck X) (x : F.obj X) :
    ∃ (Y : C) (f : Y ⟶ X), S f ∧ x ∈ Set.range (F.map f) := by
  rw [Coverage.mem_toGrothendieck] at hS
  induction hS with
  | of X R hR =>
    obtain ⟨Y, f, hf, hx⟩ := hK hR x
    exact ⟨Y, f, Sieve.le_generate R Y f hf, hx⟩
  | top X => exact ⟨X, 𝟙 X, trivial, x, by simp⟩
  | transitive X R S _ _ ihR ihS =>
    obtain ⟨Y, f, hf, y, rfl⟩ := ihR x
    obtain ⟨Z, g, hg, z, rfl⟩ := ihS hf y
    exact ⟨Z, g ≫ f, hg, z, by simp⟩

end Coverage

end CategoryTheory
