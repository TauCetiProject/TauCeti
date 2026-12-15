/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration
public import TauCeti.Algebra.Category.LieModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Filtration.Hom

/-!
# Weight filtrations as filtered modules

The increasing weight filtration of an element `h` of a Lie algebra defines a
`CategoryTheory.FilteredObject` of `ModuleCat K`, indexed by `ℤ`. Its underlying module is `M`,
its step at `i` is `TauCeti.weightFiltration K h M i`, and its transition maps are inclusions.
The functor `TauCeti.weightFiltrationFunctor` sends Lie module maps to their restrictions on
these steps. In particular, it sends isomorphisms of Lie modules to filtered isomorphisms.

For the neutral element of a zero-inclusive `sl₂` triple on a finite-dimensional module in
characteristic zero, this filtered object has zero steps sufficiently far to the left and full
steps sufficiently far to the right. It is therefore separated and exhaustive. The construction
uses the increasing convention of Ciubotaru–Harris, with no reversal of the integer index.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.2, Definition 2.2.
-/

public section

open CategoryTheory

universe w u v

namespace TauCeti

section CommRing

variable (K : Type u) {L : Type v} [CommRing K] [LieRing L] [LieAlgebra K L] (h : L)
  (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- The increasing weight filtration of `h` on `M`, bundled as a filtered module. -/
noncomputable abbrev weightFilteredModule : FilteredObject (ModuleCat.{w} K) ℤ :=
  FilteredObject.ofSubmodules (weightFiltration K h M)
    fun _ _ f ↦ weightFiltration_mono (leOfHom f)

/-- The underlying module of the weight-filtered module is `M`. -/
@[simp]
theorem weightFilteredModule_X : (weightFilteredModule K h M).X = ModuleCat.of K M :=
  (rfl)

/-- The subobject at degree `i` corresponds to the `i`-th weight-filtration submodule. -/
@[simp]
theorem subobjectModule_step_weightFilteredModule (i : ℤ) :
    ModuleCat.subobjectModule (ModuleCat.of K M) ((weightFilteredModule K h M).step i) =
      weightFiltration K h M i :=
  FilteredObject.subobjectModule_step_ofSubmodules ..

/-- The map between weight-filtration steps is the inclusion of submodules. -/
@[simp]
theorem weightFilteredModule_stepMap {i j : ℤ} (f : i ⟶ j) :
    ((weightFilteredModule K h M).stepMap f).hom =
      Submodule.inclusion (weightFiltration_mono (leOfHom f)) :=
  FilteredObject.hom_stepMap_ofSubmodules ..

variable {K M}

/-- A step of the bundled weight filtration is zero exactly when its submodule is zero. -/
@[simp]
theorem weightFilteredModule_step_eq_bot_iff (i : ℤ) :
    (weightFilteredModule K h M).step i = ⊥ ↔ weightFiltration K h M i = ⊥ := by
  rw [← subobjectModule_step_weightFilteredModule K h M i, map_eq_bot_iff]

/-- A step of the bundled weight filtration is full exactly when its submodule is full. -/
@[simp]
theorem weightFilteredModule_step_eq_top_iff (i : ℤ) :
    (weightFilteredModule K h M).step i = ⊤ ↔ weightFiltration K h M i = ⊤ := by
  rw [← subobjectModule_step_weightFilteredModule K h M i, map_eq_top_iff]

end CommRing

section Functor

variable (K : Type u) {L : Type v} [CommRing K] [LieRing L] [LieAlgebra K L] (h : L)

/-- The weight filtration is functorial in the Lie module, with the original module as its
underlying object and the restricted module maps on its steps. -/
noncomputable abbrev weightFiltrationFunctor :
    LieModuleCat.{w} K L ⥤ FilteredObject (ModuleCat.{w} K) ℤ where
  obj M := weightFilteredModule K h M
  map g := FilteredObject.ofSubmodulesHom g.hom.toLinearMap
    (fun i _ hx ↦ g.hom.map_weightFiltration_le h i ⟨_, hx, rfl⟩)
  map_id M := FilteredObject.hom_ext (by simp; rfl)
  map_comp f g := FilteredObject.hom_ext (by simp)

/-- The weight-filtration functor equips a Lie module with its increasing weight filtration. -/
@[simp]
theorem weightFiltrationFunctor_obj (M : LieModuleCat.{w} K L) :
    (weightFiltrationFunctor K h).obj M = weightFilteredModule K h M :=
  (rfl)

/-- On each step the weight-filtration functor is the existing restricted linear map. -/
theorem weightFiltrationFunctor_map_natTrans_app {M N : LieModuleCat.{w} K L}
    (g : M ⟶ N) (i : ℤ) :
    ((weightFiltrationFunctor K h).map g).natTrans.app i =
      ModuleCat.ofHom (g.hom.weightFiltrationMap h i) := by
  dsimp only [weightFiltrationFunctor]
  rw [FilteredObject.ofSubmodulesHom_natTrans_app]
  ext x
  exact (g.hom.coe_weightFiltrationMap_apply h i x).symm

end Functor

section Field

variable {K : Type u} {L : Type v} {M : Type w} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
  [LieModule K L M] [FiniteDimensional K M]

/-- On a finite-dimensional module the bundled weight filtration of any element is separated. -/
theorem isSeparated_weightFilteredModule (h : L) :
    (weightFilteredModule K h M).IsSeparated := by
  obtain ⟨N, hN⟩ := exists_weightFiltration_eq_bot (K := K) (M := M) h
  exact FilteredObject.isSeparated_of_step_eq_bot _
    ((weightFilteredModule_step_eq_bot_iff h N).2 (hN N le_rfl))

namespace IsSl2TripleOrZero

variable {h e f : L}

/-- The bundled filtration of a triple has zero steps sufficiently far to the left and full
steps sufficiently far to the right, including for the zero triple and the zero module. -/
theorem exists_weightFilteredModule_step_eq_bot_and_eq_top (t : IsSl2TripleOrZero h e f) :
    ∃ N : ℕ, ∀ i : ℤ, (i < -N → (weightFilteredModule K h M).step i = ⊥) ∧
      (N ≤ i → (weightFilteredModule K h M).step i = ⊤) := by
  obtain ⟨N, hN⟩ := t.exists_weightFiltration_eq_bot_and_eq_top (K := K) (M := M)
  exact ⟨N, fun i ↦ ⟨fun hi ↦ (weightFilteredModule_step_eq_bot_iff h i).2 ((hN i).1 hi),
    fun hi ↦ (weightFilteredModule_step_eq_top_iff h i).2 ((hN i).2 hi)⟩⟩

/-- The bundled weight filtration of a triple on a finite-dimensional module is exhaustive. -/
theorem isExhaustive_weightFilteredModule (t : IsSl2TripleOrZero h e f) :
    (weightFilteredModule K h M).IsExhaustive := by
  obtain ⟨N, hN⟩ := t.exists_weightFilteredModule_step_eq_bot_and_eq_top (K := K) (M := M)
  exact FilteredObject.isExhaustive_of_step_eq_top _ ((hN N).2 le_rfl)

end IsSl2TripleOrZero

end Field

end TauCeti
