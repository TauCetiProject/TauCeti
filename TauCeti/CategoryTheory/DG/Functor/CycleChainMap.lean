/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.CochainComplex.HomotopyCategory

/-!
# Chain maps induced by complex-valued DG functors

A DG functor into complexes sends closed degree-zero arrows to chain maps and boundaries
to null-homotopic maps. This applies both to evaluation and to the action on a right module.
-/

public section

noncomputable section

open TauCeti CochainComplex.HomComplex

namespace CategoryTheory.EnrichedFunctor

universe v u w

variable {R : Type v} [CommRing R] {D : Type w} [DGCategory R D] {X Y Z : D}
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D (CochainComplex A ℤ))

/-- The chain map assigned to a closed degree-zero arrow by a complex-valued DG functor. -/
def cycleChainMap (f : dgCycles R X Y) : F.obj X ⟶ F.obj Y :=
  (cochainHomLinearEquivDGCycles R _ _).symm ⟨_, F.dgMap_mem_dgCycles f.property⟩

/-- The underlying cochain is the degree-zero image of the cycle. -/
@[simp]
theorem ofHom_cycleChainMap (f : dgCycles R X Y) :
    Cochain.ofHom (F.cycleChainMap f) = F.dgMap 0 f.val := by
  refine (cochainHomLinearEquivDGCycles_apply_coe R _).symm.trans ?_
  exact congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _)

/-- Components of the chain map are the diagonal entries of the image cochain. -/
@[simp]
theorem cycleChainMap_f (f : dgCycles R X Y) (n : ℤ) :
    (F.cycleChainMap f).f n = (F.dgMap 0 f.val : Cochain _ _ 0).v n n (add_zero n) := by
  rw [← F.ofHom_cycleChainMap f, Cochain.ofHom_v]

/-- The zero cycle induces the zero chain map. -/
@[simp]
theorem cycleChainMap_zero : F.cycleChainMap (0 : dgCycles R X Y) = 0 := by
  apply Cochain.ofHom_injective
  simp

/-- The induced chain map is additive in the cycle. -/
@[simp]
theorem cycleChainMap_add (f g : dgCycles R X Y) :
    F.cycleChainMap (f + g) = F.cycleChainMap f + F.cycleChainMap g := by
  apply Cochain.ofHom_injective
  simp [Cochain.ofHom_add]

/-- The induced chain map respects scalar multiplication. -/
@[simp]
theorem cycleChainMap_smul (r : R) (f : dgCycles R X Y) :
    F.cycleChainMap (r • f) = r • F.cycleChainMap f := by
  apply Cochain.ofHom_injective
  simp [Cochain.ofHom_smul]

/-- The DG identity induces the identity chain map. -/
@[simp]
theorem cycleChainMap_id (X : D) :
    F.cycleChainMap ⟨dgId R X, (mem_dgCycles R).2 (dgDifferential_dgId R X)⟩ = 𝟙 _ := by
  apply Cochain.ofHom_injective
  rw [ofHom_cycleChainMap, dgMap_dgId, dgId_linearHomComplex]

/-- The chain map of a composite is the composite of the chain maps. -/
@[simp]
theorem cycleChainMap_comp (f : DGHom R 0 X Y) (g : DGHom R 0 Y Z)
    (hf : f ∈ dgCycles R X Y) (hg : g ∈ dgCycles R Y Z) :
    F.cycleChainMap ⟨dgCompZero R f g, dgCompZero_mem_dgCycles R hf hg⟩ =
      F.cycleChainMap ⟨f, hf⟩ ≫ F.cycleChainMap ⟨g, hg⟩ := by
  apply Cochain.ofHom_injective
  rw [← dgCompZero_ofHom R]
  simp only [ofHom_cycleChainMap, dgCompZero_def, dgMap_dgComp]

/-- Equal homotopy classes induce homotopic chain maps. -/
theorem nonempty_homotopy_cycleChainMap {f g : dgCycles R X Y}
    (h : DGHomotopyCategory.homOf R f.val f.property =
      DGHomotopyCategory.homOf R g.val g.property) :
    Nonempty (Homotopy (F.cycleChainMap f) (F.cycleChainMap g)) := by
  rw [DGHomotopyCategory.homOf_eq_iff] at h
  rw [← cochainHomLinearEquivDGCycles_sub_mem_dgBoundaries_iff R]
  simp only [cycleChainMap, LinearEquiv.apply_symm_apply, ← map_sub]
  exact F.dgMap_mem_dgBoundaries h

end CategoryTheory.EnrichedFunctor
