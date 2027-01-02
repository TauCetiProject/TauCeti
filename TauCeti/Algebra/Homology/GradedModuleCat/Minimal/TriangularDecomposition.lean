/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Homology.GradedModuleCat.Minimal
public import TauCeti.Algebra.Homology.HomologicalComplex.TriangularDecomposition
import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.Reduction
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Minimality of block triangular complexes of graded modules

A complex with a triangular decomposition is minimal if its diagonal blocks are minimal and the
blocks below the diagonal take values in the positive part times their targets.

Let `A → B` be a graded algebra map, with `A` commutative and `B` zero in negative degrees. A
graded map `B ⊗[A] P ⟶ B ⊗[A] P'` takes values in `B₊ (B ⊗[A] P')` if `P` and `P'` have no common
degree. So a block triangular complex is minimal if its diagonal blocks are minimal, its pieces are
extended from graded modules, and below the diagonal the terms joined by the differential are
extended from modules in disjoint degrees.

The index type of the pieces is finite. It needs no order, only a relation `<` under which any two
distinct indices are comparable.

## Main results

* `HomologicalComplex.TriangularDecomposition.isGradedMinimal`: minimality is checked on blocks.
* `TauCeti.GradedModuleCat.isGradedMinimal_of_extendScalars`: minimality of a complex assembled
  from extended modules, with disjoint degrees for terms joined by the differential.
-/

public section

open CategoryTheory TauCeti TauCeti.GradedModuleCat

universe v uk uA uB

namespace HomologicalComplex.TriangularDecomposition

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  {ι J : Type*} {c : ComplexShape ι} [Fintype J] [LT J]
  [Std.Trichotomous ((· < ·) : J → J → Prop)]
  {F : HomologicalComplex (GradedModuleCat.{v} 𝒜) c}
  {G : J → HomologicalComplex (GradedModuleCat.{v} 𝒜) c}

/-- A complex with a triangular decomposition is minimal if its pieces are minimal and its blocks
below the diagonal between terms joined by the differential take values in `A₊` times their
targets. Any two distinct indices of the pieces must be comparable under `<`. -/
theorem isGradedMinimal (D : TriangularDecomposition F G) (hG : ∀ p, (G p).IsGradedMinimal)
    (h : ∀ p q, q < p → ∀ i j, c.Rel i j → ∀ x : (G p).X i,
      (D.inc p i ≫ F.d i j ≫ D.proj q j).hom x ∈
        positivePart 𝒜 • (⊤ : Submodule k ((G q).X j))) :
    F.IsGradedMinimal := by
  refine isGradedMinimal_iff_forall_rel.mpr fun i j hij x ↦ ?_
  have hblock (p q : J) (y : (G p).X i) : (D.inc p i ≫ F.d i j ≫ D.proj q j).hom y ∈
      positivePart 𝒜 • (⊤ : Submodule k ((G q).X j)) := by
    obtain hpq | rfl | hpq := trichotomous_of (· < ·) p q
    · simp [D.inc_d_proj_of_lt hpq]
    · simpa using isGradedMinimal_iff.mp (hG p) i j y
    · exact h p q hpq i j hij y
  have hx : (F.d i j).hom x = ∑ p, ∑ q, (D.inc q j).hom
      ((D.inc p i ≫ F.d i j ≫ D.proj q j).hom ((D.proj p i).hom x)) := by
    simpa only [hom_sum, LinearMap.sum_apply, GradedModuleCat.hom_comp, LinearMap.comp_apply]
      using congr($(D.d_eq_sum i j).hom x)
  rw [hx]
  exact sum_mem fun p _ ↦ sum_mem fun q _ ↦
    Submodule.map_mem_smul_top _ (D.inc q j).hom (hblock p q _)

end HomologicalComplex.TriangularDecomposition

namespace TauCeti.GradedModuleCat

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {B : Type uB} [Ring B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (hf : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)

include hf in
/-- Let `B` vanish in negative degrees. A complex of graded `B`-modules with a triangular
decomposition is minimal if its pieces are minimal and have terms `B ⊗[A] P p i`, and no
degree occurs in both `P p i` and `P q j` for `q < p` when the differential goes from degree `i`
to degree `j`. Any two distinct indices of the pieces must be comparable under `<`. -/
theorem isGradedMinimal_of_extendScalars (hℬ : ∀ i < 0, ℬ i = ⊥) {ι J : Type*}
    {c : ComplexShape ι} [Fintype J] [LT J]
    [Std.Trichotomous ((· < ·) : J → J → Prop)]
    {F : HomologicalComplex (GradedModuleCat.{max uB v} ℬ) c}
    {G : J → HomologicalComplex (GradedModuleCat.{max uB v} ℬ) c}
    (D : F.TriangularDecomposition G) (hG : ∀ p, (G p).IsGradedMinimal)
    (P : J → ι → GradedModuleCat.{v} 𝒜) (e : ∀ p i, (G p).X i ≅ (extendScalars hf).obj (P p i))
    (hP : ∀ p q, q < p → ∀ i j, c.Rel i j → ∀ d,
      (P p i).grading.piece d = ⊥ ∨ (P q j).grading.piece d = ⊥) :
    F.IsGradedMinimal := by
  refine D.isGradedMinimal hG fun p q hpq i j hij x ↦ ?_
  let f := (e p i).inv ≫ (D.inc p i ≫ F.d i j ≫ D.proj q j) ≫ (e q j).hom
  have hblock : D.inc p i ≫ F.d i j ≫ D.proj q j = (e p i).hom ≫ f ≫ (e q j).inv := by simp [f]
  simp only [hblock, GradedModuleCat.hom_comp, LinearMap.comp_apply]
  exact Submodule.map_mem_smul_top _ (e q j).inv.hom
    (extendScalars_hom_apply_mem_positive_smul_top hf hℬ (hP p q hpq i j hij) f _)

end TauCeti.GradedModuleCat
