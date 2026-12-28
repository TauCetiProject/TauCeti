/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.PowerTorsion
public import TauCeti.CategoryTheory.ObjectProperty.FactorsThrough
public import TauCeti.CategoryTheory.Triangulated.Compact.Basic

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.DerivedCategory.Linear

/-!
# Factorization through compact objects with support

Let `A` be a commutative ring and `f` a finite family of elements of `A`. Every morphism
from a compact object `E` of `D(A)` to an object `N` with `f i`-power torsion cohomology for
every `i` factors through a compact object with the same cohomological support condition.
The intermediate object can be taken in any triangulated subcategory containing `E`.

For one scalar, compactness of the source gives a power of the scalar killing the morphism.
The morphism therefore factors through the cone of multiplication by that power. The long
exact cohomology sequence shows that the square of this power kills the cohomology of the
cone and that power torsion for other scalars persists. Iterating gives the finite-family
factorization (`TauCeti.IsCompactForCoproducts.factorsThrough_of_isTorsion'` and
`TauCeti.IsCompactForCoproducts.factorsThrough_compact_of_isTorsion'`).
This is used in lifting morphisms of perfect objects from quasi-compact opens of affine schemes.

## References

* [Stacks Project, Lemma 36.13.7, Tag 08EH](https://stacks.math.columbia.edu/tag/08EH).
-/

public section

open CategoryTheory Pretriangulated DerivedCategory

universe u w

namespace TauCeti

section Cohomology

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- In a distinguished triangle, if the cohomology of the second vertex in degree `d` and
of the first vertex in degree `d + 1` is torsion for a submonoid `S`, then so is the cohomology
of the third vertex in degree `d`. -/
theorem isTorsion'_homologyFunctor_obj₃ {T : Triangle (DerivedCategory (ModuleCat.{u} A))}
    (hT : T ∈ distTriang _) (S : Submonoid A) (d : ℤ)
    (h₂ : Module.IsTorsion' ((homologyFunctor (ModuleCat A) d).obj T.obj₂) S)
    (h₁ : Module.IsTorsion' ((homologyFunctor (ModuleCat A) (d + 1)).obj T.obj₁) S) :
    Module.IsTorsion' ((homologyFunctor (ModuleCat A) d).obj T.obj₃) S := by
  intro x
  -- Multiply by an element of the submonoid to lift the class along the preceding map.
  obtain ⟨s, hs⟩ := @h₁ (HomologySequence.δ T d (d + 1) rfl x)
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (HomologySequence.exact₃ T hT d (d + 1)) (s • x) (by
      rw [Submonoid.smul_def, map_smul]
      exact hs)
  obtain ⟨t, ht⟩ := @h₂ y
  refine ⟨t * s, ?_⟩
  rw [mul_smul, ← hy, Submonoid.smul_def, ← map_smul]
  exact (congrArg _ ht).trans (map_zero _)

end Cohomology

variable {A : Type u} [CommRing A]

section ScalarCone

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- The square of a scalar `a` annihilates the cohomology of any cone of multiplication by `a`. -/
theorem isTorsionBy_sq_homologyFunctor_obj_of_distTriang_smul
    {X C : DerivedCategory (ModuleCat.{u} A)}
    (a : A) {g : X ⟶ C} {h : C ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (a • 𝟙 X) g h ∈ distTriang _) (d : ℤ) :
    Module.IsTorsionBy A ((homologyFunctor (ModuleCat A) d).obj C) (a ^ 2) := by
  -- Both maps adjacent to the cohomology of the cone have images killed by `a`.
  let T := Triangle.mk (a • 𝟙 X) g h
  let F := homologyFunctor (ModuleCat A) d
  have hg : a • F.map g = 0 := by
    have he := congrArg F.map (comp_distTriang_mor_zero₁₂ T hT)
    simpa [T, F.map_comp, F.map_smul, Linear.smul_comp] using he
  have hδ : a • HomologySequence.δ T d (d + 1) = 0 := by
    have he := HomologySequence.δ_comp T hT d (d + 1)
    simpa [T, Functor.map_smul, Linear.comp_smul] using he
  intro x
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (HomologySequence.exact₃ T hT d (d + 1)) (a • x) (by
      rw [map_smul]
      simpa using congrArg (fun k ↦ k.hom x) hδ)
  rw [pow_two, mul_smul, ← hy]
  simpa [T, F] using congrArg (fun k ↦ k y) hg

end ScalarCone

variable [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- A map from a compact object `E` to an object `N` whose cohomology is power torsion for
every entry of a finite family factors through a compact object with the same torsion condition.
If cones of morphisms between objects satisfying `P` can be chosen to satisfy `P`, and `E`
satisfies `P`, the intermediate object can also be taken to satisfy `P`. -/
theorem IsCompactForCoproducts.factorsThrough_of_isTorsion'
    {E N : DerivedCategory (ModuleCat.{u} A)} (hE : IsCompactForCoproducts E)
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} A))) [P.IsTriangulatedClosed₃]
    (hP : P E) {r : ℕ} (f : Fin r → A)
    (hN : ∀ (i : Fin r) (d : ℤ), Module.IsTorsion'
      ((homologyFunctor (ModuleCat A) d).obj N) (Submonoid.powers (f i))) (φ : E ⟶ N) :
    ObjectProperty.FactorsThrough (fun C ↦ P C ∧ IsCompactForCoproducts C ∧
      ∀ (i : Fin r) (d : ℤ), Module.IsTorsion'
        ((homologyFunctor (ModuleCat A) d).obj C) (Submonoid.powers (f i))) φ := by
  induction r with
  | zero =>
    exact (ObjectProperty.factorsThrough_iff _ _).2
      ⟨E, ⟨hP, hE, fun i ↦ Fin.elim0 i⟩, 𝟙 E, φ, (Category.id_comp _).symm⟩
  | succ r ih =>
    obtain ⟨D, ⟨hPD, hD, hDtor⟩, α, β, hφ⟩ :=
      (ObjectProperty.factorsThrough_iff _ _).1
        (ih (f ∘ Fin.castSucc) (fun i ↦ hN i.castSucc))
    obtain ⟨m, hm⟩ := hD.exists_pow_smul_eq_zero (f (Fin.last r)) (hN (Fin.last r)) β
    obtain ⟨C, hPC, g, h, hT⟩ := P.distinguished_cocone_triangle
      (f (Fin.last r) ^ m • 𝟙 D) hPD hPD
    obtain ⟨γ, hβ⟩ := (Triangle.mk (f (Fin.last r) ^ m • 𝟙 D) g h).yoneda_exact₂ hT β
      (by simpa [Linear.smul_comp] using hm)
    refine (ObjectProperty.factorsThrough_iff _ _).2
      ⟨C, ⟨hPC, IsCompactForCoproducts.of_distTriang₃ hT hD hD, ?_⟩, α ≫ g, γ, ?_⟩
    · intro i d
      induction i using Fin.lastCases with
      | last =>
        refine (Submodule.isTorsion'_powers_iff _).2 fun x ↦ ⟨m * 2, ?_⟩
        rw [pow_mul]
        exact isTorsionBy_sq_homologyFunctor_obj_of_distTriang_smul _ hT d (x := x)
      | cast i =>
        exact isTorsion'_homologyFunctor_obj₃ hT _ d (hDtor i d) (hDtor i (d + 1))
    · rw [hφ, hβ, Triangle.mk_mor₂, Category.assoc]

/-- A map from a compact object to an object with power torsion cohomology for each entry
of a finite family factors through a compact object with that cohomological support. -/
theorem IsCompactForCoproducts.factorsThrough_compact_of_isTorsion'
    {E N : DerivedCategory (ModuleCat.{u} A)} (hE : IsCompactForCoproducts E)
    {r : ℕ} (f : Fin r → A)
    (hN : ∀ (i : Fin r) (d : ℤ), Module.IsTorsion'
      ((homologyFunctor (ModuleCat A) d).obj N) (Submonoid.powers (f i))) (φ : E ⟶ N) :
    ObjectProperty.FactorsThrough (fun C ↦ IsCompactForCoproducts C ∧
      ∀ (i : Fin r) (d : ℤ), Module.IsTorsion'
        ((homologyFunctor (ModuleCat A) d).obj C) (Submonoid.powers (f i))) φ :=
  (hE.factorsThrough_of_isTorsion' (compactAlong (𝟭 _)) ((compactAlong_id_iff E).2 hE)
    f hN φ).mono fun _ h ↦ h.2

end TauCeti
