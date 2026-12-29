/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.LinearAlgebra.Pi.Retract

/-!
# Additive functors on finitely generated projective modules

Let `F` be an additive functor from `R`-modules to a preadditive category. The identity of a
finitely generated projective module `P` is a finite sum of maps `P ⟶ R ⟶ P`, so the identity of
`F(P)` is a finite sum of maps factoring through `F(R)`. Hence `F(P)` has no nonzero morphism from
an object `T` as soon as `F(R)` has none
(`CategoryTheory.Functor.hom_obj_eq_zero_of_finite_of_projective`). No exactness of `F` is needed.
-/

public section

universe u

namespace CategoryTheory.Functor

/-- An additive functor `F` on `R`-modules sends every finitely generated projective module to an
object without nonzero morphisms from `T`, as soon as this holds for `F(R)`. -/
theorem hom_obj_eq_zero_of_finite_of_projective {R : Type u} [Ring R] {C : Type*} [Category* C]
    [Preadditive C] (F : ModuleCat.{u} R ⥤ C) [F.Additive] {T : C}
    (h : ∀ φ : T ⟶ F.obj (ModuleCat.of R R), φ = 0) (P : ModuleCat.{u} R) [Module.Finite R P]
    [Module.Projective R P] (φ : T ⟶ F.obj P) : φ = 0 := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  have hid : 𝟙 P = ∑ i : Fin n, ModuleCat.ofHom (LinearMap.proj i ∘ₗ g) ≫
      ModuleCat.ofHom (f ∘ₗ LinearMap.single R (fun _ ↦ R) i) := by
    apply ModuleCat.hom_ext
    simpa [LinearMap.comp_assoc] using (LinearMap.sum_comp_eq_id_of_comp_eq_id hfg).symm
  rw [← Category.comp_id φ, ← F.map_id, hid, F.map_sum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [F.map_comp, ← Category.assoc, h (φ ≫ F.map _), Limits.zero_comp]

end CategoryTheory.Functor
