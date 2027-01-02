/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.Algebra.Category.ModuleCat.End

/-!
# Determinants of endomorphisms acting on morphism modules

Let `C` be an `R`-linear category over a commutative ring `R`. An endomorphism `a` of an object `X`
acts on the module `S ⟶ X`, for each object `S`, by composition,
`CategoryTheory.Linear.rightComp`, and on the module `X ⟶ S` by `CategoryTheory.Linear.leftComp`.
The determinants are invariant under conjugation by an isomorphism `X ≅ Y` and multiplicative in
`a`. For every functor to modules the invariance is `CategoryTheory.Functor.det_map_conj`.

If these modules have no finite basis, the determinants are `1` by the convention of
`LinearMap.det`, and the statements hold trivially.

## Main results

* `CategoryTheory.Linear.det_rightComp_conj` and `CategoryTheory.Linear.det_leftComp_conj`:
  composition with conjugate endomorphisms has the same determinant on the morphisms from `S`, and
  on the morphisms to `S`;
* `CategoryTheory.Linear.det_rightComp_comp` and `CategoryTheory.Linear.det_leftComp_comp`: the
  determinant of composition with an endomorphism, on the morphisms from `S` and on the morphisms
  to `S`, is multiplicative.
-/

public section

universe w v u

namespace CategoryTheory.Linear

variable (R : Type w) [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear R C] (S : C)

/-- In an `R`-linear category, compositions with conjugate endomorphisms have the same determinant
on the morphisms from `S`. -/
theorem det_rightComp_conj {X Y : C} (e : X ≅ Y) (a : Y ⟶ Y) :
    LinearMap.det (rightComp R S (e.hom ≫ a ≫ e.inv)) = LinearMap.det (rightComp R S a) := by
  -- The value of `(linearCoyoneda R C).obj (.op S)` at `X` is by definition the module `S ⟶ X`.
  simpa only [linearCoyoneda_obj_map, ModuleCat.hom_ofHom] using
    ((linearCoyoneda R C).obj (.op S)).det_map_conj e a

/-- In an `R`-linear category, the determinant of the composition with an endomorphism, on the
morphisms from `S`, is multiplicative. -/
theorem det_rightComp_comp {X : C} (a b : X ⟶ X) :
    LinearMap.det (rightComp R S (a ≫ b)) =
      LinearMap.det (rightComp R S a) * LinearMap.det (rightComp R S b) := by
  rw [mul_comm, ← LinearMap.det_comp]
  congr 1
  ext f
  simp

/-- In an `R`-linear category, compositions with conjugate endomorphisms have the same determinant
on the morphisms to `S`. -/
theorem det_leftComp_conj {X Y : C} (e : X ≅ Y) (a : Y ⟶ Y) :
    LinearMap.det (leftComp R S (e.hom ≫ a ≫ e.inv)) = LinearMap.det (leftComp R S a) := by
  rw [← LinearMap.det_conj (leftComp R S a) (homCongr R e.symm (Iso.refl S))]
  congr 1
  ext f
  simp [homCongr_apply, homCongr_symm_apply]

/-- In an `R`-linear category, the determinant of the composition with an endomorphism, on the
morphisms to `S`, is multiplicative. -/
theorem det_leftComp_comp {X : C} (a b : X ⟶ X) :
    LinearMap.det (leftComp R S (a ≫ b)) =
      LinearMap.det (leftComp R S a) * LinearMap.det (leftComp R S b) := by
  rw [← LinearMap.det_comp]
  congr 1
  ext f
  simp

end CategoryTheory.Linear
