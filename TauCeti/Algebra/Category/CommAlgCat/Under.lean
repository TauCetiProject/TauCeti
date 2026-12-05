/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Algebra maps under an algebra in `CommAlgCat`

Let `A` and `B` be commutative `R`-algebras with `B` an `A`-algebra, and let `C` be an `R`-algebra
and an `A`-algebra compatibly. Then `A`-algebra maps `B →ₐ[A] C` are the same as morphisms
`B ⟶ C` in `CommAlgCat R` whose composite with the structure map `A ⟶ B` is the structure map
`A ⟶ C`.

## Main declarations

* `CommAlgCat.ofHom_comp_ofHom_restrictScalars`: an `A`-algebra map is a morphism under `A`.
* `CommAlgCat.algHomOfComp`: a morphism under `A` is an `A`-algebra map.
-/

public section

open CategoryTheory

universe u v

namespace CommAlgCat

variable {R : Type u} [CommRing R] {A B : CommAlgCat.{v} R} [Algebra A B] [IsScalarTower R A B]
  {C : Type v} [CommRing C] [Algebra R C] [Algebra A C] [IsScalarTower R A C]

/-- An `A`-algebra map `B →ₐ[A] C` is a morphism `B ⟶ C` of `R`-algebras under `A`. -/
lemma ofHom_comp_ofHom_restrictScalars (g : B →ₐ[A] C) :
    ofHom (IsScalarTower.toAlgHom R A B) ≫ ofHom (g.restrictScalars R) =
      ofHom (IsScalarTower.toAlgHom R A C) := by
  ext a
  exact g.commutes a

/-- A morphism `B ⟶ C` of `R`-algebras under `A` is an `A`-algebra map. -/
def algHomOfComp (h : B ⟶ of R C)
    (hh : ofHom (IsScalarTower.toAlgHom R A B) ≫ h = ofHom (IsScalarTower.toAlgHom R A C)) :
    B →ₐ[A] C :=
  { toRingHom := h.hom.toRingHom, commutes' := fun a ↦ congr_arg (fun k ↦ k.hom a) hh }

@[simp]
lemma algHomOfComp_apply (h : B ⟶ of R C)
    (hh : ofHom (IsScalarTower.toAlgHom R A B) ≫ h = ofHom (IsScalarTower.toAlgHom R A C))
    (b : B) : algHomOfComp h hh b = h b :=
  (rfl)

@[simp]
lemma ofHom_restrictScalars_algHomOfComp (h : B ⟶ of R C)
    (hh : ofHom (IsScalarTower.toAlgHom R A B) ≫ h = ofHom (IsScalarTower.toAlgHom R A C)) :
    ofHom ((algHomOfComp h hh).restrictScalars R) = h :=
  (rfl)

@[simp]
lemma algHomOfComp_ofHom_restrictScalars (g : B →ₐ[A] C) :
    algHomOfComp (ofHom (g.restrictScalars R)) (ofHom_comp_ofHom_restrictScalars g) = g :=
  (rfl)

end CommAlgCat
