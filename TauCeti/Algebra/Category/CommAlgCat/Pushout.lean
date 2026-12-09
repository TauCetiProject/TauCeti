/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Pushouts of commutative algebras are pushouts of commutative rings

A pushout square in `CommAlgCat R` stays a pushout square in `CommRingCat` after forgetting the
`R`-algebra structures (`CommAlgCat.isPushout_forget₂`). A cocone of commutative rings over a span
of `R`-algebras is an `R`-algebra cocone for the `R`-algebra structure on its vertex induced by
either leg, since both legs agree on the image of `R`. Together with Mathlib's
`CommRingCat.isPushout_iff_isPushout`, a pushout square in `CommAlgCat R` therefore satisfies
`Algebra.IsPushout` for the algebra structures given by its maps.
-/

public section

universe v u

open CategoryTheory

namespace CommAlgCat

open Limits

variable {R : Type u} [CommRing R] {A B C D : CommAlgCat.{v} R} {φ : A ⟶ B} {ψ : A ⟶ C}
  {φ' : B ⟶ D} {ψ' : C ⟶ D}

/-- An `R`-algebra structure on the vertex of a pushout cocone of commutative rings over a span
of `R`-algebras, through the first leg. -/
private noncomputable abbrev coconeAlgebra
    (s : PushoutCocone ((forget₂ _ CommRingCat).map φ) ((forget₂ _ CommRingCat).map ψ)) :
    Algebra R s.pt :=
  (s.inl.hom.comp (algebraMap R B)).toAlgebra

/-- The forgetful functor from commutative `R`-algebras to commutative rings preserves pushout
squares: a ring cocone over the span becomes an `R`-algebra cocone through either leg. -/
theorem isPushout_forget₂ (h : IsPushout φ ψ φ' ψ') :
    IsPushout ((forget₂ _ CommRingCat).map φ) ((forget₂ _ CommRingCat).map ψ)
      ((forget₂ _ CommRingCat).map φ') ((forget₂ _ CommRingCat).map ψ') := by
  have hw : (forget₂ _ CommRingCat).map φ ≫ (forget₂ _ CommRingCat).map φ' =
      (forget₂ _ CommRingCat).map ψ ≫ (forget₂ _ CommRingCat).map ψ' := by
    rw [← Functor.map_comp, ← Functor.map_comp, h.w]
  let lift (s : PushoutCocone ((forget₂ _ CommRingCat).map φ) ((forget₂ _ CommRingCat).map ψ)) :
      D ⟶ (letI := coconeAlgebra s; CommAlgCat.of R s.pt) := by
    let _ := coconeAlgebra s
    have hr (r : R) : s.inr.hom (algebraMap R C r) = s.inl.hom (algebraMap R B r) := by
      rw [← ψ.hom.commutes, ← φ.hom.commutes]
      exact (congr($(s.condition).hom (algebraMap R A r))).symm
    exact h.desc (CommAlgCat.ofHom { toRingHom := s.inl.hom, commutes' := fun _ ↦ rfl })
      (CommAlgCat.ofHom { toRingHom := s.inr.hom, commutes' := hr })
      (by ext x; exact congr($(s.condition).hom x))
  refine .of_isColimit (c := PushoutCocone.mk _ _ hw)
    (PushoutCocone.IsColimit.mk _ (fun s ↦ (forget₂ _ CommRingCat).map (lift s)) ?_ ?_ ?_)
  · intro s
    let _ := coconeAlgebra s
    rw [← Functor.map_comp]
    exact congrArg (forget₂ _ CommRingCat).map (h.inl_desc _ _ _)
  · intro s
    let _ := coconeAlgebra s
    rw [← Functor.map_comp]
    exact congrArg (forget₂ _ CommRingCat).map (h.inr_desc _ _ _)
  · intro s m h₁ h₂
    let _ := coconeAlgebra s
    let m' : D ⟶ CommAlgCat.of R s.pt := CommAlgCat.ofHom
      { toRingHom := m.hom, commutes' := fun r ↦ by
          rw [← φ'.hom.commutes]
          exact congr($(h₁).hom (algebraMap R B r)) }
    have hm : m' = lift s := h.hom_ext
      (by rw [h.inl_desc]; ext x; exact congr($(h₁).hom x))
      (by rw [h.inr_desc]; ext x; exact congr($(h₂).hom x))
    exact congrArg (forget₂ _ CommRingCat).map hm

end CommAlgCat
