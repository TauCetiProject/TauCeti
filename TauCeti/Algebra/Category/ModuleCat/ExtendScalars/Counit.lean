/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars

/-!
# The counit of extension of scalars and the coherence isomorphisms

For a morphism of commutative rings `f : R →+* S`, the monoidal counit
`Functor.OplaxMonoidal.η (extendScalars f) : S ⊗_R R ⟶ S` sends `s ⊗ r` to `f r * s`
(`ModuleCat.extendScalars_η_tmul`). Along a ring morphism `f₁₃ = f₂₃.comp f₁₂`, this counit is the
composite of the counits of the two extensions of scalars through `ModuleCat.extendScalarsComp'`
(`ModuleCat.extendScalars_η_eq_comp`), by the monoidality of `extendScalarsComp'`.

The components of `ModuleCat.extendScalarsComp'` and `ModuleCat.extendScalarsId'` are those of
Mathlib's `ModuleCat.extendScalarsComp` and `ModuleCat.extendScalarsId` after transport along the
equality of ring morphisms (`ModuleCat.extendScalarsComp'_hom_app`,
`ModuleCat.extendScalarsId'_hom_app`), and their inverses satisfy the cocycle and unit
conditions of a pseudofunctor in component form (`ModuleCat.extendScalarsComp'_assoc_inv_app`,
`ModuleCat.extendScalarsComp'_comp_id_inv_app`), with ring morphisms only propositionally equal to
the composites.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped ChangeOfRings

universe u

namespace ModuleCat

section Counit

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- The monoidal counit `Functor.OplaxMonoidal.η (extendScalars f)` sends `s ⊗ₜ r` to `f r * s`. -/
@[simp]
theorem extendScalars_η_tmul (s : S) (r : R) :
    η (extendScalars.{u, u, u} f) (s ⊗ₜ[R, f] (r : 𝟙_ (ModuleCat.{u} R))) = f r * s :=
  letI := f.toAlgebra
  (ConcreteCategory.congr_hom (extendScalars_η f) _).trans
    (TensorProduct.AlgebraTensorModule.rid_tmul S r s)

end Counit

variable {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
  (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (f₁₃ : R₁ →+* R₃) (h : f₁₃ = f₂₃.comp f₁₂)

/-- A component of `extendScalarsComp'` is a component of `extendScalarsComp`, after transport
along the equality of ring morphisms. -/
theorem extendScalarsComp'_hom_app (M : ModuleCat.{u} R₁) :
    (extendScalarsComp' f₁₂ f₂₃ f₁₃ h).hom.app M =
      eqToHom (by rw [h]) ≫ (extendScalarsComp f₁₂ f₂₃).hom.app M := by
  subst h
  simp

/-- A component of `extendScalarsId'` is a component of `extendScalarsId`, after transport along
the equality of ring morphisms. -/
theorem extendScalarsId'_hom_app {f₂₂ : R₂ →+* R₂} (hf₂₂ : f₂₂ = RingHom.id R₂)
    (M : ModuleCat.{u} R₂) :
    (extendScalarsId' hf₂₂).hom.app M =
      eqToHom (by rw [hf₂₂]) ≫ (extendScalarsId R₂).hom.app M := by
  subst hf₂₂
  simp

/-- The counit `S ⊗_R R ⟶ S` of extension of scalars along `f₁₃ = f₂₃.comp f₁₂` is the composite
of the counits of the two extensions of scalars, through `extendScalarsComp'`. -/
theorem extendScalars_η_eq_comp :
    η (extendScalars f₁₃) = (extendScalarsComp' f₁₂ f₂₃ f₁₃ h).hom.app (𝟙_ _) ≫
      (extendScalars f₂₃).map (η (extendScalars f₁₂)) ≫ η (extendScalars f₂₃) := by
  have hε := NatTrans.IsMonoidal.unit (τ := (extendScalarsComp' f₁₂ f₂₃ f₁₃ h).hom)
  rw [Functor.LaxMonoidal.comp_ε] at hε
  rw [← cancel_epi (ε (extendScalars f₁₃)), Functor.Monoidal.ε_η, reassoc_of% hε]
  simp

section Coherence

variable {R₄ : Type u} [CommRing R₄]

/-- The cocycle condition for the inverses of the isomorphisms `extendScalarsComp'`, along three
composable ring morphisms `R₁ → R₂ → R₃ → R₄` and ring morphisms propositionally equal to their
composites. -/
theorem extendScalarsComp'_assoc_inv_app (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (f₃₄ : R₃ →+* R₄)
    (f₁₃ : R₁ →+* R₃) (f₂₄ : R₂ →+* R₄) (f₁₄ f₁₄' : R₁ →+* R₄) (h₁₃ : f₁₃ = f₂₃.comp f₁₂)
    (h₂₄ : f₂₄ = f₃₄.comp f₂₃) (h₁₄ : f₁₄ = f₂₄.comp f₁₂) (h₁₄' : f₁₄' = f₃₄.comp f₁₃)
    (N : ModuleCat.{u} R₁) :
    (extendScalarsComp' f₁₂ f₂₄ f₁₄ h₁₄).inv.app N =
      (extendScalarsComp' f₂₃ f₃₄ f₂₄ h₂₄).hom.app ((extendScalars f₁₂).obj N) ≫
        (extendScalars f₃₄).map ((extendScalarsComp' f₁₂ f₂₃ f₁₃ h₁₃).inv.app N) ≫
          (extendScalarsComp' f₁₃ f₃₄ f₁₄' h₁₄').inv.app N ≫
            eqToHom (by rw [h₁₄, h₁₄', h₂₄, h₁₃]; rfl) := by
  subst h₁₃ h₂₄ h₁₄ h₁₄'
  have := NatTrans.congr_app (extendScalars_assoc f₁₂ f₂₃ f₃₄) N
  simp only [extendScalarsComp'_rfl, eqToHom_refl, Category.comp_id]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.comp_id] at this
  rw [← cancel_epi ((extendScalarsComp f₁₂ (f₃₄.comp f₂₃)).hom.app N), Iso.hom_inv_id_app,
    ← reassoc_of% this]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.hom_inv_id_app]
  -- `(f₃₄.comp f₂₃).comp f₁₂` and `f₃₄.comp (f₂₃.comp f₁₂)` are equal by `RingHom.comp_assoc`,
  -- which is `rfl`.
  rfl

/-- The unit condition for the inverses of the isomorphisms `extendScalarsComp'`: along a ring
endomorphism equal to the identity, it is the unitor `extendScalarsId'`. -/
theorem extendScalarsComp'_comp_id_inv_app (f₁₂ : R₁ →+* R₂) (f₂₂ : R₂ →+* R₂) (f₁₂' : R₁ →+* R₂)
    (hf₂₂ : f₂₂ = RingHom.id R₂) (h : f₁₂' = f₂₂.comp f₁₂) (N : ModuleCat.{u} R₁) :
    (extendScalarsComp' f₁₂ f₂₂ f₁₂' h).inv.app N =
      (extendScalarsId' hf₂₂).hom.app ((extendScalars f₁₂).obj N) ≫
        eqToHom (by rw [h, hf₂₂]; rfl) := by
  subst h hf₂₂
  have := NatTrans.congr_app (extendScalars_comp_id f₁₂) N
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    NatTrans.id_app] at this
  simp only [extendScalarsComp'_rfl, extendScalarsId'_rfl, eqToHom_refl, Category.comp_id]
  rw [← cancel_epi ((extendScalarsComp f₁₂ (RingHom.id R₂)).hom.app N), Iso.hom_inv_id_app]
  exact this.symm

end Coherence

end ModuleCat
