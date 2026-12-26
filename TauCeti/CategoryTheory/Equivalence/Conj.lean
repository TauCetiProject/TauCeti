/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence

/-!
# Functors conjugated by equivalences

Let `E : C₁ ≌ D₁` and `E' : C₂ ≌ D₂` be equivalences and let `R : C₁ ⥤ C₂` be a functor. The
conjugate `E.inverse ⋙ R ⋙ E'.functor : D₁ ⥤ D₂` agrees with `R` on the objects and morphisms that
come from `C₁`, up to the unit of `E`. This file states this for morphisms.

## Main declarations

* `CategoryTheory.Equivalence.inverse_comp_comp_functor_map_conj`: the conjugate functor sends
  `E.functor.map ψ` to `E'.functor.map (R.map ψ)`, up to the unit of `E` and given isomorphisms
  out of the images under `R`.
-/

public section

namespace CategoryTheory.Equivalence

variable {C₁ D₁ C₂ D₂ : Type*} [Category* C₁] [Category* D₁] [Category* C₂] [Category* D₂]

/-- Let `R : C₁ ⥤ C₂` be a functor, `E : C₁ ≌ D₁` and `E' : C₂ ≌ D₂` equivalences, and `ρ` and `σ`
isomorphisms from `R.obj a` to `a'` and from `R.obj b` to `b'`. The unit of `E` and these
isomorphisms identify the values of `E.inverse ⋙ R ⋙ E'.functor` at `E.functor.obj a` and
`E.functor.obj b` with `E'.functor.obj a'` and `E'.functor.obj b'`. Under these identifications,
the image of `E.functor.map ψ` is the image under `E'.functor` of `ρ.inv ≫ R.map ψ ≫ σ.hom`. -/
lemma inverse_comp_comp_functor_map_conj (E : C₁ ≌ D₁) (E' : C₂ ≌ D₂) (R : C₁ ⥤ C₂) {a b : C₁}
    {a' b' : C₂} (ρ : R.obj a ≅ a') (σ : R.obj b ≅ b') (ψ : a ⟶ b) :
    (E'.functor.mapIso (R.mapIso (E.unitIso.app a).symm ≪≫ ρ)).inv ≫
        (E.inverse ⋙ R ⋙ E'.functor).map (E.functor.map ψ) ≫
        (E'.functor.mapIso (R.mapIso (E.unitIso.app b).symm ≪≫ σ)).hom =
      E'.functor.map (ρ.inv ≫ R.map ψ ≫ σ.hom) := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Functor.comp_map, Equivalence.inv_fun_map, ← Functor.map_comp,
    Category.assoc, Iso.app_hom, Iso.app_inv]
  simp [Equivalence.unit, Equivalence.unitInv]

end CategoryTheory.Equivalence
