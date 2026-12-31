/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Galois.Basic
import Mathlib.CategoryTheory.Galois.Full

/-!
# Morphisms and natural isomorphisms from equivariant maps of fibres

Let `D` be a Galois category, with fibre functor `F`. A map of fibres `F.obj X ⟶ F.obj Y` which
commutes with the action of the fundamental group `Aut F` is the image of a morphism `X ⟶ Y`
(`CategoryTheory.PreGaloisCategory.exists_map_eq_of_comm`).

Consequently, for functors `P Q : C ⥤ D`, a natural isomorphism `ε : P ⋙ F ≅ Q ⋙ F` is the image
of a natural isomorphism `P ≅ Q` exactly when conjugation by `ε` carries the homomorphism
`Aut F →* Aut (P ⋙ F)` to the homomorphism `Aut F →* Aut (Q ⋙ F)`
(`CategoryTheory.PreGaloisCategory.exists_isoWhiskerRight_eq_iff`). For the base change functors
`P` and `Q` of finite étale schemes along two morphisms, `ε` is an étale path between the images of
a geometric point, and the condition says that it intertwines the two homomorphisms of étale
fundamental groups.

## References

* A. Grothendieck, *SGA 1*, Exposé V, §§4–6.
-/

public section

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [PreGaloisCategory D]
  (F : D ⥤ FintypeCat.{w}) [FiberFunctor F]

/-- **A map of fibres which commutes with the fundamental group comes from a morphism.** -/
theorem exists_map_eq_of_comm {X Y : D} (g : F.obj X ⟶ F.obj Y)
    (hg : ∀ σ : Aut F, σ.asIso.hom.app X ≫ g = g ≫ σ.asIso.hom.app Y) :
    ∃ f : X ⟶ Y, F.map f = g := by
  have : GaloisCategory D := ⟨F ⋙ FintypeCat.uSwitch, inferInstance⟩
  -- The action map `ρ σ` of `(functorToAction F).obj X` is `σ.asIso.hom.app X` by the definitions
  -- of `functorToAction`, `Action.FintypeCat.ofMulAction` and the action of `Aut F` on `F.obj X`.
  -- Mathlib has no lemma for this. So `hg` is the equivariance condition `Action.Hom.comm`.
  let g' : (functorToAction F).obj X ⟶ (functorToAction F).obj Y := ⟨g, hg⟩
  exact ⟨(functorToAction F).preimage g', by
    rw [← functorToAction_map, Functor.map_preimage]⟩

omit [PreGaloisCategory D] [FiberFunctor F] in
/-- Conjugation by `ε : P ⋙ F ≅ Q ⋙ F` carries the automorphism of `P ⋙ F` given by `σ` to the
automorphism of `Q ⋙ F` given by `σ` exactly when the components of `ε` commute with `σ`. -/
private theorem conjAut_mapAut_eq_iff {P Q : C ⥤ D} (ε : P ⋙ F ≅ Q ⋙ F) (σ : Aut F) :
    ε.conjAut (((Functor.whiskeringLeft C D _).obj P).mapAut F σ) =
        ((Functor.whiskeringLeft C D _).obj Q).mapAut F σ ↔
      ∀ X, σ.asIso.hom.app (P.obj X) ≫ ε.hom.app X =
        ε.hom.app X ≫ σ.asIso.hom.app (Q.obj X) := by
  have hσ (R : C ⥤ D) (X : C) :
      (((Functor.whiskeringLeft C D _).obj R).mapAut F σ).asIso.hom.app X =
        σ.asIso.hom.app (R.obj X) := by
    simp only [Functor.mapAut_apply_asIso, Functor.mapIso_hom, Functor.whiskeringLeft_obj_map,
      Functor.whiskerLeft_app]
  have hP (X : C) : (ε.conjAut (((Functor.whiskeringLeft C D _).obj P).mapAut F σ)).asIso.hom.app X
      = ε.inv.app X ≫ σ.asIso.hom.app (P.obj X) ≫ ε.hom.app X := by
    simp only [Iso.conjAut_apply, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, hσ]
  refine ⟨fun h X ↦ ?_, fun h ↦ ?_⟩
  · rw [← hσ Q, ← h, hP, Iso.hom_inv_id_app_assoc]
  · ext X : 4
    rw [hP, hσ, h, Iso.inv_hom_id_app_assoc]

/-- **Natural isomorphisms from equivariant isomorphisms of fibres.** Let `P Q : C ⥤ D` be functors
to a Galois category with fibre functor `F`. An isomorphism `ε : P ⋙ F ≅ Q ⋙ F` is the image of an
isomorphism `P ≅ Q` exactly when conjugation by `ε` carries the homomorphism
`Aut F →* Aut (P ⋙ F)` given by `P` to the one given by `Q`. -/
theorem exists_isoWhiskerRight_eq_iff {P Q : C ⥤ D} (ε : P ⋙ F ≅ Q ⋙ F) :
    (∃ θ : P ≅ Q, Functor.isoWhiskerRight θ F = ε) ↔
      ∀ σ : Aut F, ε.conjAut (((Functor.whiskeringLeft C D _).obj P).mapAut F σ) =
        ((Functor.whiskeringLeft C D _).obj Q).mapAut F σ := by
  constructor
  · rintro ⟨θ, rfl⟩ σ
    exact (conjAut_mapAut_eq_iff F _ σ).2 fun X ↦ by simp
  · intro h
    choose f hf using fun X ↦ exists_map_eq_of_comm F (ε.hom.app X) fun σ ↦
      (conjAut_mapAut_eq_iff F ε σ).1 (h σ) X
    have (X : C) : IsIso (f X) := by
      have : IsIso (F.map (f X)) := by
        rw [hf]
        infer_instance
      exact isIso_of_reflects_iso (f X) F
    refine ⟨NatIso.ofComponents (fun X ↦ asIso (f X)) fun {X Y} g ↦ F.map_injective ?_, ?_⟩
    · simpa [hf] using ε.hom.naturality g
    · ext X : 3
      simp [hf]

end CategoryTheory.PreGaloisCategory
