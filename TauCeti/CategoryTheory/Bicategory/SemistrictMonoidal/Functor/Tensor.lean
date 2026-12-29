/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Functor
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Tensor.Basic

/-!
# Preservation of Gray tensor comparisons

A structure-preserving map preserves the identity and composition comparisons of the
binary tensor. In the composition comparison the strictness transports surround the
whiskered tensorator, which the map preserves by its tensorator axiom.

## References

* John C. Baez and Martin Neuchl, *Higher-Dimensional Algebra I: Braided Monoidal
  2-Categories*, Definition 2 and Lemmas 3–4: the Gray crossing convention used in the
  composition comparison.
-/

public section

namespace TauCeti.SemistrictMonoidalFunctor

open CategoryTheory Bicategory SemistrictMonoidal

variable {B C : Type*} [Bicategory B] [Bicategory C] [SemistrictMonoidal B] [SemistrictMonoidal C]

variable (F : SemistrictMonoidalFunctor B C)

private theorem map₂_whiskered_tensorator {a b c d e h : B}
    (f₁ : a ⟶ b) (f₂ : b ⟶ c) (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    F.map₂ (tensorLeftMap a g₁ ◁ ((tensorator f₁ g₂).hom ▷ tensorRightMap f₂ h)) ≍
      tensorLeftMap (F.obj a) (F.map g₁) ◁
        ((tensorator (F.map f₁) (F.map g₂)).hom ▷ tensorRightMap (F.map f₂) (F.obj h)) := by
  have right := F.toStrictPseudofunctor.map₂_whisker_right_heq
    (tensorator f₁ g₂).hom (tensorRightMap f₂ h)
  have right' := whiskerRight_heq (F.obj_tensorObj a e) (F.obj_tensorObj b h)
    (F.obj_tensorObj c h)
    (F.map_tensorLeftMap_comp_tensorRightMap f₁ g₂)
    (F.map_tensorRightMap_comp_tensorLeftMap f₁ g₂)
    (F.map_tensorRightMap f₂ h) (F.map₂_tensorator_hom f₁ g₂)
  have source := heq_comp (F.obj_tensorObj a e) (F.obj_tensorObj b h) (F.obj_tensorObj c h)
    (F.map_tensorLeftMap_comp_tensorRightMap f₁ g₂) (F.map_tensorRightMap f₂ h)
  have target := heq_comp (F.obj_tensorObj a e) (F.obj_tensorObj b h) (F.obj_tensorObj c h)
    (F.map_tensorRightMap_comp_tensorLeftMap f₁ g₂) (F.map_tensorRightMap f₂ h)
  refine (F.toStrictPseudofunctor.map₂_whisker_left_heq _ _).trans ?_
  refine whiskerLeft_heq (F.obj_tensorObj a d) (F.obj_tensorObj a e) (F.obj_tensorObj c h)
    (F.map_tensorLeftMap a g₁) ?_ ?_ (right.trans right')
  · rw [F.map_comp]
    exact source
  · rw [F.map_comp]
    exact target

/-- The forward binary composition comparison is preserved, up to its boundary transports. -/
theorem map₂_tensorMapComp_hom_heq {a b c d e h : B}
    (f₁ : a ⟶ b) (f₂ : b ⟶ c) (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    F.map₂ (tensorMapComp f₁ f₂ g₁ g₂).hom ≍
      (tensorMapComp (F.map f₁) (F.map f₂) (F.map g₁) (F.map g₂)).hom := by
  have forward := tensorMapComp_hom_heq f₁ f₂ g₁ g₂
  have target := tensorMapComp_hom_heq (F.map f₁) (F.map f₂) (F.map g₁) (F.map g₂)
  exact (F.toPrelaxFunctorStruct.map₂_congr_heq rfl rfl
    (heq_of_eq (by simp only [tensorLeftMap_comp, tensorRightMap_comp, Strict.assoc]))
    (heq_of_eq (by simp only [Strict.assoc])) forward).trans
      ((F.map₂_whiskered_tensorator f₁ f₂ g₁ g₂).trans target.symm)

/-- The bundled tensor on 1-morphisms commutes with the structure-preserving map. -/
theorem map_tensorPrelaxFunctor_map_heq {a b : B × B} (f : a ⟶ b) :
    F.map (tensorPrelaxFunctor.map f) ≍
      tensorPrelaxFunctor.map
        ((F.map f.1, F.map f.2) : (F.obj a.1, F.obj a.2) ⟶ (F.obj b.1, F.obj b.2)) :=
  (F.map_congr_heq (tensorPrelaxFunctor_obj a) (tensorPrelaxFunctor_obj b)
    (tensorPrelaxFunctor_map f)).trans
      ((F.map_tensorLeftMap_comp_tensorRightMap f.1 f.2).trans
        (tensorPrelaxFunctor_map
          ((F.map f.1, F.map f.2) : (F.obj a.1, F.obj a.2) ⟶ (F.obj b.1, F.obj b.2))).symm)

private theorem map_tensorMapId_source_heq (a b : B) :
    F.map (tensorLeftMap a (𝟙 b) ≫ tensorRightMap (𝟙 a) b) ≍
      tensorLeftMap (F.obj a) (𝟙 (F.obj b)) ≫ tensorRightMap (𝟙 (F.obj a)) (F.obj b) := by
  simpa only [F.map_id] using F.map_tensorLeftMap_comp_tensorRightMap (𝟙 a) (𝟙 b)

private theorem map_tensorMapId_target_heq (a b : B) :
    F.map (𝟙 (a ⊠ b)) ≍ 𝟙 (F.obj a ⊠ F.obj b) := by
  rw [F.map_id]
  exact congr_arg_heq (fun x : C => 𝟙 x) (F.obj_tensorObj a b)

/-- The forward binary identity comparison is preserved up to the tensor object boundaries. -/
theorem map₂_tensorMapId_hom_heq (a b : B) :
    F.map₂ (tensorMapId a b).hom ≍ (tensorMapId (F.obj a) (F.obj b)).hom := by
  rw [tensorMapId_hom, tensorMapId_hom, F.map₂_eqToHom]
  exact (eqToHom_heq_id_cod _ _ _).trans
    ((id₂_heq (F.obj_tensorObj a b) (F.obj_tensorObj a b)
      (F.map_tensorMapId_target_heq a b)).trans (eqToHom_heq_id_cod _ _ _).symm)

/-- The inverse binary identity comparison is preserved up to the tensor object boundaries. -/
theorem map₂_tensorMapId_inv_heq (a b : B) :
    F.map₂ (tensorMapId a b).inv ≍ (tensorMapId (F.obj a) (F.obj b)).inv :=
  Iso.inv_heq_of_hom_heq (D := fun p : C × C => (p.1 ⟶ p.2))
    (i := (F.obj (a ⊠ b), F.obj (a ⊠ b))) (j := (F.obj a ⊠ F.obj b, F.obj a ⊠ F.obj b))
    (F.map₂Iso (tensorMapId a b)) (tensorMapId (F.obj a) (F.obj b))
    (Prod.ext (F.obj_tensorObj a b) (F.obj_tensorObj a b))
    (F.map_tensorMapId_source_heq a b) (F.map_tensorMapId_target_heq a b)
    (F.map₂_tensorMapId_hom_heq a b)

private theorem map_tensorMapComp_source_heq {a b c d e h : B}
    (f₁ : a ⟶ b) (f₂ : b ⟶ c) (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    F.map (tensorLeftMap a (g₁ ≫ g₂) ≫ tensorRightMap (f₁ ≫ f₂) h) ≍
      tensorLeftMap (F.obj a) (F.map g₁ ≫ F.map g₂) ≫
        tensorRightMap (F.map f₁ ≫ F.map f₂) (F.obj h) := by
  simpa only [F.map_comp] using F.map_tensorLeftMap_comp_tensorRightMap (f₁ ≫ f₂) (g₁ ≫ g₂)

private theorem map_tensorMapComp_target_heq {a b c d e h : B}
    (f₁ : a ⟶ b) (f₂ : b ⟶ c) (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    F.map ((tensorLeftMap a g₁ ≫ tensorRightMap f₁ e) ≫
        (tensorLeftMap b g₂ ≫ tensorRightMap f₂ h)) ≍
      (tensorLeftMap (F.obj a) (F.map g₁) ≫ tensorRightMap (F.map f₁) (F.obj e)) ≫
        (tensorLeftMap (F.obj b) (F.map g₂) ≫ tensorRightMap (F.map f₂) (F.obj h)) := by
  rw [F.map_comp]
  exact heq_comp (F.obj_tensorObj a d) (F.obj_tensorObj b e) (F.obj_tensorObj c h)
    (F.map_tensorLeftMap_comp_tensorRightMap f₁ g₁)
    (F.map_tensorLeftMap_comp_tensorRightMap f₂ g₂)

/-- The inverse binary composition comparison is preserved up to its boundary transports. -/
theorem map₂_tensorMapComp_inv_heq {a b c d e h : B}
    (f₁ : a ⟶ b) (f₂ : b ⟶ c) (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    F.map₂ (tensorMapComp f₁ f₂ g₁ g₂).inv ≍
      (tensorMapComp (F.map f₁) (F.map f₂) (F.map g₁) (F.map g₂)).inv :=
  Iso.inv_heq_of_hom_heq (D := fun p : C × C => (p.1 ⟶ p.2))
    (i := (F.obj (a ⊠ d), F.obj (c ⊠ h))) (j := (F.obj a ⊠ F.obj d, F.obj c ⊠ F.obj h))
    (F.map₂Iso (tensorMapComp f₁ f₂ g₁ g₂))
    (tensorMapComp (F.map f₁) (F.map f₂) (F.map g₁) (F.map g₂))
    (Prod.ext (F.obj_tensorObj a d) (F.obj_tensorObj c h))
    (F.map_tensorMapComp_source_heq f₁ f₂ g₁ g₂) (F.map_tensorMapComp_target_heq f₁ f₂ g₁ g₂)
    (F.map₂_tensorMapComp_hom_heq f₁ f₂ g₁ g₂)

/-- The object boundary for transport through the bundled binary tensor. -/
theorem obj_tensorPrelaxFunctor_obj (a : B × B) :
    F.obj (tensorPrelaxFunctor.obj a) =
      tensorPrelaxFunctor.obj (F.obj a.1, F.obj a.2) := by
  rw [tensorPrelaxFunctor_obj, tensorPrelaxFunctor_obj, F.obj_tensorObj]

private theorem map_tensorPrelaxFunctorMapId_components {a : B × B} :
    let a' := (F.obj a.1, F.obj a.2)
    (F.map₂ (tensorPrelaxFunctorMapId a).hom ≍ (tensorPrelaxFunctorMapId a').hom) ∧
      (F.map₂ (tensorPrelaxFunctorMapId a).inv ≍ (tensorPrelaxFunctorMapId a').inv) := by
  have ho := tensorPrelaxFunctor_obj a
  have hi : 𝟙 (tensorPrelaxFunctor.obj a) ≍ 𝟙 (a.1 ⊠ a.2) :=
    congr_arg_heq (fun x : B => 𝟙 x) ho
  have hm := tensorPrelaxFunctor_map (𝟙 a)
  obtain ⟨sourceHom, sourceInv⟩ := tensorPrelaxFunctorMapId_components_heq a
  obtain ⟨targetHom, targetInv⟩ :=
    tensorPrelaxFunctorMapId_components_heq (F.obj a.1, F.obj a.2)
  exact ⟨(F.map₂_congr_heq ho ho hm hi sourceHom).trans
    ((F.map₂_tensorMapId_hom_heq a.1 a.2).trans targetHom.symm),
    (F.map₂_congr_heq ho ho hi hm sourceInv).trans
      ((F.map₂_tensorMapId_inv_heq a.1 a.2).trans targetInv.symm)⟩

private theorem map_tensorPrelaxFunctorMapComp_components {a b c : B × B}
    (f : a ⟶ b) (g : b ⟶ c) :
    let f' : (F.obj a.1, F.obj a.2) ⟶ (F.obj b.1, F.obj b.2) := (F.map f.1, F.map f.2)
    let g' : (F.obj b.1, F.obj b.2) ⟶ (F.obj c.1, F.obj c.2) := (F.map g.1, F.map g.2)
    (F.map₂ (tensorPrelaxFunctorMapComp f g).hom ≍ (tensorPrelaxFunctorMapComp f' g').hom) ∧
      (F.map₂ (tensorPrelaxFunctorMapComp f g).inv ≍ (tensorPrelaxFunctorMapComp f' g').inv) := by
  let f' : (F.obj a.1, F.obj a.2) ⟶ (F.obj b.1, F.obj b.2) := (F.map f.1, F.map f.2)
  let g' : (F.obj b.1, F.obj b.2) ⟶ (F.obj c.1, F.obj c.2) := (F.map g.1, F.map g.2)
  have ha := tensorPrelaxFunctor_obj a
  have hb := tensorPrelaxFunctor_obj b
  have hc := tensorPrelaxFunctor_obj c
  have hs := tensorPrelaxFunctor_map (f ≫ g)
  have ht := heq_comp ha hb hc (tensorPrelaxFunctor_map f) (tensorPrelaxFunctor_map g)
  obtain ⟨sourceHom, sourceInv⟩ := tensorPrelaxFunctorMapComp_components_heq f g
  obtain ⟨targetHom, targetInv⟩ := tensorPrelaxFunctorMapComp_components_heq f' g'
  exact ⟨(F.map₂_congr_heq ha hc hs ht sourceHom).trans
    ((F.map₂_tensorMapComp_hom_heq f.1 g.1 f.2 g.2).trans targetHom.symm),
    (F.map₂_congr_heq ha hc ht hs sourceInv).trans
      ((F.map₂_tensorMapComp_inv_heq f.1 g.1 f.2 g.2).trans targetInv.symm)⟩

/-- The transported 1-morphism of the image tensor agrees with the tensor of the images. -/
theorem map_tensorPrelaxFunctor_map {a b : B × B} (f : a ⟶ b) :
    castHom (F.obj_tensorPrelaxFunctor_obj a) (F.obj_tensorPrelaxFunctor_obj b)
      (F.map (tensorPrelaxFunctor.map f)) =
        tensorPrelaxFunctor.map
          ((F.map f.1, F.map f.2) : (F.obj a.1, F.obj a.2) ⟶ (F.obj b.1, F.obj b.2)) :=
  eq_of_heq ((castHom_heq _ _ _).trans (F.map_tensorPrelaxFunctor_map_heq f))

/-- The source boundary of the bundled tensor identity comparison after object transport. -/
theorem map_tensorPrelaxFunctorMapId_source {a : B × B} :
    castHom (F.obj_tensorPrelaxFunctor_obj a) (F.obj_tensorPrelaxFunctor_obj a)
      (F.map (tensorPrelaxFunctor.map (𝟙 a))) =
        tensorPrelaxFunctor.map (𝟙 (F.obj a.1, F.obj a.2)) := by
  exact (F.map_tensorPrelaxFunctor_map (𝟙 a)).trans
    (congrArg tensorPrelaxFunctor.map (Prod.ext (F.map_id a.1) (F.map_id a.2)))

/-- The target boundary of the bundled tensor identity comparison after object transport. -/
theorem map_tensorPrelaxFunctorMapId_target {a : B × B} :
    castHom (F.obj_tensorPrelaxFunctor_obj a) (F.obj_tensorPrelaxFunctor_obj a)
      (F.map (𝟙 (tensorPrelaxFunctor.obj a))) =
        𝟙 (tensorPrelaxFunctor.obj (F.obj a.1, F.obj a.2)) := by
  rw [F.map_id, castHom_id]

/-- The source boundary of the bundled tensor composition comparison after object transport. -/
theorem map_tensorPrelaxFunctorMapComp_source {a b c : B × B}
    (f : a ⟶ b) (g : b ⟶ c) :
    let f' : (F.obj a.1, F.obj a.2) ⟶ (F.obj b.1, F.obj b.2) := (F.map f.1, F.map f.2)
    let g' : (F.obj b.1, F.obj b.2) ⟶ (F.obj c.1, F.obj c.2) := (F.map g.1, F.map g.2)
    castHom (F.obj_tensorPrelaxFunctor_obj a) (F.obj_tensorPrelaxFunctor_obj c)
      (F.map (tensorPrelaxFunctor.map (f ≫ g))) = tensorPrelaxFunctor.map (f' ≫ g') := by
  exact (F.map_tensorPrelaxFunctor_map (f ≫ g)).trans
    (congrArg tensorPrelaxFunctor.map (Prod.ext (F.map_comp f.1 g.1) (F.map_comp f.2 g.2)))

/-- The target boundary of the bundled tensor composition comparison after object transport. -/
theorem map_tensorPrelaxFunctorMapComp_target {a b c : B × B}
    (f : a ⟶ b) (g : b ⟶ c) :
    let f' : (F.obj a.1, F.obj a.2) ⟶ (F.obj b.1, F.obj b.2) := (F.map f.1, F.map f.2)
    let g' : (F.obj b.1, F.obj b.2) ⟶ (F.obj c.1, F.obj c.2) := (F.map g.1, F.map g.2)
    castHom (F.obj_tensorPrelaxFunctor_obj a) (F.obj_tensorPrelaxFunctor_obj c)
      (F.map (tensorPrelaxFunctor.map f ≫ tensorPrelaxFunctor.map g)) =
        tensorPrelaxFunctor.map f' ≫ tensorPrelaxFunctor.map g' := by
  dsimp only
  rw [F.map_comp, castHom_comp (F.obj_tensorPrelaxFunctor_obj a)
    (F.obj_tensorPrelaxFunctor_obj b) (F.obj_tensorPrelaxFunctor_obj c)]
  rw [F.map_tensorPrelaxFunctor_map f, F.map_tensorPrelaxFunctor_map g]

/-- The forward bundled tensor identity comparison commutes with the map after
transporting its object endpoints and pasting the comparison boundary equalities. -/
theorem map₂_tensorPrelaxFunctorMapId_hom (a : B × B) :
    let a' := (F.obj a.1, F.obj a.2)
    castHom₂ (F.obj_tensorPrelaxFunctor_obj a) (F.obj_tensorPrelaxFunctor_obj a)
      (F.map₂ (tensorPrelaxFunctorMapId a).hom) =
        eqToHom (F.map_tensorPrelaxFunctorMapId_source (a := a)) ≫
          (tensorPrelaxFunctorMapId a').hom ≫
          eqToHom (F.map_tensorPrelaxFunctorMapId_target (a := a)).symm := by
  dsimp only
  apply (conj_eqToHom_iff_heq _ _ (F.map_tensorPrelaxFunctorMapId_source (a := a))
    (F.map_tensorPrelaxFunctorMapId_target (a := a))).2
  exact (castHom₂_heq _ _ _).trans (F.map_tensorPrelaxFunctorMapId_components (a := a)).1

/-- The inverse bundled tensor identity comparison commutes with the map after
transporting its object endpoints and pasting the comparison boundary equalities. -/
theorem map₂_tensorPrelaxFunctorMapId_inv (a : B × B) :
    let a' := (F.obj a.1, F.obj a.2)
    castHom₂ (F.obj_tensorPrelaxFunctor_obj a) (F.obj_tensorPrelaxFunctor_obj a)
      (F.map₂ (tensorPrelaxFunctorMapId a).inv) =
        eqToHom (F.map_tensorPrelaxFunctorMapId_target (a := a)) ≫
          (tensorPrelaxFunctorMapId a').inv ≫
          eqToHom (F.map_tensorPrelaxFunctorMapId_source (a := a)).symm := by
  dsimp only
  apply (conj_eqToHom_iff_heq _ _ (F.map_tensorPrelaxFunctorMapId_target (a := a))
    (F.map_tensorPrelaxFunctorMapId_source (a := a))).2
  exact (castHom₂_heq _ _ _).trans (F.map_tensorPrelaxFunctorMapId_components (a := a)).2

/-- The forward bundled tensor composition comparison commutes with the map after
transporting its object endpoints and pasting the comparison boundary equalities. -/
theorem map₂_tensorPrelaxFunctorMapComp_hom {a b c : B × B} (f : a ⟶ b) (g : b ⟶ c) :
    let f' : (F.obj a.1, F.obj a.2) ⟶ (F.obj b.1, F.obj b.2) := (F.map f.1, F.map f.2)
    let g' : (F.obj b.1, F.obj b.2) ⟶ (F.obj c.1, F.obj c.2) := (F.map g.1, F.map g.2)
    castHom₂ (F.obj_tensorPrelaxFunctor_obj a) (F.obj_tensorPrelaxFunctor_obj c)
      (F.map₂ (tensorPrelaxFunctorMapComp f g).hom) =
        eqToHom (F.map_tensorPrelaxFunctorMapComp_source f g) ≫
          (tensorPrelaxFunctorMapComp f' g').hom ≫
          eqToHom (F.map_tensorPrelaxFunctorMapComp_target f g).symm := by
  dsimp only
  apply (conj_eqToHom_iff_heq _ _ (F.map_tensorPrelaxFunctorMapComp_source f g)
    (F.map_tensorPrelaxFunctorMapComp_target f g)).2
  exact (castHom₂_heq _ _ _).trans (F.map_tensorPrelaxFunctorMapComp_components f g).1

/-- The inverse bundled tensor composition comparison commutes with the map after
transporting its object endpoints and pasting the comparison boundary equalities. -/
theorem map₂_tensorPrelaxFunctorMapComp_inv {a b c : B × B} (f : a ⟶ b) (g : b ⟶ c) :
    let f' : (F.obj a.1, F.obj a.2) ⟶ (F.obj b.1, F.obj b.2) := (F.map f.1, F.map f.2)
    let g' : (F.obj b.1, F.obj b.2) ⟶ (F.obj c.1, F.obj c.2) := (F.map g.1, F.map g.2)
    castHom₂ (F.obj_tensorPrelaxFunctor_obj a) (F.obj_tensorPrelaxFunctor_obj c)
      (F.map₂ (tensorPrelaxFunctorMapComp f g).inv) =
        eqToHom (F.map_tensorPrelaxFunctorMapComp_target f g) ≫
          (tensorPrelaxFunctorMapComp f' g').inv ≫
          eqToHom (F.map_tensorPrelaxFunctorMapComp_source f g).symm := by
  dsimp only
  apply (conj_eqToHom_iff_heq _ _ (F.map_tensorPrelaxFunctorMapComp_target f g)
    (F.map_tensorPrelaxFunctorMapComp_source f g)).2
  exact (castHom₂_heq _ _ _).trans (F.map_tensorPrelaxFunctorMapComp_components f g).2

end TauCeti.SemistrictMonoidalFunctor
