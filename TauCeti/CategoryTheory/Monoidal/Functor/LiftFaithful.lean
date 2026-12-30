/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Pi.Monoidal
import TauCeti.CategoryTheory.Monoidal.Functor
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
import TauCeti.CategoryTheory.Pi.Basic

/-!
# Lifting a monoidal functor along a faithful monoidal functor

Let `W : C ⥤ D` be a faithful monoidal functor, `G : J ⥤ D` a lax monoidal functor and `L : J ⥤ C`
a functor with an isomorphism `i : L ⋙ W ≅ G`. If the unit and tensor comparisons of `G` are the
images under `W` of isomorphisms `𝟙_ C ≅ L.obj (𝟙_ J)` and `L.obj X ⊗ L.obj Y ≅ L.obj (X ⊗ Y)`, then
these make `L` monoidal and `i` a monoidal isomorphism
(`CategoryTheory.Functor.CoreMonoidal.ofFaithful`). The coherence conditions hold because they hold
after applying `W`: there they are those of `L ⋙ W`, with the lax monoidal structure transported
from `G` along `i`.

If `W` is also full and `G` is strong monoidal, then such isomorphisms always exist
(`CategoryTheory.Functor.CoreMonoidal.ofFullyFaithful`). So a monoidal functor `G` whose values lie
in the essential image of a fully faithful monoidal functor `W` factors through `W` as a monoidal
functor, `CategoryTheory.Functor.essImage.liftFunctor G W hG`. For example, a monoidal functor to
the representations of `SL₂` whose values are restrictions of representations of `PGL₂` lifts to a
monoidal functor to the representations of `PGL₂`.

The construction for one faithful functor also works for a jointly faithful family of monoidal
functors `W k : C ⥤ D k`, with lax monoidal functors `G k : J ⥤ D k` and isomorphisms
`i k : L ⋙ W k ≅ G k` (`CategoryTheory.Functor.CoreMonoidal.ofJointlyFaithful`).
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor

open LaxMonoidal OplaxMonoidal Monoidal

variable {J C D : Type*} [Category* J] [Category* C] [Category* D] [MonoidalCategory J]
  [MonoidalCategory C] [MonoidalCategory D]

section Laws

/-! The images under `W` of the laws of a monoidal functor `L`, when the composites of the structure
morphisms of `W` with the images of those of `L` are the structure morphisms of `L ⋙ W`. -/

variable {W : C ⥤ D} [W.Monoidal] {L : J ⥤ C} [(L ⋙ W).LaxMonoidal]
  (e : 𝟙_ C ≅ L.obj (𝟙_ J)) (m : ∀ X Y : J, L.obj X ⊗ L.obj Y ≅ L.obj (X ⊗ Y))
  (he : ε W ≫ W.map e.hom = ε (L ⋙ W))
  (hm : ∀ X Y : J, μ W _ _ ≫ W.map (m X Y).hom = μ (L ⋙ W) X Y)

include hm

private theorem map_natural_left {X Y : J} (f : X ⟶ Y) (Z : J) :
    W.map (L.map f ▷ L.obj Z ≫ (m Y Z).hom) = W.map ((m X Z).hom ≫ L.map (f ▷ Z)) := by
  rw [← cancel_epi (μ W _ _), W.map_comp, W.map_comp, ← μ_natural_left_assoc, hm,
    reassoc_of% hm X Z]
  exact μ_natural_left (L ⋙ W) f Z

private theorem map_natural_right (Z : J) {X Y : J} (f : X ⟶ Y) :
    W.map (L.obj Z ◁ L.map f ≫ (m Z Y).hom) = W.map ((m Z X).hom ≫ L.map (Z ◁ f)) := by
  rw [← cancel_epi (μ W _ _), W.map_comp, W.map_comp, ← μ_natural_right_assoc, hm,
    reassoc_of% hm Z X]
  exact μ_natural_right (L ⋙ W) Z f

private theorem map_associativity (X Y Z : J) :
    W.map ((m X Y).hom ▷ L.obj Z ≫ (m (X ⊗ Y) Z).hom ≫ L.map (α_ X Y Z).hom) =
      W.map ((α_ (L.obj X) (L.obj Y) (L.obj Z)).hom ≫ L.obj X ◁ (m Y Z).hom ≫
        (m X (Y ⊗ Z)).hom) := by
  rw [← cancel_epi (μ W _ _), ← cancel_epi (μ W _ _ ▷ _)]
  simp only [W.map_comp]
  rw [← μ_natural_left_assoc, ← comp_whiskerRight_assoc, hm, reassoc_of% hm (X ⊗ Y) Z,
    LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hm, hm]
  exact LaxMonoidal.associativity (L ⋙ W) X Y Z

include he

private theorem map_left_unitality (X : J) :
    W.map (λ_ (L.obj X)).hom =
      W.map (e.hom ▷ L.obj X ≫ (m (𝟙_ J) X).hom ≫ L.map (λ_ X).hom) := by
  rw [← cancel_epi (μ W _ _), ← cancel_epi (ε W ▷ _), ← LaxMonoidal.left_unitality]
  simp only [W.map_comp]
  rw [← μ_natural_left_assoc, ← comp_whiskerRight_assoc, he, reassoc_of% hm (𝟙_ J) X]
  exact LaxMonoidal.left_unitality (L ⋙ W) X

private theorem map_right_unitality (X : J) :
    W.map (ρ_ (L.obj X)).hom =
      W.map (L.obj X ◁ e.hom ≫ (m X (𝟙_ J)).hom ≫ L.map (ρ_ X).hom) := by
  rw [← cancel_epi (μ W _ _), ← cancel_epi (_ ◁ ε W), ← LaxMonoidal.right_unitality]
  simp only [W.map_comp]
  rw [← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, he,
    reassoc_of% hm X (𝟙_ J)]
  exact LaxMonoidal.right_unitality (L ⋙ W) X

end Laws

section Faithful

variable {W : C ⥤ D} [W.Monoidal] {G : J ⥤ D} [G.LaxMonoidal] {L : J ⥤ C} (i : L ⋙ W ≅ G)
  (e : 𝟙_ C ≅ L.obj (𝟙_ J)) (m : ∀ X Y : J, L.obj X ⊗ L.obj Y ≅ L.obj (X ⊗ Y))

/-- The unit condition for `G`, stated for the structure of `L ⋙ W` transported from `G`. -/
private theorem ε_transport (he : ε W ≫ W.map e.hom ≫ i.hom.app (𝟙_ J) = ε G) :
    letI := LaxMonoidal.transport i.symm
    ε W ≫ W.map e.hom = ε (L ⋙ W) := by
  rw [LaxMonoidal.transport_ε, ← he]
  simp

/-- The tensor condition for `G`, stated for the structure of `L ⋙ W` transported from `G`. -/
private theorem μ_transport (hm : ∀ X Y : J, μ W _ _ ≫ W.map (m X Y).hom ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ G X Y) (X Y : J) :
    letI := LaxMonoidal.transport i.symm
    μ W _ _ ≫ W.map (m X Y).hom = μ (L ⋙ W) X Y := by
  rw [LaxMonoidal.transport_μ, Iso.symm_inv, Iso.symm_hom, ← reassoc_of% hm X Y]
  simp

/-- **Lifting a monoidal structure along a faithful monoidal functor.** Let `i : L ⋙ W ≅ G`, where
`W` is faithful and monoidal and `G` is lax monoidal. Isomorphisms `e : 𝟙_ C ≅ L.obj (𝟙_ J)` and
`m X Y : L.obj X ⊗ L.obj Y ≅ L.obj (X ⊗ Y)` whose images under `W` are the structure morphisms of
`G`, up to `i`, are the structure morphisms of a monoidal structure on `L`. -/
def CoreMonoidal.ofFaithful [W.Faithful]
    (he : ε W ≫ W.map e.hom ≫ i.hom.app (𝟙_ J) = ε G)
    (hm : ∀ X Y : J, μ W _ _ ≫ W.map (m X Y).hom ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ G X Y) : L.CoreMonoidal where
  εIso := e
  μIso := m
  μIso_hom_natural_left f Z := W.map_injective <| by
    let := LaxMonoidal.transport i.symm
    exact map_natural_left m (μ_transport i m hm) f Z
  μIso_hom_natural_right Z f := W.map_injective <| by
    let := LaxMonoidal.transport i.symm
    exact map_natural_right m (μ_transport i m hm) Z f
  associativity X Y Z := W.map_injective <| by
    let := LaxMonoidal.transport i.symm
    exact map_associativity m (μ_transport i m hm) X Y Z
  left_unitality X := W.map_injective <| by
    let := LaxMonoidal.transport i.symm
    exact map_left_unitality e m (ε_transport i e he) (μ_transport i m hm) X
  right_unitality X := W.map_injective <| by
    let := LaxMonoidal.transport i.symm
    exact map_right_unitality e m (ε_transport i e he) (μ_transport i m hm) X

@[simp]
theorem CoreMonoidal.ofFaithful_εIso [W.Faithful]
    (he : ε W ≫ W.map e.hom ≫ i.hom.app (𝟙_ J) = ε G)
    (hm : ∀ X Y : J, μ W _ _ ≫ W.map (m X Y).hom ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ G X Y) :
    (CoreMonoidal.ofFaithful i e m he hm).εIso = e := (rfl)

@[simp]
theorem CoreMonoidal.ofFaithful_μIso [W.Faithful]
    (he : ε W ≫ W.map e.hom ≫ i.hom.app (𝟙_ J) = ε G)
    (hm : ∀ X Y : J, μ W _ _ ≫ W.map (m X Y).hom ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ G X Y) (X Y : J) :
    (CoreMonoidal.ofFaithful i e m he hm).μIso X Y = m X Y := (rfl)

/-- For the monoidal structure `CoreMonoidal.ofFaithful`, the isomorphism `i` is monoidal. -/
theorem CoreMonoidal.isMonoidal_ofFaithful [W.Faithful]
    (he : ε W ≫ W.map e.hom ≫ i.hom.app (𝟙_ J) = ε G)
    (hm : ∀ X Y : J, μ W _ _ ≫ W.map (m X Y).hom ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ G X Y) :
    letI := (CoreMonoidal.ofFaithful i e m he hm).toMonoidal
    NatTrans.IsMonoidal i.hom :=
  letI := (CoreMonoidal.ofFaithful i e m he hm).toMonoidal
  .of_functor_comp i.hom (by simpa [CoreMonoidal.toLaxMonoidal_ε] using he) fun X Y ↦ by
    simpa [CoreMonoidal.toLaxMonoidal_μ] using hm X Y

end Faithful

section JointlyFaithful

variable {I : Type*} {D : I → Type*} [∀ k, Category* (D k)] [∀ k, MonoidalCategory (D k)]
  {W : ∀ k, C ⥤ D k} [∀ k, (W k).Monoidal] {G : ∀ k, J ⥤ D k} [∀ k, (G k).LaxMonoidal]
  {L : J ⥤ C} (hW : JointlyFaithful W) (i : ∀ k, L ⋙ W k ≅ G k)
  (e : 𝟙_ C ≅ L.obj (𝟙_ J)) (m : ∀ X Y : J, L.obj X ⊗ L.obj Y ≅ L.obj (X ⊗ Y))
  (he : ∀ k, ε (W k) ≫ (W k).map e.hom ≫ (i k).hom.app (𝟙_ J) = ε (G k))
  (hm : ∀ k (X Y : J), μ (W k) _ _ ≫ (W k).map (m X Y).hom ≫ (i k).hom.app (X ⊗ Y) =
    ((i k).hom.app X ⊗ₘ (i k).hom.app Y) ≫ μ (G k) X Y)

/-- **Lifting a monoidal structure along a jointly faithful family of monoidal functors.** Let
`i k : L ⋙ W k ≅ G k`, where the `W k` are jointly faithful and monoidal and the `G k` are lax
monoidal. Isomorphisms `e : 𝟙_ C ≅ L.obj (𝟙_ J)` and `m X Y : L.obj X ⊗ L.obj Y ≅ L.obj (X ⊗ Y)`
whose images under each `W k` are the structure morphisms of `G k`, up to `i k`, are the structure
morphisms of a monoidal structure on `L`. -/
def CoreMonoidal.ofJointlyFaithful : L.CoreMonoidal :=
  haveI := (faithful_pi'_iff W).2 hW
  CoreMonoidal.ofFaithful (W := Functor.pi' W) (G := Functor.pi' G) (NatIso.pi' i) e m
    (by ext k; simpa using he k) fun X Y ↦ by ext k; simpa using hm k X Y

/-- The unit isomorphism of `CoreMonoidal.ofJointlyFaithful` is the given one. -/
@[simp]
theorem CoreMonoidal.ofJointlyFaithful_εIso :
    (CoreMonoidal.ofJointlyFaithful hW i e m he hm).εIso = e := (rfl)

/-- The tensor isomorphisms of `CoreMonoidal.ofJointlyFaithful` are the given ones. -/
@[simp]
theorem CoreMonoidal.ofJointlyFaithful_μIso (X Y : J) :
    (CoreMonoidal.ofJointlyFaithful hW i e m he hm).μIso X Y = m X Y := (rfl)

/-- For the monoidal structure `CoreMonoidal.ofJointlyFaithful`, the isomorphisms `i k` are
monoidal. -/
theorem CoreMonoidal.isMonoidal_ofJointlyFaithful (k : I) :
    letI := (CoreMonoidal.ofJointlyFaithful hW i e m he hm).toMonoidal
    NatTrans.IsMonoidal (i k).hom :=
  letI := (CoreMonoidal.ofJointlyFaithful hW i e m he hm).toMonoidal
  .of_functor_comp (i k).hom (by simpa [CoreMonoidal.toLaxMonoidal_ε] using he k) fun X Y ↦ by
    simpa [CoreMonoidal.toLaxMonoidal_μ] using hm k X Y

end JointlyFaithful

section FullyFaithful

variable {W : C ⥤ D} [W.Full] [W.Faithful] [W.Monoidal] {G : J ⥤ D} [G.Monoidal] {L : J ⥤ C}
  (i : L ⋙ W ≅ G)

private theorem ε_comp_map_preimageIso :
    ε W ≫ W.map (W.preimageIso ((εIso W).symm ≪≫ εIso G ≪≫ i.symm.app (𝟙_ J))).hom ≫
      i.hom.app (𝟙_ J) = ε G := by
  rw [preimageIso_hom, map_preimage]
  simp only [Iso.trans_hom, Iso.symm_hom, εIso_inv, εIso_hom, Iso.app_hom, Category.assoc,
    Iso.inv_hom_id_app, ε_η_assoc, Category.comp_id]

private theorem μ_comp_map_preimageIso (X Y : J) :
    μ W _ _ ≫ W.map (W.preimageIso ((μIso W _ _).symm ≪≫ (i.app X ⊗ᵢ i.app Y) ≪≫
        μIso G X Y ≪≫ i.symm.app (X ⊗ Y))).hom ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ G X Y := by
  rw [preimageIso_hom, map_preimage]
  simp only [Iso.trans_hom, Iso.symm_hom, μIso_inv, μIso_hom, Iso.app_hom, Category.assoc,
    Iso.inv_hom_id_app, tensorIso_hom, μ_δ_assoc, Category.comp_id]

/-- **Lifting a monoidal structure along a fully faithful monoidal functor.** If `i : L ⋙ W ≅ G`,
where `W` is fully faithful and monoidal and `G` is monoidal, then `L` is monoidal. Its structure
morphisms are the preimages under `W` of those of `G`, up to `i`. -/
noncomputable def CoreMonoidal.ofFullyFaithful : L.CoreMonoidal :=
  CoreMonoidal.ofFaithful i
    (W.preimageIso ((Monoidal.εIso W).symm ≪≫ Monoidal.εIso G ≪≫ i.symm.app (𝟙_ J)))
    (fun X Y => W.preimageIso ((Monoidal.μIso W _ _).symm ≪≫ (i.app X ⊗ᵢ i.app Y) ≪≫
      Monoidal.μIso G X Y ≪≫ i.symm.app (X ⊗ Y)))
    (ε_comp_map_preimageIso i) (μ_comp_map_preimageIso i)

@[simp]
theorem CoreMonoidal.map_ofFullyFaithful_εIso_hom :
    W.map (CoreMonoidal.ofFullyFaithful i).εIso.hom = η W ≫ ε G ≫ i.inv.app (𝟙_ J) := by
  rw [CoreMonoidal.ofFullyFaithful, CoreMonoidal.ofFaithful_εIso, preimageIso_hom, map_preimage]
  simp only [Iso.trans_hom, Iso.symm_hom, εIso_inv, εIso_hom, Iso.app_hom]

@[simp]
theorem CoreMonoidal.map_ofFullyFaithful_μIso_hom (X Y : J) :
    W.map ((CoreMonoidal.ofFullyFaithful i).μIso X Y).hom =
      δ W _ _ ≫ (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ G X Y ≫ i.inv.app (X ⊗ Y) := by
  rw [CoreMonoidal.ofFullyFaithful, CoreMonoidal.ofFaithful_μIso, preimageIso_hom, map_preimage]
  simp only [Iso.trans_hom, Iso.symm_hom, μIso_inv, μIso_hom, Iso.app_hom, tensorIso_hom]

/-- For the monoidal structure `CoreMonoidal.ofFullyFaithful`, the isomorphism `i` is monoidal. -/
theorem CoreMonoidal.isMonoidal_ofFullyFaithful :
    letI := (CoreMonoidal.ofFullyFaithful i).toMonoidal
    NatTrans.IsMonoidal i.hom :=
  CoreMonoidal.isMonoidal_ofFaithful _ _ _ _ _

end FullyFaithful

namespace essImage

variable (G : J ⥤ D) [G.Monoidal] (W : C ⥤ D) [W.Full] [W.Faithful] [W.Monoidal]
  (hG : ∀ X, W.essImage (G.obj X))

/-- **A monoidal functor with values in the essential image of a fully faithful monoidal functor
lifts to a monoidal functor.** -/
@[no_expose]
noncomputable instance monoidalLiftFunctor : (liftFunctor G W hG).Monoidal :=
  (CoreMonoidal.ofFullyFaithful (liftFunctorCompIso G W hG)).toMonoidal

/-- The lift of a monoidal functor `G` along `W`, followed by `W`, is monoidally isomorphic to
`G`. -/
instance : NatTrans.IsMonoidal (liftFunctorCompIso G W hG).hom :=
  CoreMonoidal.isMonoidal_ofFullyFaithful _

end essImage

end CategoryTheory.Functor
