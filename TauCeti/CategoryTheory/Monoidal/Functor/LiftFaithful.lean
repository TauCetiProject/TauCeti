/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Pi.Monoidal
import TauCeti.CategoryTheory.Limits.Pi
import TauCeti.CategoryTheory.Monoidal.Functor
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Lifting a monoidal structure along a faithful lax monoidal functor

Let `W : C ⥤ D` and `G : J ⥤ D` be lax monoidal functors and `L : J ⥤ C` a functor with an
isomorphism `i : L ⋙ W ≅ G`. Suppose `W` is faithful and its iterated tensorator
`μ W A B ▷ W.obj C' ≫ μ W (A ⊗ B) C'` is an epimorphism whenever `A`, `B` and `C'` are values
of `L`. This holds in particular if `W` is strong monoidal.

Suppose the comparisons of `W` followed by the images of isomorphisms `𝟙_ C ≅ L.obj (𝟙_ J)` and
`L.obj X ⊗ L.obj Y ≅ L.obj (X ⊗ Y)` give the comparisons of `G` up to `i`. Then these isomorphisms
make `L` strong monoidal and `i` a monoidal isomorphism
(`CategoryTheory.Functor.CoreMonoidal.ofFaithful`). We check the laws after applying `W`, using
the lax monoidal structure transported from `G` along `i`. The unit laws need no epimorphism
hypothesis on the unit comparison of `W`.

If `W` is fully faithful and both `W` and `G` are strong monoidal, such isomorphisms always exist
(`CategoryTheory.Functor.CoreMonoidal.ofFullyFaithful`). So a monoidal functor `G` whose values lie
in the essential image of a fully faithful monoidal functor `W` factors through `W` as a monoidal
functor, `CategoryTheory.Functor.essImage.liftFunctor G W hG`. For example, a monoidal functor to
the representations of `SL₂` whose values are restrictions of representations of `PGL₂` lifts to a
monoidal functor to the representations of `PGL₂`.

The construction also works for a jointly faithful family of lax monoidal functors `W k : C ⥤ D k`
with the same epimorphism condition for each `k`, lax monoidal functors `G k : J ⥤ D k` and
isomorphisms `i k : L ⋙ W k ≅ G k` (`CategoryTheory.Functor.CoreMonoidal.ofJointlyFaithful`).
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

variable {W : C ⥤ D} [W.LaxMonoidal] {L : J ⥤ C} [(L ⋙ W).LaxMonoidal]
  (e : 𝟙_ C ≅ L.obj (𝟙_ J)) (m : ∀ X Y : J, L.obj X ⊗ L.obj Y ≅ L.obj (X ⊗ Y))
  (he : ε W ≫ W.map e.hom = ε (L ⋙ W))
  (hm : ∀ X Y : J, μ W _ _ ≫ W.map (m X Y).hom = μ (L ⋙ W) X Y)

include hm

private theorem map_natural_left {X Y : J} (f : X ⟶ Y) (Z : J)
    [Epi (μ W (L.obj X) (L.obj Z))] :
    W.map (L.map f ▷ L.obj Z ≫ (m Y Z).hom) = W.map ((m X Z).hom ≫ L.map (f ▷ Z)) := by
  rw [← cancel_epi (μ W _ _), W.map_comp, W.map_comp, ← μ_natural_left_assoc, hm,
    reassoc_of% hm X Z]
  exact μ_natural_left (L ⋙ W) f Z

private theorem map_natural_right (Z : J) {X Y : J} (f : X ⟶ Y)
    [Epi (μ W (L.obj Z) (L.obj X))] :
    W.map (L.obj Z ◁ L.map f ≫ (m Z Y).hom) = W.map ((m Z X).hom ≫ L.map (Z ◁ f)) := by
  rw [← cancel_epi (μ W _ _), W.map_comp, W.map_comp, ← μ_natural_right_assoc, hm,
    reassoc_of% hm Z X]
  exact μ_natural_right (L ⋙ W) Z f

private theorem map_associativity (X Y Z : J)
    [Epi (μ W (L.obj X) (L.obj Y) ▷ W.obj (L.obj Z) ≫ μ W (L.obj X ⊗ L.obj Y) (L.obj Z))] :
    W.map ((m X Y).hom ▷ L.obj Z ≫ (m (X ⊗ Y) Z).hom ≫ L.map (α_ X Y Z).hom) =
      W.map ((α_ (L.obj X) (L.obj Y) (L.obj Z)).hom ≫ L.obj X ◁ (m Y Z).hom ≫
        (m X (Y ⊗ Z)).hom) := by
  rw [← cancel_epi (μ W (L.obj X) (L.obj Y) ▷ W.obj (L.obj Z) ≫ μ W _ _)]
  simp only [W.map_comp, Category.assoc]
  rw [← μ_natural_left_assoc, ← comp_whiskerRight_assoc, hm, reassoc_of% hm (X ⊗ Y) Z,
    LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hm, hm]
  exact LaxMonoidal.associativity (L ⋙ W) X Y Z

include he

private theorem map_left_unitality (X : J) :
    W.map (λ_ (L.obj X)).hom =
      W.map (e.hom ▷ L.obj X ≫ (m (𝟙_ J) X).hom ≫ L.map (λ_ X).hom) := by
  have := epi_of_epi_fac (LaxMonoidal.left_unitality_inv W (L.obj X))
  rw [← cancel_epi (ε W ▷ W.obj (L.obj X) ≫ μ W _ _)]
  simp only [W.map_comp, Category.assoc]
  rw [← LaxMonoidal.left_unitality, ← μ_natural_left_assoc, ← comp_whiskerRight_assoc, he,
    reassoc_of% hm (𝟙_ J) X]
  exact LaxMonoidal.left_unitality (L ⋙ W) X

private theorem map_right_unitality (X : J) :
    W.map (ρ_ (L.obj X)).hom =
      W.map (L.obj X ◁ e.hom ≫ (m X (𝟙_ J)).hom ≫ L.map (ρ_ X).hom) := by
  have := epi_of_epi_fac (LaxMonoidal.right_unitality_inv W (L.obj X))
  rw [← cancel_epi (W.obj (L.obj X) ◁ ε W ≫ μ W _ _)]
  simp only [W.map_comp, Category.assoc]
  rw [← LaxMonoidal.right_unitality, ← μ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, he, reassoc_of% hm X (𝟙_ J)]
  exact LaxMonoidal.right_unitality (L ⋙ W) X

end Laws

section Faithful

variable {W : C ⥤ D} [W.LaxMonoidal] {G : J ⥤ D} [G.LaxMonoidal] {L : J ⥤ C} (i : L ⋙ W ≅ G)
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

variable [hEpi : ∀ X Y Z : J, Epi (μ W (L.obj X) (L.obj Y) ▷ W.obj (L.obj Z) ≫
  μ W (L.obj X ⊗ L.obj Y) (L.obj Z))]

/-- **Lifting a monoidal structure along a faithful lax monoidal functor.** Let `i : L ⋙ W ≅ G`,
where `W` and `G` are lax monoidal, `W` is faithful and its iterated tensorators on triples of
values of `L` are epimorphisms. If the comparisons of `W` followed by the images of `e` and `m`
give the comparisons of `G` up to `i`, then `e` and `m` make `L` strong monoidal. -/
def CoreMonoidal.ofFaithful [W.Faithful]
    (he : ε W ≫ W.map e.hom ≫ i.hom.app (𝟙_ J) = ε G)
    (hm : ∀ X Y : J, μ W _ _ ≫ W.map (m X Y).hom ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ G X Y) : L.CoreMonoidal :=
  -- The last map of the triple at `(𝟙_ J, X, Y)` is epi. Transport it along `L(𝟙) ⊗ LX ≅ LX`.
  haveI (X Y : J) : Epi (μ W (L.obj X) (L.obj Y)) := by
    have : Epi (μ W (L.obj (𝟙_ J) ⊗ L.obj X) (L.obj Y)) :=
      epi_of_epi (μ W (L.obj (𝟙_ J)) (L.obj X) ▷ W.obj (L.obj Y)) _
    let u := m (𝟙_ J) X ≪≫ L.mapIso (λ_ X)
    exact epi_of_epi_fac (μ_natural_left W u.hom (L.obj Y))
  letI := LaxMonoidal.transport i.symm
  have hε := ε_transport i e he
  have hμ := μ_transport i m hm
  { εIso := e
    μIso := m
    μIso_hom_natural_left f Z := W.map_injective (map_natural_left m hμ f Z)
    μIso_hom_natural_right Z f := W.map_injective (map_natural_right m hμ Z f)
    associativity X Y Z := W.map_injective (map_associativity m hμ X Y Z)
    left_unitality X := W.map_injective (map_left_unitality e m hε hμ X)
    right_unitality X := W.map_injective (map_right_unitality e m hε hμ X) }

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
  {W : ∀ k, C ⥤ D k} [∀ k, (W k).LaxMonoidal] {G : ∀ k, J ⥤ D k} [∀ k, (G k).LaxMonoidal]
  {L : J ⥤ C}
  [hEpi : ∀ k (X Y Z : J), Epi (μ (W k) (L.obj X) (L.obj Y) ▷ (W k).obj (L.obj Z) ≫
    μ (W k) (L.obj X ⊗ L.obj Y) (L.obj Z))]
  (hW : JointlyFaithful W) (i : ∀ k, L ⋙ W k ≅ G k)
  (e : 𝟙_ C ≅ L.obj (𝟙_ J)) (m : ∀ X Y : J, L.obj X ⊗ L.obj Y ≅ L.obj (X ⊗ Y))
  (he : ∀ k, ε (W k) ≫ (W k).map e.hom ≫ (i k).hom.app (𝟙_ J) = ε (G k))
  (hm : ∀ k (X Y : J), μ (W k) _ _ ≫ (W k).map (m X Y).hom ≫ (i k).hom.app (X ⊗ Y) =
    ((i k).hom.app X ⊗ₘ (i k).hom.app Y) ≫ μ (G k) X Y)

/-- **Lifting a monoidal structure along a jointly faithful family of lax monoidal functors.**
Let `i k : L ⋙ W k ≅ G k`, where `W k` and `G k` are lax monoidal and the `W k` are jointly
faithful. Suppose each `W k` has epimorphic iterated tensorators on triples of values of `L`.
If its comparisons followed by the images of `e` and `m` give those of `G k` up to `i k` for
every `k`, then `e` and `m` make `L` strong monoidal. -/
def CoreMonoidal.ofJointlyFaithful : L.CoreMonoidal :=
  haveI := (faithful_pi'_iff W).2 hW
  CoreMonoidal.ofFaithful (W := Functor.pi' W) (G := Functor.pi' G)
    (hEpi := fun X Y Z ↦ (Pi.epi_iff _).2 fun k ↦ hEpi k X Y Z) (NatIso.pi' i) e m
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
