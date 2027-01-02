/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import TauCeti.CategoryTheory.Monoidal.Functor

/-!
# Monoidal natural automorphisms and the category of strong monoidal functors

Mathlib makes the bundled lax monoidal functors `LaxMonoidalFunctor C D` into a category whose
morphisms are the monoidal natural transformations, so for a lax monoidal functor `F` the group
`Aut (LaxMonoidalFunctor.of F)` is the group of monoidal natural automorphisms of `F`. This file
adds the injective group homomorphism `CategoryTheory.LaxMonoidalFunctor.forgetAut F` to the
group `Aut F` of all natural automorphisms of `F`. Its values are typed as automorphisms of `F`
itself rather than of `(LaxMonoidalFunctor.of F).toFunctor`, so their components compose with
other morphisms out of `F.obj X` without unfolding `LaxMonoidalFunctor.of`. Conversely,
`CategoryTheory.LaxMonoidalFunctor.autOfIsMonoidal` makes a monoidal natural automorphism out of an
automorphism of `F` whose underlying natural transformation is monoidal.

The group `Aut (LaxMonoidalFunctor.of (𝟭 C))` of monoidal natural automorphisms of the identity
functor of a monoidal category, often written `Aut_⊗(𝟭_C)`, is commutative, like Mathlib's
centre `CategoryTheory.CatCenter C` of all natural endomorphisms of `𝟭 C`. It is the group
acting on the pivotal structures of a rigid monoidal category. The component of `u` at `X` is the
isomorphism `CategoryTheory.LaxMonoidalFunctor.autIdApp u X : X ≅ X`; these commute with every arrow
and are compatible with tensor products.

Composites and inverses of monoidal natural isomorphisms are monoidal, as instances on the forward
maps of `u ≪≫ v` and `u.symm`.

A natural transformation between lax monoidal functors that is an epimorphism at the tensor unit
and compatible with the tensorators is already monoidal: compatibility with the unit comparisons
follows (`CategoryTheory.NatTrans.IsMonoidal.of_tensor`).

A natural transformation `L ⋙ W ⟶ G` of lax monoidal functors is monoidal if the unit and tensor
comparisons of `W`, followed by the images under `W` of those of `L`, are compatible with those of
`G` (`CategoryTheory.NatTrans.IsMonoidal.of_functor_comp`).

For strong monoidal functors, compatibility with the oplax comparisons suffices
(`CategoryTheory.NatTrans.IsMonoidal.of_oplax`), and conversely a monoidal natural transformation
between strong monoidal functors commutes with them
(`CategoryTheory.NatTrans.IsMonoidal.δ_comp_tensorHom_app` and
`CategoryTheory.NatTrans.IsMonoidal.app_comp_η`). Such a transformation is also
compatible with the images of morphisms into and out of the unit, such as an evaluation or a
coevaluation (`CategoryTheory.NatTrans.tensorHom_app_comp_μ_map_comp_η` and
`CategoryTheory.NatTrans.ε_map_comp_δ_comp_tensorHom_app`). Monoidality can be checked after
whiskering with a faithful lax monoidal functor whose tensorators are epimorphisms, for instance a
faithful strong monoidal functor (`CategoryTheory.NatTrans.IsMonoidal.of_whiskerRight`). A monoidal
isomorphism `F ≅ G ⋙ H.functor` for a monoidal equivalence `H` gives a monoidal isomorphism
`F ⋙ H.inverse ≅ G` (`CategoryTheory.NatTrans.IsMonoidal.isMonoidal_compInverseIso_hom`), and a
monoidal isomorphism `H.functor ⋙ F ≅ G` gives a monoidal isomorphism `F ≅ H.inverse ⋙ G`
(`CategoryTheory.NatTrans.IsMonoidal.isMonoidal_isoInverseComp_hom`).

Bundled strong monoidal functors `TauCeti.MonoidalFunctor C D`, with the monoidal natural
transformations as morphisms, embed fully faithfully into `LaxMonoidalFunctor C D`
(`TauCeti.MonoidalFunctor.fullyFaithfulForget`). Their isomorphisms are the monoidal natural
isomorphisms, so the core of this category is the groupoid of strong monoidal functors in which
universal properties of free monoidal categories are stated; precomposition
`TauCeti.MonoidalFunctor.whiskeringLeft` restricts them along a strong monoidal functor, for
instance a quotient functor. The category structure, induced
from `LaxMonoidalFunctor C D`, and its forgetful-functor API follow Mathlib's bundled lax braided
functors `CategoryTheory.LaxBraidedFunctor` (`Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean`).
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.LaxMonoidalFunctor

open MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The underlying natural automorphism of a monoidal natural automorphism of a lax monoidal
functor `F`, as a group homomorphism `Aut (LaxMonoidalFunctor.of F) →* Aut F`. -/
def forgetAut (F : C ⥤ D) [F.LaxMonoidal] : Aut (LaxMonoidalFunctor.of F) →* Aut F where
  toFun u := Aut.of
    { hom := u.asIso.hom.hom
      inv := u.asIso.inv.hom
      hom_inv_id := congrArg Hom.hom u.asIso.hom_inv_id
      inv_hom_id := congrArg Hom.hom u.asIso.inv_hom_id }
  map_one' := rfl
  map_mul' _ _ := rfl

variable (F : C ⥤ D) [F.LaxMonoidal]

-- The right-hand sides below are typed through `(LaxMonoidalFunctor.of F).toFunctor`, which is
-- `F` only up to unfolding, so these are not `simp` lemmas: `forgetAut` is the normal form.

/-- The underlying natural transformation of `forgetAut F u` is that of `u`. -/
theorem forgetAut_apply_asIso_hom (u : Aut (LaxMonoidalFunctor.of F)) :
    (forgetAut F u).asIso.hom = u.asIso.hom.hom :=
  (rfl)

/-- The underlying natural transformation of the inverse of `forgetAut F u` is that of the
inverse of `u`. -/
theorem forgetAut_apply_asIso_inv (u : Aut (LaxMonoidalFunctor.of F)) :
    (forgetAut F u).asIso.inv = u.asIso.inv.hom :=
  (rfl)

/-- A monoidal natural automorphism is determined by its underlying natural automorphism. -/
theorem forgetAut_injective : Function.Injective (forgetAut F) := fun _ _ h ↦
  Aut.ext (Iso.ext (hom_ext (congrArg (fun w ↦ w.asIso.hom) h)))

/-- The underlying natural automorphism of a monoidal natural automorphism is monoidal. -/
instance isMonoidal_forgetAut_apply_asIso_hom (u : Aut (LaxMonoidalFunctor.of F)) :
    NatTrans.IsMonoidal (forgetAut F u).asIso.hom :=
  u.asIso.hom.isMonoidal

variable {F} in
/-- A natural automorphism of a lax monoidal functor that is monoidal, as a monoidal natural
automorphism. -/
def autOfIsMonoidal (α : Aut F) (h : NatTrans.IsMonoidal α.asIso.hom) :
    Aut (LaxMonoidalFunctor.of F) :=
  -- The instance argument of `isoMk` is stated for `(LaxMonoidalFunctor.of F).toFunctor`, whose lax
  -- monoidal structure is that of `F` only up to unfolding, so it is given explicitly.
  Aut.of (@isoMk _ _ _ _ _ _ _ _ α.asIso (by exact h))

variable {F} in
/-- The natural automorphism underlying `autOfIsMonoidal α h` is `α`. -/
@[simp]
theorem forgetAut_autOfIsMonoidal (α : Aut F) (h : NatTrans.IsMonoidal α.asIso.hom) :
    forgetAut F (autOfIsMonoidal α h) = α :=
  Aut.ext (Iso.ext (forgetAut_apply_asIso_hom F _))

variable (C) in
/-- The monoidal natural automorphisms of the identity functor of a monoidal category commute. -/
instance : IsMulCommutative (Aut (LaxMonoidalFunctor.of (𝟭 C))) :=
  .of_comm fun u v ↦ Aut.ext (Iso.ext (hom_ext (NatTrans.id_comm v.asIso.hom.hom u.asIso.hom.hom)))

section AutIdApp

/-- The component at `X` of a monoidal natural automorphism of the identity functor, as an
isomorphism `X ≅ X`. -/
def autIdApp (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) (X : C) : X ≅ X :=
  (forgetAut (𝟭 C) u).asIso.app X

variable (u v : Aut (LaxMonoidalFunctor.of (𝟭 C))) {X Y : C}

/-- The isomorphism `autIdApp u X` is the component of the natural automorphism underlying `u`. -/
theorem autIdApp_def (X : C) : autIdApp u X = (forgetAut (𝟭 C) u).asIso.app X :=
  (rfl)

/-- The components of a monoidal automorphism of the identity functor made from a natural
automorphism are those of the latter. -/
@[simp]
theorem autIdApp_autOfIsMonoidal (α : Aut (𝟭 C)) (h : NatTrans.IsMonoidal α.asIso.hom) (X : C) :
    autIdApp (autOfIsMonoidal α h) X = α.asIso.app X := by
  rw [autIdApp, forgetAut_autOfIsMonoidal]

/-- A monoidal automorphism of the identity functor is determined by its components. -/
theorem autIdApp_injective :
    Function.Injective (autIdApp : Aut (LaxMonoidalFunctor.of (𝟭 C)) → ∀ X : C, X ≅ X) :=
  fun _ _ h ↦ forgetAut_injective _ <| Aut.ext <| Iso.ext <| NatTrans.ext <| funext fun X ↦
    congrArg Iso.hom (congrFun h X)

/-- The components of the identity of `𝟭 C` are identities. -/
@[simp]
theorem autIdApp_one (X : C) : autIdApp 1 X = Iso.refl X :=
  (rfl)

/-- The component of a product is the composite of the components. -/
@[simp]
theorem autIdApp_mul (X : C) : autIdApp (u * v) X = autIdApp v X ≪≫ autIdApp u X :=
  (rfl)

/-- The component of an inverse is the inverse of the component. -/
@[simp]
theorem autIdApp_inv (X : C) : autIdApp u⁻¹ X = (autIdApp u X).symm :=
  (rfl)

/-- The components of an automorphism of the identity functor commute with every arrow. -/
@[reassoc]
theorem autIdApp_hom_naturality (f : X ⟶ Y) :
    f ≫ (autIdApp u Y).hom = (autIdApp u X).hom ≫ f :=
  (forgetAut (𝟭 C) u).asIso.hom.naturality f

/-- The inverse components of an automorphism of the identity functor commute with every arrow. -/
@[reassoc]
theorem autIdApp_inv_naturality (f : X ⟶ Y) :
    f ≫ (autIdApp u Y).inv = (autIdApp u X).inv ≫ f :=
  (forgetAut (𝟭 C) u).asIso.inv.naturality f

/-- The component of a monoidal automorphism of the identity functor at a tensor product is the
tensor product of the components. -/
@[simp]
theorem autIdApp_tensor (X Y : C) : autIdApp u (X ⊗ Y) = autIdApp u X ⊗ᵢ autIdApp u Y := by
  ext
  have h := NatTrans.IsMonoidal.tensor (τ := (forgetAut (𝟭 C) u).asIso.hom) X Y
  -- The tensor comparisons of `𝟭 C` are identities by definition.
  exact (Category.id_comp _).symm.trans (h.trans (Category.comp_id _))

/-- The component of a monoidal automorphism of the identity functor at the unit is the identity. -/
@[simp]
theorem autIdApp_unit : autIdApp u (𝟙_ C) = Iso.refl (𝟙_ C) := by
  ext
  have h := NatTrans.IsMonoidal.unit (τ := (forgetAut (𝟭 C) u).asIso.hom)
  -- The unit comparison of `𝟭 C` is the identity by definition.
  exact (Category.id_comp _).symm.trans h

end AutIdApp

end CategoryTheory.LaxMonoidalFunctor

namespace CategoryTheory.NatTrans.IsMonoidal

open MonoidalCategory Functor.LaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The composite of two monoidal natural isomorphisms is monoidal. -/
instance {F G H : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal] (u : F ≅ G) (v : G ≅ H)
    [NatTrans.IsMonoidal u.hom] [NatTrans.IsMonoidal v.hom] : NatTrans.IsMonoidal (u ≪≫ v).hom :=
  inferInstanceAs (NatTrans.IsMonoidal (u.hom ≫ v.hom))

/-- The inverse of a monoidal natural isomorphism is monoidal. -/
instance {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (u : F ≅ G) [NatTrans.IsMonoidal u.hom] :
    NatTrans.IsMonoidal u.symm.hom :=
  inferInstanceAs (NatTrans.IsMonoidal u.inv)

/-- A natural transformation `τ : L ⋙ W ⟶ G`, where `L`, `W` and `G` are lax monoidal functors, is
monoidal if it is compatible with the unit and tensor comparisons. Those of `L ⋙ W` are written in
terms of the comparisons of `L` and `W`. -/
theorem of_functor_comp {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] {L : C ⥤ D}
    {W : D ⥤ E} {G : C ⥤ E} [L.LaxMonoidal] [W.LaxMonoidal] [G.LaxMonoidal] (τ : L ⋙ W ⟶ G)
    (hε : ε W ≫ W.map (ε L) ≫ τ.app (𝟙_ C) = ε G)
    (hμ : ∀ X Y, μ W (L.obj X) (L.obj Y) ≫ W.map (μ L X Y) ≫ τ.app (X ⊗ Y) =
      (τ.app X ⊗ₘ τ.app Y) ≫ μ G X Y) :
    τ.IsMonoidal where
  unit := by rw [comp_ε, Category.assoc, hε]
  tensor X Y := by rw [comp_μ, Category.assoc, hμ]

open Functor.OplaxMonoidal in
/-- A natural transformation between strong monoidal functors is monoidal if it commutes
with the oplax unit and tensor comparisons. -/
theorem of_oplax {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G)
    (hη : τ.app (𝟙_ C) ≫ η G = η F)
    (hδ : ∀ X Y, τ.app (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y)) :
    τ.IsMonoidal where
  unit := by
    rw [← cancel_mono (η G), Category.assoc, hη, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  tensor X Y := by
    rw [← cancel_epi (δ F X Y), ← cancel_mono (δ G X Y), Functor.Monoidal.δ_μ_assoc,
      Category.assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id, hδ]

open Functor.OplaxMonoidal in
/-- A monoidal natural transformation between strong monoidal functors commutes with the oplax
tensor comparisons `δ`. -/
@[reassoc]
theorem δ_comp_tensorHom_app {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) [τ.IsMonoidal]
    (X Y : C) : δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y) = τ.app (X ⊗ Y) ≫ δ G X Y := by
  rw [← cancel_epi (μ F X Y), Functor.Monoidal.μ_δ_assoc, IsMonoidal.tensor_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id]

open Functor.OplaxMonoidal in
/-- A monoidal natural transformation between strong monoidal functors commutes with the oplax
unit comparisons `η`. -/
@[reassoc (attr := simp)]
theorem app_comp_η {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) [τ.IsMonoidal] :
    τ.app (𝟙_ C) ≫ η G = η F := by
  rw [← cancel_epi (ε F), IsMonoidal.unit_assoc, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]

/-- **The unit condition follows from the tensor condition.** A natural transformation `τ` between
lax monoidal functors that is an epimorphism at the tensor unit and compatible with the
tensorators is monoidal. -/
theorem of_tensor {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (τ : F ⟶ G)
    [Epi (τ.app (𝟙_ C))]
    (h : ∀ X Y, μ F X Y ≫ τ.app (X ⊗ Y) = (τ.app X ⊗ₘ τ.app Y) ≫ μ G X Y) :
    τ.IsMonoidal where
  unit := by
    -- `G.obj (𝟙_ C)` is a monoid in `D` with multiplication
    -- `μ G (𝟙_ C) (𝟙_ C) ≫ G.map (λ_ (𝟙_ C)).hom` and unit `ε G`. Transporting the left
    -- unitality of `F` along the epimorphism `τ.app (𝟙_ C)` makes `ε F ≫ τ.app (𝟙_ C)` a left
    -- unit for this multiplication (`hl`), while `ε G` is a right unit (`hr`) because the two
    -- unitors of `𝟙_ C` agree; a left unit and a right unit of a multiplication are equal.
    have hl : (ε F ≫ τ.app (𝟙_ C)) ▷ G.obj (𝟙_ C) ≫ μ G (𝟙_ C) (𝟙_ C) ≫
        G.map (λ_ (𝟙_ C)).hom = (λ_ (G.obj (𝟙_ C))).hom := by
      have : Epi (𝟙_ D ◁ τ.app (𝟙_ C)) := by rw [id_whiskerLeft]; infer_instance
      rw [← cancel_epi (𝟙_ D ◁ τ.app (𝟙_ C))]
      have e : 𝟙_ D ◁ τ.app (𝟙_ C) ≫ (ε F ≫ τ.app (𝟙_ C)) ▷ G.obj (𝟙_ C) =
          ε F ▷ F.obj (𝟙_ C) ≫ (τ.app (𝟙_ C) ⊗ₘ τ.app (𝟙_ C)) := by
        rw [comp_whiskerRight, ← Category.assoc, whisker_exchange, Category.assoc,
          ← tensorHom_def']
      calc 𝟙_ D ◁ τ.app (𝟙_ C) ≫ (ε F ≫ τ.app (𝟙_ C)) ▷ G.obj (𝟙_ C) ≫
            μ G (𝟙_ C) (𝟙_ C) ≫ G.map (λ_ (𝟙_ C)).hom
          = ε F ▷ F.obj (𝟙_ C) ≫ (τ.app (𝟙_ C) ⊗ₘ τ.app (𝟙_ C)) ≫ μ G (𝟙_ C) (𝟙_ C) ≫
              G.map (λ_ (𝟙_ C)).hom := by rw [← Category.assoc, e, Category.assoc]
        _ = ε F ▷ F.obj (𝟙_ C) ≫ μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom ≫
              τ.app (𝟙_ C) := by
            rw [← reassoc_of% h, τ.naturality]
        _ = (λ_ (F.obj (𝟙_ C))).hom ≫ τ.app (𝟙_ C) := by rw [← left_unitality_assoc]
        _ = 𝟙_ D ◁ τ.app (𝟙_ C) ≫ (λ_ (G.obj (𝟙_ C))).hom := by rw [leftUnitor_naturality]
    have hr : G.obj (𝟙_ C) ◁ ε G ≫ μ G (𝟙_ C) (𝟙_ C) ≫ G.map (λ_ (𝟙_ C)).hom =
        (ρ_ (G.obj (𝟙_ C))).hom := by
      rw [unitors_equal, right_unitality]
    calc ε F ≫ τ.app (𝟙_ C)
        = (λ_ (𝟙_ D)).inv ≫ (ε F ≫ τ.app (𝟙_ C)) ▷ 𝟙_ D ≫ (ρ_ (G.obj (𝟙_ C))).hom := by
          rw [rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
      _ = (λ_ (𝟙_ D)).inv ≫ 𝟙_ D ◁ ε G ≫ (λ_ (G.obj (𝟙_ C))).hom := by
          rw [← hr, ← whisker_exchange_assoc, hl]
      _ = ε G := by rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
  tensor := h

/-- A natural transformation `τ : F ⟶ F'` is monoidal when its right whiskering with a faithful
lax monoidal functor `G` is, provided that the tensorators of `G` at the values of `F` are
epimorphisms. This holds in particular for every faithful strong monoidal functor `G`. No
condition on the unit comparison of `G` is needed. -/
theorem of_whiskerRight {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] {F F' : C ⥤ D}
    [F.LaxMonoidal] [F'.LaxMonoidal] (τ : F ⟶ F') (G : D ⥤ E) [G.LaxMonoidal] [G.Faithful]
    [∀ X Y : C, Epi (μ G (F.obj X) (F.obj Y))]
    [NatTrans.IsMonoidal (Functor.whiskerRight τ G)] : NatTrans.IsMonoidal τ where
  unit := by
    have h : ε G ≫ G.map (ε F ≫ τ.app (𝟙_ C)) = ε G ≫ G.map (ε F') := by
      simpa [comp_ε] using NatTrans.IsMonoidal.unit (τ := Functor.whiskerRight τ G)
    -- By left unitality of `G`, a morphism `f` out of `𝟙_ D` is determined by `ε G ≫ G.map f`.
    have key (f : 𝟙_ D ⟶ F'.obj (𝟙_ C)) : G.map ((λ_ (𝟙_ D)).inv ≫ f ▷ 𝟙_ D) =
        (λ_ (G.obj (𝟙_ D))).inv ≫ (ε G ≫ G.map f) ▷ G.obj (𝟙_ D) ≫
          μ G (F'.obj (𝟙_ C)) (𝟙_ D) := by
      rw [G.map_comp, ← left_unitality_inv, comp_whiskerRight]
      simp only [Category.assoc, μ_natural_left]
    have hw := G.map_injective ((key _).trans ((congrArg (fun f ↦ (λ_ (G.obj (𝟙_ D))).inv ≫
      f ▷ G.obj (𝟙_ D) ≫ μ G (F'.obj (𝟙_ C)) (𝟙_ D)) h).trans (key _).symm))
    rwa [cancel_epi, whiskerRight_iff] at hw
  tensor X Y := G.map_injective <| by
    have h := NatTrans.IsMonoidal.tensor (τ := Functor.whiskerRight τ G) X Y
    simp only [comp_μ, Functor.whiskerRight_app, Category.assoc, μ_natural_assoc, cancel_epi] at h
    simpa using h

/-- For a monoidal equivalence `H`, the isomorphism `F ⋙ H.inverse ≅ G` that
`CategoryTheory.Iso.compInverseIso` makes from a monoidal isomorphism `F ≅ G ⋙ H.functor` is
monoidal. -/
instance isMonoidal_compInverseIso_hom {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    {H : D ≌ E} [H.functor.Monoidal] [H.inverse.Monoidal] [H.IsMonoidal] {F : C ⥤ E} {G : C ⥤ D}
    [F.LaxMonoidal] [G.LaxMonoidal] (i : F ≅ G ⋙ H.functor) [NatTrans.IsMonoidal i.hom] :
    NatTrans.IsMonoidal (Iso.compInverseIso i).hom := by
  have : NatTrans.IsMonoidal H.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal H.unit)
  simp only [Iso.compInverseIso, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Iso.symm_hom]
  infer_instance

/-- For a monoidal equivalence `H`, the isomorphism `F ≅ H.inverse ⋙ G` that
`CategoryTheory.Iso.isoInverseComp` makes from a monoidal isomorphism `H.functor ⋙ F ≅ G` is
monoidal. -/
instance isMonoidal_isoInverseComp_hom {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    {H : C ≌ D} [H.functor.Monoidal] [H.inverse.Monoidal] [H.IsMonoidal] {F : D ⥤ E} {G : C ⥤ E}
    [F.LaxMonoidal] [G.LaxMonoidal] (i : H.functor ⋙ F ≅ G) [NatTrans.IsMonoidal i.hom] :
    NatTrans.IsMonoidal (Iso.isoInverseComp i).hom := by
  let r := H.laxMonoidalRoundTripIso (LaxMonoidalFunctor.of F)
  -- Name the composite functor which `r` ends at, so that instance search can see it.
  let j : F ⟶ H.inverse ⋙ H.functor ⋙ F := r.hom.hom
  have : NatTrans.IsMonoidal j := r.hom.isMonoidal
  have h : (Iso.isoInverseComp i).hom = j ≫ Functor.whiskerLeft H.inverse i.hom := by
    ext X
    have hj : j.app X = F.map (H.counitIso.inv.app X) :=
      H.laxMonoidalRoundTripIso_hom_app (LaxMonoidalFunctor.of F) X
    simp [hj]
  rw [h]
  infer_instance

/-- The comparison of two right adjoints is monoidal if both adjunctions are
compatible with the same oplax monoidal structure on their left adjoint. -/
theorem of_isMonoidal_ofNatIsoRight {F : C ⥤ D} {G H : D ⥤ C}
    [F.OplaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal] (adj : F ⊣ G) (e : G ≅ H)
    [adj.IsMonoidal] [(adj.ofNatIsoRight e).IsMonoidal] : NatTrans.IsMonoidal e.hom where
  unit := by
    rw [Adjunction.IsMonoidal.leftAdjoint_ε (adj := adj),
      Adjunction.IsMonoidal.leftAdjoint_ε (adj := adj.ofNatIsoRight e)]
    simp only [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
      Category.assoc, e.hom.naturality]
  tensor A B := by
    rw [Adjunction.IsMonoidal.leftAdjoint_μ (adj := adj),
      Adjunction.IsMonoidal.leftAdjoint_μ (adj := adj.ofNatIsoRight e)]
    simp only [Adjunction.ofNatIsoRight_unit, Adjunction.ofNatIsoRight_counit,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    simp only [Category.assoc]
    -- The transported adjunction has the same left functor. Its composites with H
    -- must reduce on objects before the naturality equations match.
    rw [← Adjunction.unit_naturality_assoc]
    erw [e.hom.naturality]
    rw [e.hom.naturality_assoc,
      ← H.map_comp, ← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom]
    simp only [← Category.assoc, ← F.map_comp, Iso.hom_inv_id_app, F.map_id, Category.id_comp]

end CategoryTheory.NatTrans.IsMonoidal

namespace CategoryTheory.NatTrans

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]

/-- A monoidal natural transformation `τ : F ⟶ G` between strong monoidal functors is compatible
with the images of a morphism `f : X ⊗ Y ⟶ 𝟙_ C` into the unit, such as an evaluation:
`(τ_X ⊗ τ_Y) ≫ μ^G ≫ G f ≫ η^G = μ^F ≫ F f ≫ η^F`. In particular `τ` carries the evaluation of
the image under `F` of an exact pairing to that of its image under `G`. -/
@[reassoc]
theorem tensorHom_app_comp_μ_map_comp_η (τ : F ⟶ G) [τ.IsMonoidal] {X Y : C}
    (f : X ⊗ Y ⟶ 𝟙_ C) :
    (τ.app X ⊗ₘ τ.app Y) ≫ μ G X Y ≫ G.map f ≫ η G = μ F X Y ≫ F.map f ≫ η F := by
  rw [← IsMonoidal.tensor_assoc, ← τ.naturality_assoc, IsMonoidal.app_comp_η]

/-- A monoidal natural transformation `τ : F ⟶ G` between strong monoidal functors is compatible
with the images of a morphism `g : 𝟙_ C ⟶ X ⊗ Y` out of the unit, such as a coevaluation:
`ε^F ≫ F g ≫ δ^F ≫ (τ_X ⊗ τ_Y) = ε^G ≫ G g ≫ δ^G`. In particular `τ` carries the coevaluation
of the image under `F` of an exact pairing to that of its image under `G`. -/
@[reassoc]
theorem ε_map_comp_δ_comp_tensorHom_app (τ : F ⟶ G) [τ.IsMonoidal] {X Y : C}
    (g : 𝟙_ C ⟶ X ⊗ Y) :
    ε F ≫ F.map g ≫ δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y) = ε G ≫ G.map g ≫ δ G X Y := by
  rw [IsMonoidal.δ_comp_tensorHom_app, τ.naturality_assoc, IsMonoidal.unit_assoc]

end CategoryTheory.NatTrans

namespace TauCeti

open CategoryTheory

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
variable (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]

/-- Bundled strong monoidal functors. They form a category whose morphisms are the monoidal
natural transformations, which embeds fully faithfully into `LaxMonoidalFunctor C D`. -/
structure MonoidalFunctor extends C ⥤ D where
  /-- The strong monoidal structure of the underlying functor. -/
  monoidal : toFunctor.Monoidal := by infer_instance

namespace MonoidalFunctor

attribute [instance] monoidal

variable {C D}

/-- Constructor for `MonoidalFunctor C D`. -/
@[expose, simps toFunctor]
def of (F : C ⥤ D) [F.Monoidal] : MonoidalFunctor C D where
  toFunctor := F

/-- The underlying lax monoidal functor of a strong monoidal functor. It is reducible, so that
instance search sees the strong monoidal structure on the functor underlying it. -/
abbrev toLaxMonoidalFunctor (F : MonoidalFunctor C D) : LaxMonoidalFunctor C D where
  toFunctor := F.toFunctor

/-- Strong monoidal functors and monoidal natural transformations: the category induced from
`LaxMonoidalFunctor C D` along `toLaxMonoidalFunctor`. -/
instance : Category (MonoidalFunctor C D) :=
  inferInstanceAs (Category (InducedCategory _ toLaxMonoidalFunctor))

@[ext]
theorem hom_ext {F G : MonoidalFunctor C D} {α β : F ⟶ G} (h : α.hom.hom = β.hom.hom) : α = β :=
  InducedCategory.hom_ext (LaxMonoidalFunctor.hom_ext h)

@[simp]
theorem id_hom (F : MonoidalFunctor C D) :
    InducedCategory.Hom.hom (𝟙 F) = 𝟙 F.toLaxMonoidalFunctor :=
  (rfl)

@[reassoc, simp]
theorem comp_hom {F G H : MonoidalFunctor C D} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).hom = α.hom ≫ β.hom :=
  (rfl)

/-- Constructor for morphisms of strong monoidal functors. -/
@[expose, simps]
def homMk {F G : MonoidalFunctor C D} (f : F.toFunctor ⟶ G.toFunctor) [NatTrans.IsMonoidal f] :
    F ⟶ G :=
  ⟨⟨f, ‹NatTrans.IsMonoidal f›⟩⟩

/-- Constructor for isomorphisms of strong monoidal functors. -/
@[expose, simps]
def isoMk {F G : MonoidalFunctor C D} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsMonoidal e.hom] : F ≅ G where
  hom := homMk e.hom
  inv := homMk e.inv
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- A morphism of strong monoidal functors is an isomorphism as soon as its underlying natural
transformation is one. -/
theorem isIso_of_isIso_hom_hom {F G : MonoidalFunctor C D} (α : F ⟶ G) [IsIso α.hom.hom] :
    IsIso α :=
  have : NatTrans.IsMonoidal (asIso α.hom.hom).hom := α.hom.isMonoidal
  (isoMk (asIso α.hom.hom)).isIso_hom

variable (C D) in
/-- The forgetful functor from strong to lax monoidal functors. -/
@[expose, simps! obj map]
def forget : MonoidalFunctor C D ⥤ LaxMonoidalFunctor C D :=
  inducedFunctor _

variable (C D) in
/-- The forgetful functor from strong to lax monoidal functors is fully faithful. -/
def fullyFaithfulForget : (forget C D).FullyFaithful :=
  fullyFaithfulInducedFunctor _

instance : (forget C D).Full :=
  (fullyFaithfulForget C D).full

instance : (forget C D).Faithful :=
  (fullyFaithfulForget C D).faithful

/-- The natural isomorphism between the underlying functors of an isomorphism of strong monoidal
functors. -/
@[expose, simps]
def toFunctorIso {F G : MonoidalFunctor C D} (e : F ≅ G) : F.toFunctor ≅ G.toFunctor where
  hom := e.hom.hom.hom
  inv := e.inv.hom.hom
  hom_inv_id := congrArg (fun α ↦ α.hom.hom) e.hom_inv_id
  inv_hom_id := congrArg (fun α ↦ α.hom.hom) e.inv_hom_id

instance {F G : MonoidalFunctor C D} (e : F ≅ G) : NatTrans.IsMonoidal (toFunctorIso e).hom :=
  e.hom.hom.isMonoidal

variable {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- The composite of two bundled strong monoidal functors. -/
abbrev comp (F : MonoidalFunctor C D) (G : MonoidalFunctor D E) : MonoidalFunctor C E :=
  of (F.toFunctor ⋙ G.toFunctor)

/-- Precomposition with a strong monoidal functor `F : MonoidalFunctor C D`, acting on monoidal
natural transformations by left whiskering. -/
@[expose, simps! obj map_hom_hom]
def whiskeringLeft (F : MonoidalFunctor C D) (E : Type u₃) [Category.{v₃} E]
    [MonoidalCategory E] : MonoidalFunctor D E ⥤ MonoidalFunctor C E where
  obj G := F.comp G
  -- The monoidality of `β.hom.hom` is a structure field rather than an instance, and instance
  -- search does not match the lax structures of the composites, so it is supplied explicitly.
  map {G G'} β := @homMk _ _ _ _ _ _ (F.comp G) (F.comp G')
    (Functor.whiskerLeft F.toFunctor β.hom.hom)
    (@NatTrans.IsMonoidal.whiskerLeft _ _ _ _ _ _ _ _ _ F.toFunctor _ _ _ _ _ β.hom.hom
      β.hom.isMonoidal)

end MonoidalFunctor

end TauCeti
