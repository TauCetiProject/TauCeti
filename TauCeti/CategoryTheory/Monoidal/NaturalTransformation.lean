/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal natural automorphisms and the category of strong monoidal functors

Mathlib makes the bundled lax monoidal functors `LaxMonoidalFunctor C D` into a category whose
morphisms are the monoidal natural transformations, so for a lax monoidal functor `F` the group
`Aut (LaxMonoidalFunctor.of F)` is the group of monoidal natural automorphisms of `F`. This file
adds the injective group homomorphism `CategoryTheory.LaxMonoidalFunctor.forgetAut F` to the
group `Aut F` of all natural automorphisms of `F`. Its values are typed as automorphisms of `F`
itself rather than of `(LaxMonoidalFunctor.of F).toFunctor`, so their components compose with
other morphisms out of `F.obj X` without unfolding `LaxMonoidalFunctor.of`.

The group `Aut (LaxMonoidalFunctor.of (𝟭 C))` of monoidal natural automorphisms of the identity
functor of a monoidal category, often written `Aut_⊗(𝟭_C)`, is commutative, like Mathlib's
centre `CategoryTheory.CatCenter C` of all natural endomorphisms of `𝟭 C`. It is the group
acting on the pivotal structures of a rigid monoidal category.

A natural transformation between lax monoidal functors that is an epimorphism at the tensor unit
and compatible with the tensorators is already monoidal: compatibility with the unit comparisons
follows (`CategoryTheory.NatTrans.IsMonoidal.of_tensor`).

Bundled strong monoidal functors `TauCeti.MonoidalFunctor C D`, with the monoidal natural
transformations as morphisms, embed fully faithfully into `LaxMonoidalFunctor C D`
(`TauCeti.MonoidalFunctor.fullyFaithfulForget`), and admit precomposition by any strong monoidal
functor (`TauCeti.MonoidalFunctor.precomp` with computation rules `precomp_obj` and
`precomp_map_hom_hom`, functoriality `precompNatIso`, and unit/composition isomorphisms
`precompIdIso` and `precompCompIso`). Their isomorphisms are the monoidal natural isomorphisms,
so the core of this category is the groupoid of strong monoidal functors in which universal
properties of free monoidal categories are stated. The category structure, induced from
`LaxMonoidalFunctor C D`, and its forgetful-functor API follow Mathlib's bundled lax braided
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

variable (C) in
/-- The monoidal natural automorphisms of the identity functor of a monoidal category commute. -/
instance : IsMulCommutative (Aut (LaxMonoidalFunctor.of (𝟭 C))) :=
  .of_comm fun u v ↦ Aut.ext (Iso.ext (hom_ext (NatTrans.id_comm v.asIso.hom.hom u.asIso.hom.hom)))

end CategoryTheory.LaxMonoidalFunctor

namespace CategoryTheory.NatTrans.IsMonoidal

open MonoidalCategory Functor.LaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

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

end CategoryTheory.NatTrans.IsMonoidal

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

/-- Component of the composite of two monoidal natural transformations. -/
theorem comp_hom_hom_app {F G H : MonoidalFunctor C D} (α : F ⟶ G) (β : G ⟶ H) (X : C) :
    (α ≫ β).hom.hom.app X = α.hom.hom.app X ≫ β.hom.hom.app X :=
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

section Precomp

variable {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- Precomposition by a strong monoidal functor, on bundled strong monoidal functors and monoidal
natural transformations. -/
@[expose] def precomp (F : C ⥤ D) [F.Monoidal] : MonoidalFunctor D E ⥤ MonoidalFunctor C E where
  obj G := .of (F ⋙ G.toFunctor)
  map α :=
    have : NatTrans.IsMonoidal α.hom.hom := α.hom.isMonoidal
    ⟨⟨Functor.whiskerLeft F α.hom.hom, NatTrans.IsMonoidal.whiskerLeft α.hom.hom⟩⟩
  map_id _ := hom_ext (by ext; rfl)
  map_comp _ _ := hom_ext (by ext; rfl)

/-- Precomposition sends a bundled strong monoidal functor `G` to
`MonoidalFunctor.of (F ⋙ G.toFunctor)`. -/
@[simp]
theorem precomp_obj (F : C ⥤ D) [F.Monoidal] (G : MonoidalFunctor D E) :
    (precomp F).obj G = .of (F ⋙ G.toFunctor) :=
  (rfl)

/-- Precomposition leaves the underlying functor equal to the ordinary composite. -/
theorem precomp_obj_toFunctor (F : C ⥤ D) [F.Monoidal] (G : MonoidalFunctor D E) :
    ((precomp F).obj G).toFunctor = F ⋙ G.toFunctor :=
  (rfl)

/-- Precomposition acts on a monoidal natural transformation by ordinary left whiskering on its
underlying natural transformation. -/
@[simp]
theorem precomp_map_hom_hom (F : C ⥤ D) [F.Monoidal] {G H : MonoidalFunctor D E} (α : G ⟶ H) :
    ((precomp F).map α).hom.hom = Functor.whiskerLeft F α.hom.hom :=
  (rfl)

/-- A monoidal natural isomorphism between strong monoidal functors induces a natural isomorphism
between the corresponding precomposition functors. -/
def precompNatIso {F₁ F₂ : C ⥤ D} [F₁.Monoidal] [F₂.Monoidal] (e : F₁ ≅ F₂)
    [NatTrans.IsMonoidal e.hom] :
    precomp (E := E) F₁ ≅ precomp (E := E) F₂ :=
  NatIso.ofComponents
    (fun G ↦ @isoMk _ _ _ _ _ _ (.of _) (.of _) (Functor.isoWhiskerRight e G.toFunctor)
      (by simp only [Functor.isoWhiskerRight_hom]; exact NatTrans.IsMonoidal.whiskerRight e.hom))
    fun {G H} α ↦ hom_ext (NatTrans.ext (funext fun X ↦ by
      rw [comp_hom_hom_app, comp_hom_hom_app]
      -- `precomp.map` and `isoMk` unfold definitionally to `α.hom.hom.app (F₁.obj X)` and
      -- `H/G.toFunctor.map (e.hom.app X)`.
      exact (α.hom.hom.naturality (e.hom.app X)).symm))

@[simp]
theorem precompNatIso_hom_app_hom_hom {F₁ F₂ : C ⥤ D} [F₁.Monoidal] [F₂.Monoidal] (e : F₁ ≅ F₂)
    [NatTrans.IsMonoidal e.hom] (G : MonoidalFunctor D E) :
    ((precompNatIso (E := E) e).hom.app G).hom.hom = Functor.whiskerRight e.hom G.toFunctor :=
  (rfl)

/-- Precomposition by the identity functor is naturally isomorphic to the identity functor. -/
def precompIdIso : precomp (E := E) (𝟭 D) ≅ 𝟭 (MonoidalFunctor D E) :=
  NatIso.ofComponents
    (fun G ↦ @isoMk _ _ _ _ _ _ (.of _) G (Functor.leftUnitor G.toFunctor)
      (inferInstanceAs (NatTrans.IsMonoidal (Functor.leftUnitor G.toFunctor).hom)))
    fun {G H} α ↦ hom_ext (NatTrans.ext (funext fun X ↦ by
      rw [comp_hom_hom_app, comp_hom_hom_app]
      -- `leftUnitor` components are `𝟙 _` and `(precomp (𝟭 D)).map α` is `α` at `X`
      -- definitionally.
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

@[simp]
theorem precompIdIso_hom_app_hom_hom (G : MonoidalFunctor D E) :
    (precompIdIso (D := D) (E := E).hom.app G).hom.hom = (Functor.leftUnitor G.toFunctor).hom :=
  (rfl)

/-- Precomposition by a composite functor is naturally isomorphic to the composite of the
precomposition functors in contravariant order. -/
def precompCompIso {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B]
    (F : B ⥤ C) [F.Monoidal] (G : C ⥤ D) [G.Monoidal] :
    precomp (E := E) (F ⋙ G) ≅ precomp G ⋙ precomp F :=
  NatIso.ofComponents
    (fun H ↦ @isoMk _ _ _ _ _ _ (.of _) (.of _) (Functor.associator F G H.toFunctor)
      (inferInstanceAs (NatTrans.IsMonoidal (Functor.associator F G H.toFunctor).hom)))
    fun {H₁ H₂} α ↦ hom_ext (NatTrans.ext (funext fun X ↦ by
      rw [comp_hom_hom_app, comp_hom_hom_app]
      -- `associator` components are `𝟙 _` and both `precomp` composites act as `α` at
      -- `G.obj (F.obj X)` definitionally.
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

@[simp]
theorem precompCompIso_hom_app_hom_hom {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B]
    (F : B ⥤ C) [F.Monoidal] (G : C ⥤ D) [G.Monoidal] (H : MonoidalFunctor D E) :
    ((precompCompIso (E := E) F G).hom.app H).hom.hom =
      (Functor.associator F G H.toFunctor).hom :=
  (rfl)

end Precomp

end MonoidalFunctor

end TauCeti
