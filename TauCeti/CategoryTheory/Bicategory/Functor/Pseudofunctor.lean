/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Functor.Currying
public import TauCeti.CategoryTheory.Bicategory.Functor.Prelax

/-!
# Extensionality, composition, underlying lax functors, and pullbacks for pseudofunctors

Composition is associative on the full pseudofunctor data (`Pseudofunctor.comp_assoc`), and its
actions on objects, 1-morphisms, 2-morphisms, and comparison isomorphisms expand
componentwise (`Pseudofunctor.comp_obj`, `Pseudofunctor.comp_map`, `Pseudofunctor.comp_map₂`,
`Pseudofunctor.comp_mapId_hom`, `Pseudofunctor.comp_mapId_inv`, `Pseudofunctor.comp_mapComp_hom`,
`Pseudofunctor.comp_mapComp_inv`).

The composition comparison is natural in the pair of composable 1-morphisms
(`Pseudofunctor.mapCompNatIso`). We bundle it as a natural isomorphism between composing then
applying a hom-functor and applying the two hom-functors then composing.

Extensionality of pseudofunctors (`Pseudofunctor.hext`, `Pseudofunctor.ext_toLax`) and
compatibility of `toLax` with identity and composition (`Pseudofunctor.id_toLax`,
`Pseudofunctor.comp_toLax`), the unit laws for pseudofunctor composition
(`Pseudofunctor.id_comp`, `Pseudofunctor.comp_id`), together with
pulling back bicategorical operations through a locally fully faithful pseudofunctor.

For a locally fully faithful pseudofunctor, local preimages preserve whiskering and coherence
after inserting the pseudofunctor's comparison maps. These formulas supply the coherence laws
for inverse constructions, including when the comparisons reduce to identities for a strict
2-functor.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Pseudofunctor

open Bicategory

/-- A family of comparison isomorphisms for a pair of arrows agrees with `F.mapComp'`
at every factorization if it agrees with `F.mapComp` at the composite itself. -/
lemma mapComp'_eq_of_mapComp {A B : Type*} [Bicategory A] [Bicategory B] (F : A ⥤ᵖ B)
    {p q r : A} (g : p ⟶ q) (h : q ⟶ r)
    (c : ∀ k : p ⟶ r, g ≫ h = k → (F.map k ≅ F.map g ≫ F.map h))
    (hc : F.mapComp g h = c (g ≫ h) rfl) (k : p ⟶ r) (hk : g ≫ h = k) :
    F.mapComp' g h k hk = c k hk := by
  subst hk
  exact (F.mapComp'_eq_mapComp g h).trans hc

/-- Composition of pseudofunctors is associative, including the comparison isomorphisms. -/
theorem comp_assoc
    {C₁ : Type*} [Bicategory C₁] {C₂ : Type*} [Bicategory C₂]
    {C₃ : Type*} [Bicategory C₃] {C₄ : Type*} [Bicategory C₄]
    (F : C₁ ⥤ᵖ C₂) (G : C₂ ⥤ᵖ C₃) (H : C₃ ⥤ᵖ C₄) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  -- Reduce the composition constructors; their underlying prelax maps associate definitionally.
  dsimp only [Pseudofunctor.comp]
  congr 1
  · funext a
    apply Iso.ext
    exact (congrArg (· ≫ (H.mapId (G.obj (F.obj a))).hom)
      (H.map₂_comp (G.map₂ (F.mapId a).hom) (G.mapId (F.obj a)).hom)).trans
      (Category.assoc _ _ _)
  · funext a b c f g
    apply Iso.ext
    exact (congrArg (· ≫ (H.mapComp (G.map (F.map f)) (G.map (F.map g))).hom)
      (H.map₂_comp (G.map₂ (F.mapComp f g).hom) (G.mapComp (F.map f) (F.map g)).hom)).trans
      (Category.assoc _ _ _)

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Functors with equal underlying prelax functors and heterogeneously equal comparison
maps are equal. -/
theorem hext {F G : B ⥤ᵖ C}
    (hpre : F.toPrelaxFunctor = G.toPrelaxFunctor)
    (hid : ∀ a : B, HEq (F.mapId a) (G.mapId a))
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), HEq (F.mapComp f g) (G.mapComp f g)) :
    F = G := by
  cases F with | mk Fpre Fid Fcomp =>
  cases G with | mk Gpre Gid Gcomp =>
  dsimp only at hpre
  subst hpre
  have hid' : @Fid = @Gid := by funext a; exact eq_of_heq (hid a)
  subst hid'
  have hcomp' : @Fcomp = @Gcomp := by funext a b c f g; exact eq_of_heq (hcomp f g)
  subst hcomp'
  rfl

/-- A pseudofunctor is determined by its underlying lax functor. -/
theorem ext_toLax {F G : B ⥤ᵖ C} (h : F.toLax = G.toLax) : F = G := by
  have hid : ∀ a : B, HEq (F.mapId a).inv (G.mapId a).inv := fun a ↦
    congr_arg_heq (fun K : B ⥤ᴸ C ↦ K.mapId a) h
  have hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      HEq (F.mapComp f g).inv (G.mapComp f g).inv := fun f g ↦
    congr_arg_heq (fun K : B ⥤ᴸ C ↦ K.mapComp f g) h
  cases F with | mk Fpre Fid Fcomp =>
  cases G with | mk Gpre Gid Gcomp =>
  have hpre : Fpre = Gpre := congrArg LaxFunctor.toPrelaxFunctor h
  subst hpre
  have hi : Fid = Gid := by funext a; exact Iso.ext_inv (eq_of_heq (hid a))
  subst hi
  have hc : @Fcomp = @Gcomp := by funext a b c f g; exact Iso.ext_inv (eq_of_heq (hcomp f g))
  subst hc
  rfl

@[simp]
theorem id_toLax : (id B).toLax = LaxFunctor.id B := (rfl)

/-- Passing to the underlying lax functor commutes with composition. -/
@[simp]
theorem comp_toLax {D : Type u₃} [Bicategory.{w₃, v₃} D] (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) :
    (F.comp G).toLax = F.toLax.comp G.toLax := (rfl)

/-- A composite pseudofunctor acts on objects by applying the two object maps in sequence. -/
theorem comp_obj {D : Type u₃} [Bicategory.{w₃, v₃} D] (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (a : B) :
    (F.comp G).obj a = G.obj (F.obj a) := rfl

/-- A composite pseudofunctor acts on 1-morphisms by applying the two morphism maps in sequence. -/
theorem comp_map {D : Type u₃} [Bicategory.{w₃, v₃} D] (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    {a b : B} (f : a ⟶ b) : (F.comp G).map f = G.map (F.map f) := rfl

/-- A composite pseudofunctor acts on 2-morphisms by applying the two 2-morphism maps in
sequence. -/
theorem comp_map₂ {D : Type u₃} [Bicategory.{w₃, v₃} D] (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : (F.comp G).map₂ η = G.map₂ (F.map₂ η) := rfl

/-- The forward identity comparison of a composite pseudofunctor. -/
theorem comp_mapId_hom {D : Type u₃} [Bicategory.{w₃, v₃} D] (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (a : B) :
    ((F.comp G).mapId a).hom = G.map₂ (F.mapId a).hom ≫ (G.mapId (F.obj a)).hom := rfl

/-- The inverse identity comparison of a composite pseudofunctor. -/
theorem comp_mapId_inv {D : Type u₃} [Bicategory.{w₃, v₃} D] (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (a : B) :
    ((F.comp G).mapId a).inv = (G.mapId (F.obj a)).inv ≫ G.map₂ (F.mapId a).inv := rfl

/-- The forward composition comparison of a composite pseudofunctor. -/
theorem comp_mapComp_hom {D : Type u₃} [Bicategory.{w₃, v₃} D] (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((F.comp G).mapComp f g).hom =
      G.map₂ (F.mapComp f g).hom ≫ (G.mapComp (F.map f) (F.map g)).hom := rfl

/-- The inverse composition comparison of a composite pseudofunctor. -/
theorem comp_mapComp_inv {D : Type u₃} [Bicategory.{w₃, v₃} D] (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((F.comp G).mapComp f g).inv =
      (G.mapComp (F.map f) (F.map g)).inv ≫ G.map₂ (F.mapComp f g).inv := rfl

/-- Composing a pseudofunctor on the left with the identity pseudofunctor leaves it unchanged. -/
@[simp]
theorem id_comp (F : B ⥤ᵖ C) : (id B).comp F = F := by
  refine hext rfl (fun a ↦ heq_of_eq (Iso.ext ?_)) (fun f g ↦ heq_of_eq (Iso.ext ?_))
  · rw [comp_mapId]
    -- `((id B).comp F).obj a` agrees definitionally with `F.obj a` in the `homCategory` instance.
    erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, id_mapId, Iso.refl_hom,
      PrelaxFunctor.map₂_id, Category.id_comp]
    rfl
  · rw [comp_mapComp]
    -- `((id B).comp F).obj _` agrees definitionally with `F.obj _` in the `homCategory` instance.
    erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, id_mapComp, Iso.refl_hom,
      PrelaxFunctor.map₂_id, Category.id_comp]
    rfl

/-- Composing a pseudofunctor on the right with the identity pseudofunctor leaves it unchanged. -/
@[simp]
theorem comp_id (F : B ⥤ᵖ C) : F.comp (id C) = F := by
  refine hext rfl (fun a ↦ heq_of_eq (Iso.ext ?_)) (fun f g ↦ heq_of_eq (Iso.ext ?_))
  · rw [comp_mapId]
    -- `(F.comp (id C)).obj a` agrees definitionally with `F.obj a` in the `homCategory` instance.
    erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, id_mapId, Iso.refl_hom, Category.comp_id]
  · rw [comp_mapComp]
    -- `(F.comp (id C)).obj _` agrees definitionally with `F.obj _` in the `homCategory` instance.
    erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, id_mapComp, Iso.refl_hom, Category.comp_id]

/-- The inverse associator is mapped with all weak comparison isomorphisms retained. -/
theorem map₂_associator_inv (H : B ⥤ᵖ C) {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    H.map₂ (α_ f g h).inv = (H.mapComp f (g ≫ h)).hom ≫
      H.map f ◁ (H.mapComp g h).hom ≫ (α_ (H.map f) (H.map g) (H.map h)).inv ≫
        (H.mapComp f g).inv ▷ H.map h ≫ (H.mapComp (f ≫ g) h).inv := by
  have e : H.map₂Iso (α_ f g h) = H.mapComp (f ≫ g) h ≪≫
      whiskerRightIso (H.mapComp f g) (H.map h) ≪≫ α_ (H.map f) (H.map g) (H.map h) ≪≫
        whiskerLeftIso (H.map f) (H.mapComp g h).symm ≪≫
          (H.mapComp f (g ≫ h)).symm := by
    apply Iso.ext
    simpa only [H.map₂Iso_hom, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using H.map₂_associator f g h
  -- The inverse of map₂Iso is definitionally the mapped inverse 2-cell.
  change (H.map₂Iso (α_ f g h)).inv = _
  rw [e]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc]

section Comparisons

variable (Φ : B ⥤ᵖ C) {a b c d e : B}

/-- The comparison isomorphism for a composite of three `1`-morphisms. -/
abbrev mapComp₃ (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Φ.map ((f ≫ g) ≫ h) ≅ (Φ.map f ≫ Φ.map g) ≫ Φ.map h :=
  Φ.mapComp (f ≫ g) h ≪≫ whiskerRightIso (Φ.mapComp f g) (Φ.map h)

/-- The left whiskering of a cell between composites, with both composites left-associated. -/
theorem map₂_whiskerLeft_assoc (f : a ⟶ b) {g : b ⟶ c} {h : c ⟶ d} {g' : b ⟶ e} {h' : e ⟶ d}
    (τ : g ≫ h ⟶ g' ≫ h') :
    (α_ _ _ _).hom ≫ Φ.map f ◁ ((Φ.mapComp _ _).inv ≫ Φ.map₂ τ ≫ (Φ.mapComp _ _).hom) ≫
        (α_ _ _ _).inv =
      (mapComp₃ Φ f g h).inv ≫ Φ.map₂ ((α_ _ _ _).hom ≫ f ◁ τ ≫ (α_ _ _ _).inv) ≫
        (mapComp₃ Φ f g' h').hom := by
  simp [Φ.map₂_iso_inv]

/-- The right whiskering of a cell between composites, with the triple comparisons. -/
theorem map₂_whiskerRight_assoc {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ e} {g' : e ⟶ c}
    (τ : f ≫ g ⟶ f' ≫ g') (h : c ⟶ d) :
    ((Φ.mapComp _ _).inv ≫ Φ.map₂ τ ≫ (Φ.mapComp _ _).hom) ▷ Φ.map h =
      (mapComp₃ Φ f g h).inv ≫ Φ.map₂ (τ ▷ h) ≫ (mapComp₃ Φ f' g' h).hom := by
  simp

/-- Map a left-whiskered power followed by a cell into an identity, with comparisons. -/
theorem map₂_whiskerLeft_pow_comp {f : a ⟶ b} {g : b ⟶ a} (δ : f ⟶ f) (ε : g ≫ f ⟶ 𝟙 b) (r : ℕ) :
    Φ.map g ◁ (End.of (Φ.map₂ δ) ^ r).asHom ≫ (Φ.mapComp _ _).inv ≫ Φ.map₂ ε ≫ (Φ.mapId _).hom =
      (Φ.mapComp _ _).inv ≫ Φ.map₂ (g ◁ (End.of δ ^ r).asHom ≫ ε) ≫ (Φ.mapId _).hom := by
  simp [Φ.toPrelaxFunctor.asHom_pow_map₂]

/-- Map a cell out of an identity followed by a right-whiskered power, with comparisons. -/
theorem map₂_comp_whiskerRight_pow {f : a ⟶ b} {g : b ⟶ a} (δ : f ⟶ f) (η : 𝟙 a ⟶ f ≫ g) (r : ℕ) :
    ((Φ.mapId _).inv ≫ Φ.map₂ η ≫ (Φ.mapComp _ _).hom) ≫ (End.of (Φ.map₂ δ) ^ r).asHom ▷ Φ.map g =
      (Φ.mapId _).inv ≫ Φ.map₂ (η ≫ (End.of δ ^ r).asHom ▷ g) ≫ (Φ.mapComp _ _).hom := by
  simp [Φ.toPrelaxFunctor.asHom_pow_map₂]

end Comparisons

variable (F : B ⥤ᵖ C)

/-- The composition comparison is natural jointly in its two arguments. -/
def mapCompNatIso (a b c : B) :
    Functor.uncurry.obj (precomposing a b c) ⋙ F.mapFunctor a c ≅
      (F.mapFunctor a b).prod (F.mapFunctor b c) ⋙
        Functor.uncurry.obj (precomposing (F.obj a) (F.obj b) (F.obj c)) :=
  NatIso.ofComponents (fun x => F.mapComp x.1 x.2) (by
    intro X Y η
    -- Normalize objects and maps together, including the pseudofunctor's hom-functor.
    dsimp only [Functor.comp, Functor.uncurry, precomposing, precomp, Functor.prod,
      PrelaxFunctor.mapFunctor]
    rw [F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id])

/-- The forward component of the jointly natural composition comparison. -/
@[simp]
theorem mapCompNatIso_hom_app (a b c : B) (x : (a ⟶ b) × (b ⟶ c)) :
    (F.mapCompNatIso a b c).hom.app x = (F.mapComp x.1 x.2).hom := (rfl)

/-- The inverse component of the jointly natural composition comparison. -/
@[simp]
theorem mapCompNatIso_inv_app (a b c : B) (x : (a ⟶ b) × (b ⟶ c)) :
    (F.mapCompNatIso a b c).inv.app x = (F.mapComp x.1 x.2).inv := (rfl)

variable (hF : ∀ a b, (F.mapFunctor a b).FullyFaithful)

/-- Pull back left whiskering with the composition comparisons at its endpoints. -/
theorem preimage_whiskerLeft {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c}
    (α : F.map g ⟶ F.map g') :
    (hF a c).preimage ((F.mapComp f g).hom ≫ F.map f ◁ α ≫ (F.mapComp f g').inv) =
      f ◁ (hF b c).preimage α := by
  have hα : F.map₂ ((hF b c).preimage α) = α := (hF b c).map_preimage α
  calc
    _ = (hF a c).preimage (F.map₂ (f ◁ (hF b c).preimage α)) := by
      congr 1
      rw [F.map₂_whisker_left, hα]
      rfl
    _ = _ := (hF a c).preimage_map _

/-- Pull back right whiskering with the composition comparisons at its endpoints. -/
theorem preimage_whiskerRight {a b c : B} {f f' : a ⟶ b}
    (α : F.map f ⟶ F.map f') (g : b ⟶ c) :
    (hF a c).preimage ((F.mapComp f g).hom ≫ α ▷ F.map g ≫ (F.mapComp f' g).inv) =
      (hF a b).preimage α ▷ g := by
  have hα : F.map₂ ((hF a b).preimage α) = α := (hF a b).map_preimage α
  calc
    _ = (hF a c).preimage (F.map₂ ((hF a b).preimage α ▷ g)) := by
      congr 1
      rw [F.map₂_whisker_right, hα]
      rfl
    _ = _ := (hF a c).preimage_map _

/-- Pull back the left unitor with the identity and composition comparisons. -/
theorem preimage_leftUnitor {a b : B} (f : a ⟶ b) :
    (hF a b).preimage ((F.mapComp (𝟙 a) f).hom ≫
      (F.mapId a).hom ▷ F.map f ≫ (λ_ (F.map f)).hom) = (λ_ f).hom := by
  erw [← F.map₂_left_unitor]
  exact (hF a b).preimage_map _

/-- Pull back the right unitor with the identity and composition comparisons. -/
theorem preimage_rightUnitor {a b : B} (f : a ⟶ b) :
    (hF a b).preimage ((F.mapComp f (𝟙 b)).hom ≫
      F.map f ◁ (F.mapId b).hom ≫ (ρ_ (F.map f)).hom) = (ρ_ f).hom := by
  erw [← F.map₂_right_unitor]
  exact (hF a b).preimage_map _

/-- Pull back the associator with the composition comparisons for both bracketings. -/
theorem preimage_associator {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (hF a d).preimage ((F.mapComp (f ≫ g) h).hom ≫
      (F.mapComp f g).hom ▷ F.map h ≫ (α_ (F.map f) (F.map g) (F.map h)).hom ≫
      F.map f ◁ (F.mapComp g h).inv ≫ (F.mapComp f (g ≫ h)).inv) = (α_ f g h).hom := by
  erw [← F.map₂_associator]
  exact (hF a d).preimage_map _

end CategoryTheory.Pseudofunctor
