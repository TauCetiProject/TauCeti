/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.Prelax

/-!
# Forgetful projections, extensionality, unitors and reflection of strictness for strict 2-functors

Forgetting strictness preserves the identity and composition, including their pseudofunctor
comparison maps. These projections let proofs use the corresponding pseudofunctor API
without unfolding the strictly unitary intermediate structure.

A strict pseudofunctor is determined by its actions on objects, arrows and 2-cells:
its comparison isomorphisms are forced by strictness. This lets strict inverse laws
be proved from the underlying maps, without comparing redundant coherence data.

The inverse unitors are preserved up to the equality transports supplied by strictness.

A strict 2-functor faithful on 2-cells reflects the required equalities of coherence
isomorphisms once the source arrow laws are known. Injectivity on arrows suffices
to reflect those laws from a strict target bicategory as well.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.StrictPseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

variable (B) in
/-- Forgetting strictness sends the identity strict 2-functor to the identity pseudofunctor. -/
@[simp]
theorem id_toPseudofunctor : (id B).toPseudofunctor = Pseudofunctor.id B := (rfl)

/-- Forgetting strictness preserves composition, including the comparison maps. -/
@[simp]
theorem comp_toPseudofunctor {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D) :
    (F.comp G).toPseudofunctor = F.toPseudofunctor.comp G.toPseudofunctor := (rfl)

/-- Strict 2-functors with the same underlying prelax functor are equal. -/
@[ext]
theorem ext {F G : StrictPseudofunctor B C}
    (h : F.toPrelaxFunctor = G.toPrelaxFunctor) : F = G := by
  rcases F with ⟨⟨⟨F, Fi, Fc, _⟩, _, hFi⟩, _, hFc⟩
  rcases G with ⟨⟨⟨G, Gi, Gc, _⟩, _, hGi⟩, _, hGc⟩
  cases h
  have hi : Fi = Gi := by
    funext a
    exact (hFi a).trans (hGi a).symm
  have hc : @Fc = @Gc := by
    funext a b c f g
    exact (hFc f g).trans (hGc f g).symm
  cases hi
  cases hc
  rfl

/-- Pointwise extensionality for strict 2-functors. Heterogeneous equalities allow the
object and arrow maps to be compared without manually transporting 2-cells. -/
theorem hext {F G : StrictPseudofunctor B C}
    (h_obj : ∀ a, F.obj a = G.obj a)
    (h_map : ∀ {a b : B} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (h_map₂ : ∀ {a b : B} {f g : a ⟶ b} (α : f ⟶ g), HEq (F.map₂ α) (G.map₂ α)) :
    F = G :=
  ext (PrelaxFunctor.hext h_obj h_map h_map₂)

open Bicategory

/-- A strict 2-functor preserves the inverse left unitor up to its strictness transports. -/
theorem map₂_leftUnitor_inv (F : StrictPseudofunctor B C) {a b : B} (f : a ⟶ b) :
    F.map₂ (λ_ f).inv =
      (λ_ (F.map f)).inv ≫
        eqToHom (Eq.symm (by rw [F.map_comp, F.map_id] :
          F.map (𝟙 a ≫ f) = 𝟙 (F.obj a) ≫ F.map f)) := by
  simpa only [Pseudofunctor.toLax_toPrelaxFunctor, Pseudofunctor.toLax_mapId,
    Pseudofunctor.toLax_mapComp, F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.inv,
    eqToHom_whiskerRight, eqToHom_trans] using
    F.toPseudofunctor.toLax.map₂_leftUnitor f

/-- A strict 2-functor preserves the inverse right unitor up to its strictness transports. -/
theorem map₂_rightUnitor_inv (F : StrictPseudofunctor B C) {a b : B} (f : a ⟶ b) :
    F.map₂ (ρ_ f).inv =
      (ρ_ (F.map f)).inv ≫
        eqToHom (Eq.symm (by rw [F.map_comp, F.map_id] :
          F.map (f ≫ 𝟙 b) = F.map f ≫ 𝟙 (F.obj b))) := by
  simpa only [Pseudofunctor.toLax_toPrelaxFunctor, Pseudofunctor.toLax_mapId,
    Pseudofunctor.toLax_mapComp, F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_trans] using
    F.toPseudofunctor.toLax.map₂_rightUnitor f

/-- A locally faithful strict 2-functor into a strict bicategory reflects the
coherence equalities when composition of source arrows is strictly unital and associative. -/
theorem strict_of_faithful (F : StrictPseudofunctor B C)
    (hi : ∀ {a b : B} (f : a ⟶ b), 𝟙 a ≫ f = f)
    (hr : ∀ {a b : B} (f : a ⟶ b), f ≫ 𝟙 b = f)
    (ha : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
      (f ≫ g) ≫ h = f ≫ g ≫ h)
    [∀ a b, (F.mapFunctor a b).Faithful] [Bicategory.Strict C] : Bicategory.Strict B := by
  refine ⟨hi, hr, ha, ?_, ?_, ?_⟩
  · intro a b f
    apply Iso.ext
    apply (F.mapFunctor a b).map_injective
    simp [PrelaxFunctor.mapFunctor, F.map₂_left_unitor, F.mapComp_eq_eqToIso,
      F.mapId_eq_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom]
  · intro a b f
    apply Iso.ext
    apply (F.mapFunctor a b).map_injective
    simp [PrelaxFunctor.mapFunctor, F.map₂_right_unitor, F.mapComp_eq_eqToIso,
      F.mapId_eq_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom]
  · intro a b c d f g h
    apply Iso.ext
    apply (F.mapFunctor a d).map_injective
    simp [PrelaxFunctor.mapFunctor, F.map₂_associator, F.mapComp_eq_eqToIso,
      Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom]

/-- An arrow-injective, locally faithful strict 2-functor into a strict bicategory
reflects strictness, including the equality of all coherence maps with equality maps. -/
theorem strict_of_injective (F : StrictPseudofunctor B C)
    (hinj : ∀ a b, Function.Injective (F.map (X := a) (Y := b)))
    [∀ a b, (F.mapFunctor a b).Faithful] [Bicategory.Strict C] : Bicategory.Strict B := by
  have hi {a b : B} (f : a ⟶ b) : 𝟙 a ≫ f = f :=
    hinj a b (by rw [F.map_comp, F.map_id, Bicategory.Strict.id_comp])
  have hr {a b : B} (f : a ⟶ b) : f ≫ 𝟙 b = f :=
    hinj a b (by rw [F.map_comp, F.map_id, Bicategory.Strict.comp_id])
  have ha {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
      (f ≫ g) ≫ h = f ≫ g ≫ h :=
    hinj a d (by simp only [F.map_comp, Bicategory.Strict.assoc])
  exact F.strict_of_faithful hi hr ha

/-- A strict 2-functor with a strict left inverse reflects strictness of its target.
The inverse identity is an equality of functors, including their object and arrow maps;
a bicategorical equivalence alone does not reflect strictness. -/
theorem strict_of_comp_eq_id (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C B)
    (hFG : F.comp G = id B) [Bicategory.Strict C] : Bicategory.Strict B := by
  have hm {a b : B} (f : a ⟶ b) : HEq (G.map (F.map f)) f :=
    congr_arg_heq (fun K : StrictPseudofunctor B B ↦ K.map f) hFG
  have h₂ {a b : B} {f g : a ⟶ b} (α : f ⟶ g) : HEq (G.map₂ (F.map₂ α)) α :=
    congr_arg_heq (fun K : StrictPseudofunctor B B ↦ K.map₂ α) hFG
  let (a b : B) : (F.mapFunctor a b).Faithful :=
    { map_injective := fun {f g} α β h ↦ eq_of_heq
        ((h₂ α).symm.trans ((congr_arg_heq (fun σ ↦ G.map₂ σ) h).trans (h₂ β))) }
  apply F.strict_of_injective
  intro a b f g h
  exact eq_of_heq ((hm f).symm.trans ((heq_of_eq (congrArg G.map h)).trans (hm g)))

private theorem heq_whiskerLeft_of_obj_eq {D : Type u₃} [Bicategory.{w₃, v₃} D]
    {a₁ a₂ b₁ b₂ c₁ c₂ : D} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂)
    {g₁ g₁' : b₁ ⟶ c₁} {g₂ g₂' : b₂ ⟶ c₂} (hg : HEq g₁ g₂) (hg' : HEq g₁' g₂')
    {η₁ : g₁ ⟶ g₁'} {η₂ : g₂ ⟶ g₂'} (hη : HEq η₁ η₂) :
    HEq (f₁ ◁ η₁) (f₂ ◁ η₂) := by
  subst ha hb hc; cases hf; cases hg; cases hg'; cases hη; rfl

private theorem heq_whiskerRight_of_obj_eq {D : Type u₃} [Bicategory.{w₃, v₃} D]
    {a₁ a₂ b₁ b₂ c₁ c₂ : D} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {f₁ f₁' : a₁ ⟶ b₁} {f₂ f₂' : a₂ ⟶ b₂} (hf : HEq f₁ f₂) (hf' : HEq f₁' f₂')
    {η₁ : f₁ ⟶ f₁'} {η₂ : f₂ ⟶ f₂'} (hη : HEq η₁ η₂)
    {g₁ : b₁ ⟶ c₁} {g₂ : b₂ ⟶ c₂} (hg : HEq g₁ g₂) :
    HEq (η₁ ▷ g₁) (η₂ ▷ g₂) := by
  subst ha hb hc; cases hf; cases hf'; cases hη; cases hg; rfl

private theorem heq_leftUnitor_hom_of_obj_eq {D : Type u₃} [Bicategory.{w₃, v₃} D]
    {a₁ a₂ b₁ b₂ : D} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) :
    HEq (λ_ f₁).hom (λ_ f₂).hom := by
  subst ha hb; cases hf; rfl

private theorem heq_rightUnitor_hom_of_obj_eq {D : Type u₃} [Bicategory.{w₃, v₃} D]
    {a₁ a₂ b₁ b₂ : D} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) :
    HEq (ρ_ f₁).hom (ρ_ f₂).hom := by
  subst ha hb; cases hf; rfl

private theorem heq_associator_hom_of_obj_eq {D : Type u₃} [Bicategory.{w₃, v₃} D]
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : D} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂)
    {g₁ : b₁ ⟶ c₁} {g₂ : b₂ ⟶ c₂} (hg : HEq g₁ g₂)
    {h₁ : c₁ ⟶ d₁} {h₂ : c₂ ⟶ d₂} (hh : HEq h₁ h₂) :
    HEq (α_ f₁ g₁ h₁).hom (α_ f₂ g₂ h₂).hom := by
  subst ha hb hc hd; cases hf; cases hg; cases hh; rfl

private theorem map₂_whisker_left_of_comp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g)
    {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    G.map₂ (f ◁ η) =
      eqToHom (hmap_comp f g) ≫ G.map f ◁ G.map₂ η ≫ eqToHom (hmap_comp f g').symm := by
  apply (F.mapFunctor (G.obj a) (G.obj c)).map_injective
  dsimp only [PrelaxFunctor.mapFunctor]
  have hobj : ∀ x, F.obj (G.obj x) = H.obj x := fun x ↦
    congrArg (fun K : PrelaxFunctor B D ↦ K.obj x) hcomp
  have hmap : ∀ {x y : B} (k : x ⟶ y), HEq (F.map (G.map k)) (H.map k) := fun k ↦
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map k) hcomp
  have hmap₂ : ∀ {x y : B} {u v : x ⟶ y} (σ : u ⟶ v),
      HEq (F.map₂ (G.map₂ σ)) (H.map₂ σ) := fun σ ↦
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map₂ σ) hcomp
  have hl : HEq (F.map₂ (G.map₂ (f ◁ η))) (H.map f ◁ H.map₂ η) := by
    refine (hmap₂ (f ◁ η)).trans ?_
    rw [H.map₂_whisker_left, H.mapComp_eq_eqToIso, H.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  have hr : HEq (F.map₂ (eqToHom (hmap_comp f g) ≫
        G.map f ◁ G.map₂ η ≫ eqToHom (hmap_comp f g').symm)) (H.map f ◁ H.map₂ η) := by
    rw [F.map₂_comp, F.map₂_comp, PrelaxFunctor.map₂_eqToHom, PrelaxFunctor.map₂_eqToHom,
      F.map₂_whisker_left, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
    refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
      ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)))
    exact heq_whiskerLeft_of_obj_eq (hobj a) (hobj b) (hobj c)
      (hmap f) (hmap g) (hmap g') (hmap₂ η)
  exact eq_of_heq (hl.trans hr.symm)

private theorem map₂_whisker_right_of_comp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g)
    {a b c : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    G.map₂ (η ▷ g) =
      eqToHom (hmap_comp f g) ≫ G.map₂ η ▷ G.map g ≫ eqToHom (hmap_comp f' g).symm := by
  apply (F.mapFunctor (G.obj a) (G.obj c)).map_injective
  dsimp only [PrelaxFunctor.mapFunctor]
  have hobj : ∀ x, F.obj (G.obj x) = H.obj x := fun x ↦
    congrArg (fun K : PrelaxFunctor B D ↦ K.obj x) hcomp
  have hmap : ∀ {x y : B} (k : x ⟶ y), HEq (F.map (G.map k)) (H.map k) := fun k ↦
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map k) hcomp
  have hmap₂ : ∀ {x y : B} {u v : x ⟶ y} (σ : u ⟶ v),
      HEq (F.map₂ (G.map₂ σ)) (H.map₂ σ) := fun σ ↦
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map₂ σ) hcomp
  have hl : HEq (F.map₂ (G.map₂ (η ▷ g))) (H.map₂ η ▷ H.map g) := by
    refine (hmap₂ (η ▷ g)).trans ?_
    rw [H.map₂_whisker_right, H.mapComp_eq_eqToIso, H.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  have hr : HEq (F.map₂ (eqToHom (hmap_comp f g) ≫
        G.map₂ η ▷ G.map g ≫ eqToHom (hmap_comp f' g).symm)) (H.map₂ η ▷ H.map g) := by
    rw [F.map₂_comp, F.map₂_comp, PrelaxFunctor.map₂_eqToHom, PrelaxFunctor.map₂_eqToHom,
      F.map₂_whisker_right, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
    refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
      ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)))
    exact heq_whiskerRight_of_obj_eq (hobj a) (hobj b) (hobj c)
      (hmap f) (hmap f') (hmap₂ η) (hmap g)
  exact eq_of_heq (hl.trans hr.symm)

private theorem map₂_left_unitor_of_comp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_id : ∀ a : B, G.map (𝟙 a) = 𝟙 (G.obj a))
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g)
    {a b : B} (f : a ⟶ b) :
    G.map₂ (λ_ f).hom =
      eqToHom (by rw [hmap_comp (𝟙 a) f, hmap_id a]) ≫ (λ_ (G.map f)).hom := by
  apply (F.mapFunctor (G.obj a) (G.obj b)).map_injective
  dsimp only [PrelaxFunctor.mapFunctor]
  have hobj : ∀ x, F.obj (G.obj x) = H.obj x := fun x ↦
    congrArg (fun K : PrelaxFunctor B D ↦ K.obj x) hcomp
  have hmap : ∀ {x y : B} (k : x ⟶ y), HEq (F.map (G.map k)) (H.map k) := fun k ↦
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map k) hcomp
  have hmap₂ : ∀ {x y : B} {u v : x ⟶ y} (σ : u ⟶ v),
      HEq (F.map₂ (G.map₂ σ)) (H.map₂ σ) := fun σ ↦
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map₂ σ) hcomp
  have hl : HEq (F.map₂ (G.map₂ (λ_ f).hom)) (λ_ (H.map f)).hom := by
    refine (hmap₂ (λ_ f).hom).trans ?_
    rw [H.map₂_left_unitor]
    simp only [H.mapComp_eq_eqToIso, H.mapId_eq_eqToIso, eqToIso.hom, eqToHom_whiskerRight]
    exact (eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _)
  have hr : HEq (F.map₂ (eqToHom ((hmap_comp (𝟙 a) f).trans (congrArg (· ≫ G.map f) (hmap_id a))) ≫
        (λ_ (G.map f)).hom)) (λ_ (H.map f)).hom := by
    rw [F.map₂_comp, PrelaxFunctor.map₂_eqToHom, F.map₂_left_unitor]
    simp only [F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso, eqToIso.hom, eqToHom_whiskerRight,
      eqToHom_trans_assoc]
    exact (eqToHom_comp_heq _ _).trans (heq_leftUnitor_hom_of_obj_eq (hobj a) (hobj b) (hmap f))
  exact eq_of_heq (hl.trans hr.symm)

private theorem map₂_right_unitor_of_comp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_id : ∀ a : B, G.map (𝟙 a) = 𝟙 (G.obj a))
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g)
    {a b : B} (f : a ⟶ b) :
    G.map₂ (ρ_ f).hom =
      eqToHom (by rw [hmap_comp f (𝟙 b), hmap_id b]) ≫ (ρ_ (G.map f)).hom := by
  apply (F.mapFunctor (G.obj a) (G.obj b)).map_injective
  dsimp only [PrelaxFunctor.mapFunctor]
  have hobj : ∀ x, F.obj (G.obj x) = H.obj x := fun x ↦
    congrArg (fun K : PrelaxFunctor B D ↦ K.obj x) hcomp
  have hmap : ∀ {x y : B} (k : x ⟶ y), HEq (F.map (G.map k)) (H.map k) := fun k ↦
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map k) hcomp
  have hmap₂ : ∀ {x y : B} {u v : x ⟶ y} (σ : u ⟶ v),
      HEq (F.map₂ (G.map₂ σ)) (H.map₂ σ) := fun σ ↦
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map₂ σ) hcomp
  have hl : HEq (F.map₂ (G.map₂ (ρ_ f).hom)) (ρ_ (H.map f)).hom := by
    refine (hmap₂ (ρ_ f).hom).trans ?_
    rw [H.map₂_right_unitor]
    simp only [H.mapComp_eq_eqToIso, H.mapId_eq_eqToIso, eqToIso.hom, whiskerLeft_eqToHom]
    exact (eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _)
  have hr : HEq (F.map₂ (eqToHom ((hmap_comp f (𝟙 b)).trans (congrArg (G.map f ≫ ·) (hmap_id b))) ≫
        (ρ_ (G.map f)).hom)) (ρ_ (H.map f)).hom := by
    rw [F.map₂_comp, PrelaxFunctor.map₂_eqToHom, F.map₂_right_unitor]
    simp only [F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso, eqToIso.hom, whiskerLeft_eqToHom,
      eqToHom_trans_assoc]
    exact (eqToHom_comp_heq _ _).trans (heq_rightUnitor_hom_of_obj_eq (hobj a) (hobj b) (hmap f))
  exact eq_of_heq (hl.trans hr.symm)

private theorem map₂_associator_of_comp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g)
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    G.map₂ (α_ f g h).hom = eqToHom (by simp only [hmap_comp]) ≫
      (α_ (G.map f) (G.map g) (G.map h)).hom ≫ eqToHom (by simp only [hmap_comp]) := by
  apply (F.mapFunctor (G.obj a) (G.obj d)).map_injective
  dsimp only [PrelaxFunctor.mapFunctor]
  have hobj : ∀ x, F.obj (G.obj x) = H.obj x := fun x ↦
    congrArg (fun K : PrelaxFunctor B D ↦ K.obj x) hcomp
  have hmap : ∀ {x y : B} (k : x ⟶ y), HEq (F.map (G.map k)) (H.map k) := fun k ↦
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map k) hcomp
  have hmap₂ : ∀ {x y : B} {u v : x ⟶ y} (σ : u ⟶ v),
      HEq (F.map₂ (G.map₂ σ)) (H.map₂ σ) := fun σ ↦
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map₂ σ) hcomp
  have hl : HEq (F.map₂ (G.map₂ (α_ f g h).hom)) (α_ (H.map f) (H.map g) (H.map h)).hom := by
    refine (hmap₂ (α_ f g h).hom).trans ?_
    rw [H.map₂_associator]
    simp only [H.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
      whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans]
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  have hr : HEq (F.map₂ (eqToHom ((hmap_comp (f ≫ g) h).trans
          (congrArg (· ≫ G.map h) (hmap_comp f g))) ≫
        (α_ (G.map f) (G.map g) (G.map h)).hom ≫
          eqToHom ((congrArg (G.map f ≫ ·) (hmap_comp g h).symm).trans
            (hmap_comp f (g ≫ h)).symm)))
      (α_ (H.map f) (H.map g) (H.map h)).hom := by
    rw [F.map₂_comp, F.map₂_comp, PrelaxFunctor.map₂_eqToHom, PrelaxFunctor.map₂_eqToHom,
      F.map₂_associator]
    simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
      whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
    exact heq_associator_hom_of_obj_eq (hobj a) (hobj b) (hobj c) (hobj d)
      (hmap f) (hmap g) (hmap h)
  exact eq_of_heq (hl.trans hr.symm)

/-- Lift a prelax functor `G : PrelaxFunctor B C` preserving identities and composition on
1-morphisms to a strict 2-functor when its composite with a locally faithful strict 2-functor
`F : StrictPseudofunctor C D` is the underlying prelax functor of a strict 2-functor `H`. The
body is exposed because its object, arrow, and 2-cell maps appear in dependent types. -/
@[expose]
def ofComp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_id : ∀ a : B, G.map (𝟙 a) = 𝟙 (G.obj a))
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g) :
    StrictPseudofunctor B C :=
  StrictPseudofunctor.mk' {
    toPrelaxFunctor := G
    map_id := hmap_id
    map_comp := hmap_comp
    map₂_whisker_left := fun f _ _ η ↦ by exact map₂_whisker_left_of_comp G F H hcomp hmap_comp f η
    map₂_whisker_right := fun η g ↦ by exact map₂_whisker_right_of_comp G F H hcomp hmap_comp η g
    map₂_left_unitor := fun f ↦ by exact map₂_left_unitor_of_comp G F H hcomp hmap_id hmap_comp f
    map₂_right_unitor := fun f ↦ by
      exact map₂_right_unitor_of_comp G F H hcomp hmap_id hmap_comp f
    map₂_associator := fun f g h ↦ by
      exact map₂_associator_of_comp G F H hcomp hmap_comp f g h }

theorem ofComp_toPrelaxFunctor {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_id : ∀ a : B, G.map (𝟙 a) = 𝟙 (G.obj a))
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g) :
    (ofComp G F H hcomp hmap_id hmap_comp).toPrelaxFunctor = G := (rfl)

@[simp]
theorem ofComp_obj {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_id : ∀ a : B, G.map (𝟙 a) = 𝟙 (G.obj a))
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g)
    (a : B) :
    (ofComp G F H hcomp hmap_id hmap_comp).obj a = G.obj a := (rfl)

@[simp]
theorem ofComp_map {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_id : ∀ a : B, G.map (𝟙 a) = 𝟙 (G.obj a))
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g)
    {a b : B} (f : a ⟶ b) :
    (ofComp G F H hcomp hmap_id hmap_comp).map f = G.map f := (rfl)

@[simp]
theorem ofComp_map₂ {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_id : ∀ a : B, G.map (𝟙 a) = 𝟙 (G.obj a))
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g)
    {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    (ofComp G F H hcomp hmap_id hmap_comp).map₂ η = G.map₂ η := (rfl)

end CategoryTheory.StrictPseudofunctor
