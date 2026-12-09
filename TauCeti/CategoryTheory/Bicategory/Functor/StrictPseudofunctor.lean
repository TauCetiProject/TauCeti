/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.Prelax

/-!
# Forgetful projections, extensionality, unitors, inverses and strictness reflection

Forgetting strictness preserves the identity and composition, including their pseudofunctor
comparison maps. These projections let proofs use the corresponding pseudofunctor API
without unfolding the strictly unitary intermediate structure.

A strict pseudofunctor is determined by its actions on objects, arrows and 2-cells:
its comparison isomorphisms are forced by strictness. This lets strict inverse laws
be proved from the underlying maps, without comparing redundant coherence data, and lets
locally fully faithful strict 2-functors with right object and 1-morphism inverses and left
1-morphism inverses be inverted to strict sections (and two-sided strict inverses when the
object inverse is two-sided) via `StrictPseudofunctor.inv`.

The forward and inverse unitors and associators are preserved up to the equality transports
supplied by strictness.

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

/-- A strict 2-functor preserves the forward left unitor up to its strictness transports. -/
theorem map₂_leftUnitor_hom (F : StrictPseudofunctor B C) {a b : B} (f : a ⟶ b) :
    F.map₂ (λ_ f).hom =
      eqToHom (by rw [F.map_comp, F.map_id] :
          F.map (𝟙 a ≫ f) = 𝟙 (F.obj a) ≫ F.map f) ≫
        (λ_ (F.map f)).hom := by
  simpa only [F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso, eqToIso.hom, eqToHom_whiskerRight,
    eqToHom_trans_assoc] using F.map₂_left_unitor f

/-- A strict 2-functor preserves the forward right unitor up to its strictness transports. -/
theorem map₂_rightUnitor_hom (F : StrictPseudofunctor B C) {a b : B} (f : a ⟶ b) :
    F.map₂ (ρ_ f).hom =
      eqToHom (by rw [F.map_comp, F.map_id] :
          F.map (f ≫ 𝟙 b) = F.map f ≫ 𝟙 (F.obj b)) ≫
        (ρ_ (F.map f)).hom := by
  simpa only [F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso, eqToIso.hom, whiskerLeft_eqToHom,
    eqToHom_trans_assoc] using F.map₂_right_unitor f

/-- A strict 2-functor preserves the forward associator up to its strictness transports. -/
theorem map₂_associator_hom (F : StrictPseudofunctor B C) {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map₂ (α_ f g h).hom =
      eqToHom (by simp only [F.map_comp]) ≫
        (α_ (F.map f) (F.map g) (F.map h)).hom ≫
          eqToHom (by simp only [F.map_comp]) := by
  simpa only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using
    F.map₂_associator f g h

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

private theorem comp_obj_eq {D : Type u₃} [Bicategory.{w₃, v₃} D]
    {G : PrelaxFunctor B C} {F : StrictPseudofunctor C D} {H : StrictPseudofunctor B D}
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor) (x : B) :
    F.obj (G.obj x) = H.obj x :=
  congrArg (fun K : PrelaxFunctor B D ↦ K.obj x) hcomp

private theorem comp_map_heq {D : Type u₃} [Bicategory.{w₃, v₃} D]
    {G : PrelaxFunctor B C} {F : StrictPseudofunctor C D} {H : StrictPseudofunctor B D}
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor) {x y : B} (k : x ⟶ y) :
    HEq (F.map (G.map k)) (H.map k) :=
  congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map k) hcomp

private theorem comp_map₂_heq {D : Type u₃} [Bicategory.{w₃, v₃} D]
    {G : PrelaxFunctor B C} {F : StrictPseudofunctor C D} {H : StrictPseudofunctor B D}
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    {x y : B} {u v : x ⟶ y} (σ : u ⟶ v) :
    HEq (F.map₂ (G.map₂ σ)) (H.map₂ σ) :=
  congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map₂ σ) hcomp

private theorem map₂_of_comp_eq {D : Type u₃} [Bicategory.{w₃, v₃} D]
    {G : PrelaxFunctor B C} {F : StrictPseudofunctor C D} {H : StrictPseudofunctor B D}
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    {a b : B} {s t : a ⟶ b} (σ : s ⟶ t) (y : G.map s ⟶ G.map t)
    {c d : D} {w₁ w₂ : c ⟶ d} (z : w₁ ⟶ w₂)
    (hH : HEq (H.map₂ σ) z) (hy : HEq (F.map₂ y) z) :
    G.map₂ σ = y :=
  (F.mapFunctor (G.obj a) (G.obj b)).map_injective
    (eq_of_heq ((comp_map₂_heq hcomp σ).trans (hH.trans hy.symm)))

private theorem map₂_whisker_left_of_comp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g)
    {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    G.map₂ (f ◁ η) =
      eqToHom (hmap_comp f g) ≫ G.map f ◁ G.map₂ η ≫ eqToHom (hmap_comp f g').symm := by
  refine map₂_of_comp_eq hcomp (f ◁ η) _ (H.map f ◁ H.map₂ η) ?_ ?_
  · rw [H.map₂_whisker_left, H.mapComp_eq_eqToIso, H.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  · rw [F.map₂_comp, F.map₂_comp, PrelaxFunctor.map₂_eqToHom, PrelaxFunctor.map₂_eqToHom,
      F.map₂_whisker_left, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
    exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
      ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
        (whiskerLeft_heq (comp_obj_eq hcomp a) (comp_obj_eq hcomp b) (comp_obj_eq hcomp c)
          (comp_map_heq hcomp f) (comp_map_heq hcomp g) (comp_map_heq hcomp g')
          (comp_map₂_heq hcomp η)))))

private theorem map₂_whisker_right_of_comp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g)
    {a b c : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    G.map₂ (η ▷ g) =
      eqToHom (hmap_comp f g) ≫ G.map₂ η ▷ G.map g ≫ eqToHom (hmap_comp f' g).symm := by
  refine map₂_of_comp_eq hcomp (η ▷ g) _ (H.map₂ η ▷ H.map g) ?_ ?_
  · rw [H.map₂_whisker_right, H.mapComp_eq_eqToIso, H.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  · rw [F.map₂_comp, F.map₂_comp, PrelaxFunctor.map₂_eqToHom, PrelaxFunctor.map₂_eqToHom,
      F.map₂_whisker_right, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
    exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
      ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
        (whiskerRight_heq (comp_obj_eq hcomp a) (comp_obj_eq hcomp b) (comp_obj_eq hcomp c)
          (comp_map_heq hcomp f) (comp_map_heq hcomp f') (comp_map₂_heq hcomp η)
          (comp_map_heq hcomp g)))))

private theorem map₂_left_unitor_of_comp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_id : ∀ a : B, G.map (𝟙 a) = 𝟙 (G.obj a))
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g)
    {a b : B} (f : a ⟶ b) :
    G.map₂ (λ_ f).hom =
      eqToHom (by rw [hmap_comp (𝟙 a) f, hmap_id a]) ≫ (λ_ (G.map f)).hom := by
  refine map₂_of_comp_eq hcomp (λ_ f).hom _ (λ_ (H.map f)).hom ?_ ?_
  · rw [H.map₂_leftUnitor_hom]
    exact eqToHom_comp_heq _ _
  · rw [F.map₂_comp, PrelaxFunctor.map₂_eqToHom, F.map₂_leftUnitor_hom]
    exact (eqToHom_comp_heq _ _).trans ((eqToHom_comp_heq _ _).trans
      (leftUnitor_hom_heq (comp_obj_eq hcomp a) (comp_obj_eq hcomp b) (comp_map_heq hcomp f)))

private theorem map₂_right_unitor_of_comp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_id : ∀ a : B, G.map (𝟙 a) = 𝟙 (G.obj a))
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g)
    {a b : B} (f : a ⟶ b) :
    G.map₂ (ρ_ f).hom =
      eqToHom (by rw [hmap_comp f (𝟙 b), hmap_id b]) ≫ (ρ_ (G.map f)).hom := by
  refine map₂_of_comp_eq hcomp (ρ_ f).hom _ (ρ_ (H.map f)).hom ?_ ?_
  · rw [H.map₂_rightUnitor_hom]
    exact eqToHom_comp_heq _ _
  · rw [F.map₂_comp, PrelaxFunctor.map₂_eqToHom, F.map₂_rightUnitor_hom]
    exact (eqToHom_comp_heq _ _).trans ((eqToHom_comp_heq _ _).trans
      (rightUnitor_hom_heq (comp_obj_eq hcomp a) (comp_obj_eq hcomp b) (comp_map_heq hcomp f)))

private theorem map₂_associator_of_comp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (G : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (H : StrictPseudofunctor B D)
    [∀ x y, (F.mapFunctor x y).Faithful]
    (hcomp : G.comp F.toPrelaxFunctor = H.toPrelaxFunctor)
    (hmap_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), G.map (f ≫ g) = G.map f ≫ G.map g)
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    G.map₂ (α_ f g h).hom = eqToHom (by simp only [hmap_comp]) ≫
      (α_ (G.map f) (G.map g) (G.map h)).hom ≫ eqToHom (by simp only [hmap_comp]) := by
  refine map₂_of_comp_eq hcomp (α_ f g h).hom _ (α_ (H.map f) (H.map g) (H.map h)).hom ?_ ?_
  · rw [H.map₂_associator_hom]
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  · rw [F.map₂_comp, F.map₂_comp, PrelaxFunctor.map₂_eqToHom, PrelaxFunctor.map₂_eqToHom,
      F.map₂_associator_hom]
    exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
      ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
        (associator_hom_heq (comp_obj_eq hcomp a) (comp_obj_eq hcomp b)
          (comp_obj_eq hcomp c) (comp_obj_eq hcomp d)
          (comp_map_heq hcomp f) (comp_map_heq hcomp g) (comp_map_heq hcomp h)))))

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

private theorem hom_eq_of_heq {D : Type*} [Bicategory D] {a₁ a₂ b₁ b₂ : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂)
    {g₁ : a₁ ⟶ b₁} {g₂ : a₂ ⟶ b₂} (hg : HEq g₁ g₂) :
    (f₁ ⟶ g₁) = (f₂ ⟶ g₂) := by
  subst ha hb; cases hf; cases hg; rfl

private theorem cast_id_of_heq {D : Type*} [Bicategory D] {a₁ a₂ b₁ b₂ : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂)
    (hh : (f₁ ⟶ f₁) = (f₂ ⟶ f₂)) :
    cast hh (𝟙 f₁) = 𝟙 f₂ := by
  subst ha hb; cases hf; rfl

private theorem cast_comp_of_heq {D : Type*} [Bicategory D] {a₁ a₂ b₁ b₂ : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {f₁ g₁ k₁ : a₁ ⟶ b₁} {f₂ g₂ k₂ : a₂ ⟶ b₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hk : HEq k₁ k₂)
    (h₁ : (f₁ ⟶ g₁) = (f₂ ⟶ g₂)) (h₂ : (g₁ ⟶ k₁) = (g₂ ⟶ k₂))
    (h₃ : (f₁ ⟶ k₁) = (f₂ ⟶ k₂)) (α' : f₁ ⟶ g₁) (β' : g₁ ⟶ k₁) :
    cast h₃ (α' ≫ β') = cast h₁ α' ≫ cast h₂ β' := by
  subst ha hb; cases hf; cases hg; cases hk; rfl

private theorem invMap_heq {invObj : C → B}
    (invMap : ∀ {a b : C}, (a ⟶ b) → (invObj a ⟶ invObj b))
    {x₁ x₂ y₁ y₂ : C} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {u₁ : x₁ ⟶ y₁} {u₂ : x₂ ⟶ y₂} (hu : HEq u₁ u₂) :
    HEq (invMap u₁) (invMap u₂) := by
  subst hx hy; cases hu; rfl

private theorem comp_heq_of_obj_eq {D : Type*} [Bicategory D] {x₁ x₂ y₁ y₂ z₁ z₂ : D}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    {u₁ : x₁ ⟶ y₁} {u₂ : x₂ ⟶ y₂} (hu : HEq u₁ u₂)
    {v₁ : y₁ ⟶ z₁} {v₂ : y₂ ⟶ z₂} (hv : HEq v₁ v₂) :
    HEq (u₁ ≫ v₁) (u₂ ≫ v₂) := by
  subst hx hy hz; cases hu; cases hv; rfl

private theorem inv_map₂_id (F : StrictPseudofunctor B C)
    (ff : ∀ a b, (F.mapFunctor a b).FullyFaithful)
    (invObj : C → B) (invMap : ∀ {a b : C}, (a ⟶ b) → (invObj a ⟶ invObj b))
    (hobj_right : ∀ a : C, F.obj (invObj a) = a)
    (hmap_right : ∀ {a b : C} (f : a ⟶ b), HEq (F.map (invMap f)) f)
    {a b : C} (f : a ⟶ b)
    (hhom : (f ⟶ f) = (F.map (invMap f) ⟶ F.map (invMap f))) :
    (ff (invObj a) (invObj b)).preimage (X := invMap f) (Y := invMap f) (cast hhom (𝟙 f)) =
      𝟙 (invMap f) := by
  have hid := cast_id_of_heq (hobj_right a).symm (hobj_right b).symm (hmap_right f).symm hhom
  exact (congrArg ((ff (invObj a) (invObj b)).preimage (X := invMap f) (Y := invMap f))
    hid).trans ((ff (invObj a) (invObj b)).preimage_id (X := invMap f))

private theorem inv_map₂_comp (F : StrictPseudofunctor B C)
    (ff : ∀ a b, (F.mapFunctor a b).FullyFaithful)
    (invObj : C → B) (invMap : ∀ {a b : C}, (a ⟶ b) → (invObj a ⟶ invObj b))
    (hobj_right : ∀ a : C, F.obj (invObj a) = a)
    (hmap_right : ∀ {a b : C} (f : a ⟶ b), HEq (F.map (invMap f)) f)
    {a b : C} {f g h : a ⟶ b} (α : f ⟶ g) (β : g ⟶ h)
    (hfg : (f ⟶ g) = (F.map (invMap f) ⟶ F.map (invMap g)))
    (hgh : (g ⟶ h) = (F.map (invMap g) ⟶ F.map (invMap h)))
    (hfh : (f ⟶ h) = (F.map (invMap f) ⟶ F.map (invMap h))) :
    (ff (invObj a) (invObj b)).preimage (X := invMap f) (Y := invMap h) (cast hfh (α ≫ β)) =
      (ff (invObj a) (invObj b)).preimage (X := invMap f) (Y := invMap g) (cast hfg α) ≫
        (ff (invObj a) (invObj b)).preimage (X := invMap g) (Y := invMap h) (cast hgh β) := by
  have hcomp := cast_comp_of_heq (hobj_right a).symm (hobj_right b).symm
    (hmap_right f).symm (hmap_right g).symm (hmap_right h).symm hfg hgh hfh α β
  exact (congrArg ((ff (invObj a) (invObj b)).preimage (X := invMap f) (Y := invMap h))
    hcomp).trans ((ff (invObj a) (invObj b)).preimage_comp (X := invMap f)
      (Y := invMap g) (Z := invMap h) _ _)

private theorem inv_map_id (F : StrictPseudofunctor B C)
    (invObj : C → B) (invMap : ∀ {a b : C}, (a ⟶ b) → (invObj a ⟶ invObj b))
    (hobj_right : ∀ a : C, F.obj (invObj a) = a)
    (hmap_left : ∀ {a b : B} (f : a ⟶ b), HEq (invMap (F.map f)) f) (c : C) :
    invMap (𝟙 c) = 𝟙 (invObj c) := by
  have h1 : HEq (𝟙 c) (F.map (𝟙 (invObj c))) :=
    (congr_arg_heq (fun x ↦ 𝟙 x) (hobj_right c).symm).trans
      (heq_of_eq (F.map_id (invObj c)).symm)
  exact eq_of_heq ((invMap_heq invMap (hobj_right c).symm (hobj_right c).symm h1).trans
    (hmap_left (𝟙 (invObj c))))

private theorem inv_map_comp (F : StrictPseudofunctor B C)
    (invObj : C → B) (invMap : ∀ {a b : C}, (a ⟶ b) → (invObj a ⟶ invObj b))
    (hobj_right : ∀ a : C, F.obj (invObj a) = a)
    (hmap_left : ∀ {a b : B} (f : a ⟶ b), HEq (invMap (F.map f)) f)
    (hmap_right : ∀ {a b : C} (f : a ⟶ b), HEq (F.map (invMap f)) f)
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    invMap (f ≫ g) = invMap f ≫ invMap g := by
  have h1 : HEq (f ≫ g) (F.map (invMap f ≫ invMap g)) :=
    (comp_heq_of_obj_eq (hobj_right a).symm (hobj_right b).symm (hobj_right c).symm
      (hmap_right f).symm (hmap_right g).symm).trans
      (heq_of_eq (F.map_comp (invMap f) (invMap g)).symm)
  exact eq_of_heq ((invMap_heq invMap (hobj_right a).symm (hobj_right c).symm h1).trans
    (hmap_left (invMap f ≫ invMap g)))

/-- Construct a strict section of a locally fully faithful strict `2`-functor `F` whose object
and `1`-morphism maps admit right inverses `invObj` and `invMap` satisfying the left
`1`-morphism inverse law `invMap (F.map f) ≍ f`. When `invObj` is also a left inverse to
`F.obj`, `F.inv` is a two-sided strict inverse (see `comp_inv`).
The body is exposed because its object, arrow, and `2`-cell maps appear in dependent types. -/
@[expose]
def inv (F : StrictPseudofunctor B C) (ff : ∀ a b, (F.mapFunctor a b).FullyFaithful)
    (invObj : C → B) (invMap : ∀ {a b : C}, (a ⟶ b) → (invObj a ⟶ invObj b))
    (hobj_right : ∀ a : C, F.obj (invObj a) = a)
    (hmap_left : ∀ {a b : B} (f : a ⟶ b), HEq (invMap (F.map f)) f)
    (hmap_right : ∀ {a b : C} (f : a ⟶ b), HEq (F.map (invMap f)) f) :
    StrictPseudofunctor C B :=
  haveI : ∀ x y, (F.mapFunctor x y).Faithful := fun x y ↦ (ff x y).faithful
  have hhom {a b : C} {f g : a ⟶ b} :
      (f ⟶ g) = (F.map (invMap f) ⟶ F.map (invMap g)) := by
    exact hom_eq_of_heq (hobj_right a).symm (hobj_right b).symm
      (hmap_right f).symm (hmap_right g).symm
  ofComp
    ({ obj := invObj
       map := invMap
       map₂ := fun {a b} {f g} α ↦
         (ff (invObj a) (invObj b)).preimage (X := invMap f) (Y := invMap g) (cast hhom α)
       map₂_id := fun f ↦ by
         exact inv_map₂_id F ff invObj invMap hobj_right hmap_right f hhom
       map₂_comp := fun α β ↦ by
         exact inv_map₂_comp F ff invObj invMap hobj_right hmap_right α β hhom hhom hhom } :
      PrelaxFunctor C B)
    F (id C)
    (by
      exact PrelaxFunctor.hext hobj_right hmap_right fun {a b} {f g} α ↦
        (heq_of_eq ((ff (invObj a) (invObj b)).map_preimage
          (X := invMap f) (Y := invMap g) _)).trans (cast_heq _ α))
    (fun c ↦ by exact inv_map_id F invObj invMap hobj_right hmap_left c)
    (fun f g ↦ by exact inv_map_comp F invObj invMap hobj_right hmap_left hmap_right f g)

@[simp]
theorem inv_obj (F : StrictPseudofunctor B C) (ff : ∀ a b, (F.mapFunctor a b).FullyFaithful)
    (invObj : C → B) (invMap : ∀ {a b : C}, (a ⟶ b) → (invObj a ⟶ invObj b))
    (hobj_right : ∀ a : C, F.obj (invObj a) = a)
    (hmap_left : ∀ {a b : B} (f : a ⟶ b), HEq (invMap (F.map f)) f)
    (hmap_right : ∀ {a b : C} (f : a ⟶ b), HEq (F.map (invMap f)) f) (c : C) :
    (F.inv ff invObj invMap hobj_right hmap_left hmap_right).obj c = invObj c := (rfl)

@[simp]
theorem inv_map (F : StrictPseudofunctor B C) (ff : ∀ a b, (F.mapFunctor a b).FullyFaithful)
    (invObj : C → B) (invMap : ∀ {a b : C}, (a ⟶ b) → (invObj a ⟶ invObj b))
    (hobj_right : ∀ a : C, F.obj (invObj a) = a)
    (hmap_left : ∀ {a b : B} (f : a ⟶ b), HEq (invMap (F.map f)) f)
    (hmap_right : ∀ {a b : C} (f : a ⟶ b), HEq (F.map (invMap f)) f)
    {a b : C} (f : a ⟶ b) :
    (F.inv ff invObj invMap hobj_right hmap_left hmap_right).map f = invMap f := (rfl)

/-- Applying `F` after `F.inv` recovers any `2`-cell up to heterogeneous equality. -/
theorem map₂_inv_map₂_heq (F : StrictPseudofunctor B C)
    (ff : ∀ a b, (F.mapFunctor a b).FullyFaithful)
    (invObj : C → B) (invMap : ∀ {a b : C}, (a ⟶ b) → (invObj a ⟶ invObj b))
    (hobj_right : ∀ a : C, F.obj (invObj a) = a)
    (hmap_left : ∀ {a b : B} (f : a ⟶ b), HEq (invMap (F.map f)) f)
    (hmap_right : ∀ {a b : C} (f : a ⟶ b), HEq (F.map (invMap f)) f)
    {a b : C} {f g : a ⟶ b} (α : f ⟶ g) :
    HEq (F.map₂ ((F.inv ff invObj invMap hobj_right hmap_left hmap_right).map₂ α)) α :=
  (heq_of_eq ((ff (invObj a) (invObj b)).map_preimage (X := invMap f) (Y := invMap g) _)).trans
    (cast_heq _ α)

/-- Applying `F.inv` after `F` recovers any `2`-cell up to heterogeneous equality. -/
theorem inv_map₂_map₂_heq (F : StrictPseudofunctor B C)
    (ff : ∀ a b, (F.mapFunctor a b).FullyFaithful)
    (invObj : C → B) (invMap : ∀ {a b : C}, (a ⟶ b) → (invObj a ⟶ invObj b))
    (hobj_left : ∀ a : B, invObj (F.obj a) = a)
    (hobj_right : ∀ a : C, F.obj (invObj a) = a)
    (hmap_left : ∀ {a b : B} (f : a ⟶ b), HEq (invMap (F.map f)) f)
    (hmap_right : ∀ {a b : C} (f : a ⟶ b), HEq (F.map (invMap f)) f)
    {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    HEq ((F.inv ff invObj invMap hobj_right hmap_left hmap_right).map₂ (F.map₂ α)) α := by
  let G := F.inv ff invObj invMap hobj_right hmap_left hmap_right
  have hhom : (G.map (F.map f) ⟶ G.map (F.map g)) = (f ⟶ g) :=
    hom_eq_of_heq (hobj_left a) (hobj_left b) (hmap_left f) (hmap_left g)
  let α' : f ⟶ g := cast hhom (G.map₂ (F.map₂ α))
  have hcast : HEq (G.map₂ (F.map₂ α)) α' := (cast_heq _ (G.map₂ (F.map₂ α))).symm
  have hF : HEq (F.map₂ (G.map₂ (F.map₂ α))) (F.map₂ α') :=
    F.toPrelaxFunctorStruct.map₂_congr_heq (hobj_left a) (hobj_left b)
      (hmap_left f) (hmap_left g) hcast
  have hG := map₂_inv_map₂_heq F ff invObj invMap hobj_right hmap_left hmap_right
    (F.map₂ α)
  have heq : α' = α := (ff a b).map_injective (eq_of_heq (hF.symm.trans hG))
  exact hcast.trans (heq_of_eq heq)

/-- `F.inv` is a strict right inverse to `F`: applying `F` after `F.inv` is the identity. -/
theorem inv_comp (F : StrictPseudofunctor B C) (ff : ∀ a b, (F.mapFunctor a b).FullyFaithful)
    (invObj : C → B) (invMap : ∀ {a b : C}, (a ⟶ b) → (invObj a ⟶ invObj b))
    (hobj_right : ∀ a : C, F.obj (invObj a) = a)
    (hmap_left : ∀ {a b : B} (f : a ⟶ b), HEq (invMap (F.map f)) f)
    (hmap_right : ∀ {a b : C} (f : a ⟶ b), HEq (F.map (invMap f)) f) :
    (F.inv ff invObj invMap hobj_right hmap_left hmap_right).comp F = id C := by
  apply hext hobj_right hmap_right
  intro a b f g α
  exact map₂_inv_map₂_heq F ff invObj invMap hobj_right hmap_left hmap_right α

/-- `F.inv` is a strict left inverse to `F`: applying `F.inv` after `F` is the identity. -/
theorem comp_inv (F : StrictPseudofunctor B C) (ff : ∀ a b, (F.mapFunctor a b).FullyFaithful)
    (invObj : C → B) (invMap : ∀ {a b : C}, (a ⟶ b) → (invObj a ⟶ invObj b))
    (hobj_left : ∀ a : B, invObj (F.obj a) = a)
    (hobj_right : ∀ a : C, F.obj (invObj a) = a)
    (hmap_left : ∀ {a b : B} (f : a ⟶ b), HEq (invMap (F.map f)) f)
    (hmap_right : ∀ {a b : C} (f : a ⟶ b), HEq (F.map (invMap f)) f) :
    F.comp (F.inv ff invObj invMap hobj_right hmap_left hmap_right) = id B := by
  apply hext hobj_left hmap_left
  intro a b f g α
  exact inv_map₂_map₂_heq F ff invObj invMap hobj_left hobj_right hmap_left hmap_right α

end CategoryTheory.StrictPseudofunctor
