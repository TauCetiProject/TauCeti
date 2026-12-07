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
to reflect those laws from a strict target bicategory as well. Likewise, `ofComp` lifts a
prelax functor whose composite with a locally faithful strict 2-functor agrees with a strict
2-functor.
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

private theorem whiskerLeft_heq {X : Type*} [Bicategory X]
    {a₁ a₂ b₁ b₂ c₁ c₂ : X} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {g₁ h₁ : b₁ ⟶ c₁} {g₂ h₂ : b₂ ⟶ c₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hh : HEq h₁ h₂)
    {α₁ : g₁ ⟶ h₁} {α₂ : g₂ ⟶ h₂} (hα : HEq α₁ α₂) :
    HEq (f₁ ◁ α₁) (f₂ ◁ α₂) := by
  subst ha hb hc
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hh
  cases eq_of_heq hα
  rfl

private theorem whiskerRight_heq {X : Type*} [Bicategory X]
    {a₁ a₂ b₁ b₂ c₁ c₂ : X} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {f₁ g₁ : a₁ ⟶ b₁} {f₂ g₂ : a₂ ⟶ b₂} {h₁ : b₁ ⟶ c₁} {h₂ : b₂ ⟶ c₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hh : HEq h₁ h₂)
    {α₁ : f₁ ⟶ g₁} {α₂ : f₂ ⟶ g₂} (hα : HEq α₁ α₂) :
    HEq (α₁ ▷ h₁) (α₂ ▷ h₂) := by
  subst ha hb hc
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hh
  cases eq_of_heq hα
  rfl

private theorem leftUnitor_hom_heq {X : Type*} [Bicategory X]
    {a₁ a₂ b₁ b₂ : X} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) :
    HEq (λ_ f₁).hom (λ_ f₂).hom := by
  subst ha hb
  cases eq_of_heq hf
  rfl

private theorem rightUnitor_hom_heq {X : Type*} [Bicategory X]
    {a₁ a₂ b₁ b₂ : X} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) :
    HEq (ρ_ f₁).hom (ρ_ f₂).hom := by
  subst ha hb
  cases eq_of_heq hf
  rfl

private theorem associator_hom_heq {X : Type*} [Bicategory X]
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : X}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {g₁ : b₁ ⟶ c₁} {g₂ : b₂ ⟶ c₂}
    {h₁ : c₁ ⟶ d₁} {h₂ : c₂ ⟶ d₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hh : HEq h₁ h₂) :
    HEq (α_ f₁ g₁ h₁).hom (α_ f₂ g₂ h₂).hom := by
  subst ha hb hc hd
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hh
  rfl

private theorem map₂_whisker_left_heq {X : Type*} [Bicategory X] {Y : Type*} [Bicategory Y]
    (K : StrictPseudofunctor X Y) {a b c : X} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    HEq (K.map₂ (f ◁ η)) (K.map f ◁ K.map₂ η) := by
  simp only [K.map₂_whisker_left, K.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

private theorem map₂_whisker_right_heq {X : Type*} [Bicategory X] {Y : Type*} [Bicategory Y]
    (K : StrictPseudofunctor X Y) {a b c : X} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    HEq (K.map₂ (η ▷ g)) (K.map₂ η ▷ K.map g) := by
  simp only [K.map₂_whisker_right, K.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

private theorem map₂_left_unitor_heq {X : Type*} [Bicategory X] {Y : Type*} [Bicategory Y]
    (K : StrictPseudofunctor X Y) {a b : X} (f : a ⟶ b) :
    HEq (K.map₂ (λ_ f).hom) (λ_ (K.map f)).hom := by
  rw [K.map₂_left_unitor, K.mapComp_eq_eqToIso, K.mapId_eq_eqToIso, eqToIso.hom, eqToIso.hom,
    eqToHom_whiskerRight]
  exact (eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _)

private theorem map₂_right_unitor_heq {X : Type*} [Bicategory X] {Y : Type*} [Bicategory Y]
    (K : StrictPseudofunctor X Y) {a b : X} (f : a ⟶ b) :
    HEq (K.map₂ (ρ_ f).hom) (ρ_ (K.map f)).hom := by
  rw [K.map₂_right_unitor, K.mapComp_eq_eqToIso, K.mapId_eq_eqToIso, eqToIso.hom, eqToIso.hom,
    whiskerLeft_eqToHom]
  exact (eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _)

private theorem map₂_associator_heq {X : Type*} [Bicategory X] {Y : Type*} [Bicategory Y]
    (K : StrictPseudofunctor X Y) {a b c d : X} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (K.map₂ (α_ f g h).hom) (α_ (K.map f) (K.map g) (K.map h)).hom := by
  simp only [K.map₂_associator, K.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eq_eq]

private theorem ofComp_whisker_left {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (P : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (G : StrictPseudofunctor B D)
    [∀ a b, (F.mapFunctor a b).Faithful]
    (map_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), P.map (f ≫ g) = P.map f ≫ P.map g)
    (hcomp : P.comp F.toPrelaxFunctor = G.toPrelaxFunctor)
    {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    P.map₂ (f ◁ η) =
      eqToHom (map_comp f g) ≫ P.map f ◁ P.map₂ η ≫ eqToHom (map_comp f g').symm := by
  apply (F.mapFunctor _ _).map_injective
  apply eq_of_heq
  have ho (x : B) := congr_fun (congrArg (fun K : PrelaxFunctor B D ↦ K.obj) hcomp) x
  have hm {x y : B} (k : x ⟶ y) := congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map k) hcomp
  have h₂ {x y : B} {u v : x ⟶ y} (α : u ⟶ v) :=
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map₂ α) hcomp
  have lhs := (h₂ (f ◁ η)).trans (map₂_whisker_left_heq G f η)
  have mF := map₂_whisker_left_heq F (P.map f) (P.map₂ η)
  have w := whiskerLeft_heq (ho a) (ho b) (ho c) (hm f) (hm g) (hm g') (h₂ η)
  simp only [PrelaxFunctor.mapFunctor, F.map₂_comp, F.map₂_eqToHom]
  exact (lhs.trans (w.symm.trans mF.symm)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

private theorem ofComp_whisker_right {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (P : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (G : StrictPseudofunctor B D)
    [∀ a b, (F.mapFunctor a b).Faithful]
    (map_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), P.map (f ≫ g) = P.map f ≫ P.map g)
    (hcomp : P.comp F.toPrelaxFunctor = G.toPrelaxFunctor)
    {a b c : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    P.map₂ (η ▷ g) =
      eqToHom (map_comp f g) ≫ P.map₂ η ▷ P.map g ≫ eqToHom (map_comp f' g).symm := by
  apply (F.mapFunctor _ _).map_injective
  apply eq_of_heq
  have ho (x : B) := congr_fun (congrArg (fun K : PrelaxFunctor B D ↦ K.obj) hcomp) x
  have hm {x y : B} (k : x ⟶ y) := congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map k) hcomp
  have h₂ {x y : B} {u v : x ⟶ y} (α : u ⟶ v) :=
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map₂ α) hcomp
  have lhs := (h₂ (η ▷ g)).trans (map₂_whisker_right_heq G η g)
  have mF := map₂_whisker_right_heq F (P.map₂ η) (P.map g)
  have w := whiskerRight_heq (ho a) (ho b) (ho c) (hm f) (hm f') (hm g) (h₂ η)
  simp only [PrelaxFunctor.mapFunctor, F.map₂_comp, F.map₂_eqToHom]
  exact (lhs.trans (w.symm.trans mF.symm)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

private theorem ofComp_left_unitor {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (P : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (G : StrictPseudofunctor B D)
    [∀ a b, (F.mapFunctor a b).Faithful]
    (map_id : ∀ a : B, P.map (𝟙 a) = 𝟙 (P.obj a))
    (map_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), P.map (f ≫ g) = P.map f ≫ P.map g)
    (hcomp : P.comp F.toPrelaxFunctor = G.toPrelaxFunctor) {a b : B} (f : a ⟶ b) :
    P.map₂ (λ_ f).hom = eqToHom (by rw [map_comp (𝟙 a) f, map_id a]) ≫ (λ_ (P.map f)).hom := by
  apply (F.mapFunctor _ _).map_injective
  apply eq_of_heq
  have ho (x : B) := congr_fun (congrArg (fun K : PrelaxFunctor B D ↦ K.obj) hcomp) x
  have hm {x y : B} (k : x ⟶ y) := congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map k) hcomp
  have h₂ {x y : B} {u v : x ⟶ y} (α : u ⟶ v) :=
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map₂ α) hcomp
  have lhs := (h₂ (λ_ f).hom).trans (map₂_left_unitor_heq G f)
  have mF := map₂_left_unitor_heq F (P.map f)
  have u := leftUnitor_hom_heq (ho a) (ho b) (hm f)
  simp only [PrelaxFunctor.mapFunctor, F.map₂_comp, F.map₂_eqToHom]
  exact (lhs.trans (u.symm.trans mF.symm)).trans (eqToHom_comp_heq _ _).symm

private theorem ofComp_right_unitor {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (P : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (G : StrictPseudofunctor B D)
    [∀ a b, (F.mapFunctor a b).Faithful]
    (map_id : ∀ a : B, P.map (𝟙 a) = 𝟙 (P.obj a))
    (map_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), P.map (f ≫ g) = P.map f ≫ P.map g)
    (hcomp : P.comp F.toPrelaxFunctor = G.toPrelaxFunctor) {a b : B} (f : a ⟶ b) :
    P.map₂ (ρ_ f).hom = eqToHom (by rw [map_comp f (𝟙 b), map_id b]) ≫ (ρ_ (P.map f)).hom := by
  apply (F.mapFunctor _ _).map_injective
  apply eq_of_heq
  have ho (x : B) := congr_fun (congrArg (fun K : PrelaxFunctor B D ↦ K.obj) hcomp) x
  have hm {x y : B} (k : x ⟶ y) := congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map k) hcomp
  have h₂ {x y : B} {u v : x ⟶ y} (α : u ⟶ v) :=
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map₂ α) hcomp
  have lhs := (h₂ (ρ_ f).hom).trans (map₂_right_unitor_heq G f)
  have mF := map₂_right_unitor_heq F (P.map f)
  have u := rightUnitor_hom_heq (ho a) (ho b) (hm f)
  simp only [PrelaxFunctor.mapFunctor, F.map₂_comp, F.map₂_eqToHom]
  exact (lhs.trans (u.symm.trans mF.symm)).trans (eqToHom_comp_heq _ _).symm

private theorem ofComp_associator {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (P : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (G : StrictPseudofunctor B D)
    [∀ a b, (F.mapFunctor a b).Faithful]
    (map_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), P.map (f ≫ g) = P.map f ≫ P.map g)
    (hcomp : P.comp F.toPrelaxFunctor = G.toPrelaxFunctor)
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    P.map₂ (α_ f g h).hom =
      eqToHom (by simp only [map_comp]) ≫ (α_ (P.map f) (P.map g) (P.map h)).hom ≫
        eqToHom (by simp only [map_comp]) := by
  apply (F.mapFunctor _ _).map_injective
  apply eq_of_heq
  have ho (x : B) := congr_fun (congrArg (fun K : PrelaxFunctor B D ↦ K.obj) hcomp) x
  have hm {x y : B} (k : x ⟶ y) := congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map k) hcomp
  have h₂ {x y : B} {u v : x ⟶ y} (α : u ⟶ v) :=
    congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map₂ α) hcomp
  have lhs := (h₂ (α_ f g h).hom).trans (map₂_associator_heq G f g h)
  have mF := map₂_associator_heq F (P.map f) (P.map g) (P.map h)
  have ass := associator_hom_heq (ho a) (ho b) (ho c) (ho d) (hm f) (hm g) (hm h)
  simp only [PrelaxFunctor.mapFunctor, F.map₂_comp, F.map₂_eqToHom]
  exact (lhs.trans (ass.symm.trans mF.symm)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

/-- Lift a prelax functor `P` to a `StrictPseudofunctor` when `P` strictly preserves
identities and composition and its composite with a locally faithful strict 2-functor `F`
equals a strict 2-functor `G`. -/
@[expose]
def ofComp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (P : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (G : StrictPseudofunctor B D)
    [∀ a b, (F.mapFunctor a b).Faithful]
    (map_id : ∀ a : B, P.map (𝟙 a) = 𝟙 (P.obj a))
    (map_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), P.map (f ≫ g) = P.map f ≫ P.map g)
    (hcomp : P.comp F.toPrelaxFunctor = G.toPrelaxFunctor) :
    StrictPseudofunctor B C :=
  StrictPseudofunctor.mk' {
    toPrelaxFunctor := P
    map_id := map_id
    map_comp := map_comp
    map₂_whisker_left := by exact ofComp_whisker_left P F G map_comp hcomp
    map₂_whisker_right := by exact ofComp_whisker_right P F G map_comp hcomp
    map₂_left_unitor := by exact ofComp_left_unitor P F G map_id map_comp hcomp
    map₂_right_unitor := by exact ofComp_right_unitor P F G map_id map_comp hcomp
    map₂_associator := by exact ofComp_associator P F G map_comp hcomp }

theorem ofComp_toPrelaxFunctor {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (P : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (G : StrictPseudofunctor B D)
    [∀ a b, (F.mapFunctor a b).Faithful]
    (map_id : ∀ a : B, P.map (𝟙 a) = 𝟙 (P.obj a))
    (map_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), P.map (f ≫ g) = P.map f ≫ P.map g)
    (hcomp : P.comp F.toPrelaxFunctor = G.toPrelaxFunctor) :
    (ofComp P F G map_id map_comp hcomp).toPrelaxFunctor = P := (rfl)

@[simp]
theorem ofComp_obj {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (P : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (G : StrictPseudofunctor B D)
    [∀ a b, (F.mapFunctor a b).Faithful]
    (map_id : ∀ a : B, P.map (𝟙 a) = 𝟙 (P.obj a))
    (map_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), P.map (f ≫ g) = P.map f ≫ P.map g)
    (hcomp : P.comp F.toPrelaxFunctor = G.toPrelaxFunctor) (a : B) :
    (ofComp P F G map_id map_comp hcomp).obj a = P.obj a := (rfl)

@[simp]
theorem ofComp_map {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (P : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (G : StrictPseudofunctor B D)
    [∀ a b, (F.mapFunctor a b).Faithful]
    (map_id : ∀ a : B, P.map (𝟙 a) = 𝟙 (P.obj a))
    (map_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), P.map (f ≫ g) = P.map f ≫ P.map g)
    (hcomp : P.comp F.toPrelaxFunctor = G.toPrelaxFunctor) {a b : B} (f : a ⟶ b) :
    (ofComp P F G map_id map_comp hcomp).map f = P.map f := (rfl)

@[simp]
theorem ofComp_map₂ {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (P : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (G : StrictPseudofunctor B D)
    [∀ a b, (F.mapFunctor a b).Faithful]
    (map_id : ∀ a : B, P.map (𝟙 a) = 𝟙 (P.obj a))
    (map_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), P.map (f ≫ g) = P.map f ≫ P.map g)
    (hcomp : P.comp F.toPrelaxFunctor = G.toPrelaxFunctor) {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    (ofComp P F G map_id map_comp hcomp).map₂ α = P.map₂ α := (rfl)

@[simp]
theorem ofComp_comp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (P : PrelaxFunctor B C) (F : StrictPseudofunctor C D) (G : StrictPseudofunctor B D)
    [∀ a b, (F.mapFunctor a b).Faithful]
    (map_id : ∀ a : B, P.map (𝟙 a) = 𝟙 (P.obj a))
    (map_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), P.map (f ≫ g) = P.map f ≫ P.map g)
    (hcomp : P.comp F.toPrelaxFunctor = G.toPrelaxFunctor) :
    (ofComp P F G map_id map_comp hcomp).comp F = G :=
  ext hcomp

end CategoryTheory.StrictPseudofunctor
