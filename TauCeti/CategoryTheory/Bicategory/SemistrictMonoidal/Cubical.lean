/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.CoordinateInterchanger
public import TauCeti.CategoryTheory.Bicategory.Functor.Product
public import TauCeti.CategoryTheory.Bicategory.Product.Associator
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Tensor

/-!
# Reconstructing the semistrict presentation from a cubical tensor

Schommer-Pries, Definition 2.26 (v2, p. 118), normalizes the identity
comparison and two placements of the compositor. The resulting separated
words give the directed tensorator of Goertz–Marino–Wedrich, Construction
4.28 and Theorem 4.29 (v1, pp. 42–45). The Mathlib compositor reverses the
direction displayed by Schommer-Pries.

Integration aided by Muse Spark, Codex, and Claude.
-/

public section

namespace CategoryTheory

open Bicategory TauCeti

namespace CubicalTensor

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Normal identity and cubical composition comparisons for a pseudofunctor.
The last two fields describe the independent placements of an identity. -/
structure Normalization (F : B × B ⥤ᵖ B) where
  /-- The identity comparison is equality transport. -/
  mapId (a : B × B) : ∃ e, F.mapId a = eqToIso e
  /-- The left entry of the first pair is an identity. -/
  mapComp_left {a c d e b : B} (g : c ⟶ d) (f' : a ⟶ b) (g' : d ⟶ e) :
    ∃ h, F.mapComp ((𝟙 a, g) : (a, c) ⟶ (a, d))
      ((f', g') : (a, d) ⟶ (b, e)) = eqToIso h
  /-- The right entry of the second pair is an identity. -/
  mapComp_right {a b d c e : B} (f : a ⟶ b) (g : c ⟶ e) (f' : b ⟶ d) :
    ∃ h, F.mapComp ((f, g) : (a, c) ⟶ (b, e))
      ((f', 𝟙 e) : (b, e) ⟶ (d, e)) = eqToIso h

/-- A cubical tensor, with associativity and unit equations
on the entire pseudofunctors, including the comparison isomorphisms. -/
structure Data (B : Type u) [Bicategory.{w, v} B] where
  /-- The underlying tensor pseudofunctor. -/
  tensor : B × B ⥤ᵖ B
  /-- The tensor unit. -/
  unit : B
  /-- The cubical comparison assumptions. -/
  normalized : Normalization tensor
  /-- Tensor associativity after native product reassociation. -/
  assoc : (tensor.prod (Pseudofunctor.id B)).comp tensor =
    (Bicategory.Prod.associator B B B).toPseudofunctor.comp
      (((Pseudofunctor.id B).prod tensor).comp tensor)
  /-- The unit on the left, including both comparisons. -/
  left_unit : (Bicategory.Prod.sectR unit B).toPseudofunctor.comp tensor = Pseudofunctor.id B
  /-- The unit on the right, including both comparisons. -/
  right_unit : (Bicategory.Prod.sectL B unit).toPseudofunctor.comp tensor = Pseudofunctor.id B

/-- Symmetry reverses an equality transport. -/
theorem symm_eqToIso {C : Type*} [Category* C] {a b : C} (h : a = b) :
    (eqToIso h).symm = eqToIso h.symm := by
  subst b
  rfl

/-- Products of equality transports are transports for the paired equality. -/
theorem prod_eqToIso {C D : Type*} [Category* C] [Category* D]
    {a b : C} {c d : D} (p : a = b) (q : c = d) :
    Iso.prod (eqToIso p) (eqToIso q) = eqToIso (Prod.ext p q) := by
  subst b d
  rfl

section Strict
variable [Strict B] {F : B × B ⥤ᵖ B}

/-- Package a pseudofunctor whose identity and composition comparisons are equality transports. -/
noncomputable abbrev strictOfComparisons (P : B ⥤ᵖ B)
    (I : ∀ a, ∃ e, P.mapId a = eqToIso e)
    (M : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), ∃ e, P.mapComp f g = eqToIso e) :
    StrictPseudofunctor B B where
  toPseudofunctor := P
  map_id a := (I a).choose
  map_comp f g := (M f g).choose
  mapId_eq_eqToIso a := (I a).choose_spec
  mapComp_eq_eqToIso f g := (M f g).choose_spec

/-- Left tensoring obtained by composing with the native fixed-first-coordinate section. -/
noncomputable abbrev left (h : Normalization F) (a : B) : StrictPseudofunctor B B := by
  apply strictOfComparisons ((Bicategory.Prod.sectR a B).toPseudofunctor.comp F)
  · intro b
    obtain ⟨e, he⟩ := h.mapId (a, b)
    refine ⟨e, ?_⟩
    change F.map₂Iso (Iso.refl (𝟙 (a, b))) ≪≫ F.mapId (a, b) = _
    rw [← eqToIso_refl, F.toPrelaxFunctor.map₂Iso_eqToIso, eqToIso_refl, Iso.refl_trans]
    · exact he
    · rfl
  · intro b c d f g
    obtain ⟨e, he⟩ := h.mapComp_left f (𝟙 a) g
    have p : ((𝟙 a, f ≫ g) : (a, b) ⟶ (a, d)) =
        (𝟙 a ≫ 𝟙 a, f ≫ g) := by
      change (𝟙 a, f ≫ g) = (𝟙 a ≫ 𝟙 a, f ≫ g)
      exact Prod.ext (Strict.comp_id (𝟙 a)).symm rfl
    refine ⟨(congrArg F.map p).trans e, ?_⟩
    change F.map₂Iso (Iso.prod (ρ_ (𝟙 a)).symm (Iso.refl (f ≫ g))) ≪≫
      F.mapComp ((𝟙 a, f) : (a, b) ⟶ (a, c)) ((𝟙 a, g) : (a, c) ⟶ (a, d)) = _
    have hp : Iso.prod (ρ_ (𝟙 a)).symm (Iso.refl (f ≫ g)) = eqToIso p := by
      rw [Strict.rightUnitor_eqToIso, symm_eqToIso, ← eqToIso_refl, prod_eqToIso]
      rfl
    rw [hp, F.toPrelaxFunctor.map₂Iso_eqToIso, he, eqToIso_trans]
    rfl

/-- Right tensoring obtained by composing with the native fixed-second-coordinate section. -/
noncomputable abbrev right (h : Normalization F) (a : B) : StrictPseudofunctor B B := by
  apply strictOfComparisons ((Bicategory.Prod.sectL B a).toPseudofunctor.comp F)
  · intro b
    obtain ⟨e, he⟩ := h.mapId (b, a)
    refine ⟨e, ?_⟩
    change F.map₂Iso (Iso.refl (𝟙 (b, a))) ≪≫ F.mapId (b, a) = _
    rw [← eqToIso_refl, F.toPrelaxFunctor.map₂Iso_eqToIso, eqToIso_refl, Iso.refl_trans]
    · exact he
    · rfl
  · intro b c d f g
    obtain ⟨e, he⟩ := h.mapComp_right f (𝟙 a) g
    have p : ((f ≫ g, 𝟙 a) : (b, a) ⟶ (d, a)) =
        (f ≫ g, 𝟙 a ≫ 𝟙 a) := by
      change (f ≫ g, 𝟙 a) = (f ≫ g, 𝟙 a ≫ 𝟙 a)
      exact Prod.ext rfl (Strict.id_comp (𝟙 a)).symm
    refine ⟨(congrArg F.map p).trans e, ?_⟩
    change F.map₂Iso (Iso.prod (Iso.refl (f ≫ g)) (λ_ (𝟙 a)).symm) ≪≫
      F.mapComp ((f, 𝟙 a) : (b, a) ⟶ (c, a)) ((g, 𝟙 a) : (c, a) ⟶ (d, a)) = _
    have hp : Iso.prod (Iso.refl (f ≫ g)) (λ_ (𝟙 a)).symm = eqToIso p := by
      rw [Strict.leftUnitor_eqToIso, symm_eqToIso, ← eqToIso_refl, prod_eqToIso]
      rfl
    rw [hp, F.toPrelaxFunctor.map₂Iso_eqToIso, he, eqToIso_trans]
    rfl

/-- The normalized decomposition of the image of a pair, with the second arrow first. -/
def split (F : B × B ⥤ᵖ B) {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) :
    F.map ((f, g) : (a, c) ⟶ (b, d)) ≅
      F.map ((𝟙 a, g) : (a, c) ⟶ (a, d)) ≫ F.map ((f, 𝟙 d) : (a, d) ⟶ (b, d)) :=
  F.mapComp' ((𝟙 a, g) : (a, c) ⟶ (a, d)) ((f, 𝟙 d) : (a, d) ⟶ (b, d)) (f, g)
    (by change (𝟙 a ≫ f, g ≫ 𝟙 d) = (f, g); exact Prod.ext (Strict.id_comp f) (Strict.comp_id g))

/-- The separation in which the first arrow acts before the second. -/
def splitReverse (F : B × B ⥤ᵖ B) {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) :
    F.map ((f, g) : (a, c) ⟶ (b, d)) ≅
      F.map ((f, 𝟙 c) : (a, c) ⟶ (b, c)) ≫ F.map ((𝟙 b, g) : (b, c) ⟶ (b, d)) :=
  F.mapComp' ((f, 𝟙 c) : (a, c) ⟶ (b, c)) ((𝟙 b, g) : (b, c) ⟶ (b, d)) (f, g)
    (by change (f ≫ 𝟙 b, 𝟙 c ≫ g) = (f, g); exact Prod.ext (Strict.comp_id f) (Strict.id_comp g))

/-- The native coordinate interchanger passes through the two strict splittings
of the image of the pair. -/
theorem coordinateInterchanger_eq_splits (F : B × B ⥤ᵖ B) {a b c d : B}
    (f : a ⟶ b) (g : c ⟶ d) :
    F.coordinateInterchanger f g = (split F f g).symm ≪≫ splitReverse F f g := by
  apply Iso.ext
  rw [Pseudofunctor.coordinateInterchanger_hom]
  unfold split splitReverse Pseudofunctor.mapComp'
  simp only [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, prod_eqToIso,
    symm_eqToIso, eqToIso_trans]
  simp only [PrelaxFunctor.map₂Iso_eqToIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc,
    F.toPrelaxFunctor.map₂_eqToHom]

/-- The inverse passes through the reverse comparison's inverse and the normalized split. -/
theorem coordinateInterchanger_inv_eq_split (F : B × B ⥤ᵖ B) {a b c d : B}
    (f : a ⟶ b) (g : c ⟶ d) :
    (F.coordinateInterchanger f g).inv = (splitReverse F f g).inv ≫ (split F f g).hom := by
  rw [coordinateInterchanger_eq_splits]
  rfl

/-- The normalized split has no 2-cell other than its boundary transport. -/
theorem split_eqToIso (h : Normalization F) {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) :
    ∃ e, split F f g = eqToIso e := by
  obtain ⟨e, he⟩ := h.mapComp_left g f (𝟙 d)
  unfold split Pseudofunctor.mapComp'
  rw [F.toPrelaxFunctor.map₂Iso_eqToIso, he, eqToIso_trans]
  exact ⟨_, rfl⟩

omit [Strict B] in
private theorem mapComp'_hom_heq {a b c : B × B}
    (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c) (e : f ≫ g = k) :
    (F.mapComp' f g k e).hom ≍ (F.mapComp f g).hom := by
  subst k
  rw [F.mapComp'_eq_mapComp]

/-- Up to the normalized boundary the crossing is the opposite-order compositor. -/
theorem crossing_hom_heq (h : Normalization F) {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) :
    (F.coordinateInterchanger f g).hom ≍
      (F.mapComp ((f, 𝟙 c) : (a, c) ⟶ (b, c)) ((𝟙 b, g) : (b, c) ⟶ (b, d))).hom := by
  obtain ⟨e, he⟩ := split_eqToIso h f g
  rw [coordinateInterchanger_eq_splits]
  change (split F f g).inv ≫ (splitReverse F f g).hom ≍ _
  rw [he, eqToIso.inv, eqToHom_comp_heq_iff]
  exact mapComp'_hom_heq _ _ _ _

/-- Both underlying tensor words coincide when the first arrow is an identity, and the
crossing is the associated transport. -/
theorem crossing_id_left (h : Normalization F) (a : B) {c d : B} (g : c ⟶ d) :
    ∃ e, F.coordinateInterchanger (𝟙 a) g = eqToIso e := by
  obtain ⟨e, he⟩ := split_eqToIso h (𝟙 a) g
  obtain ⟨p, hp⟩ := h.mapComp_left (𝟙 c) (𝟙 a) g
  rw [coordinateInterchanger_eq_splits]
  unfold splitReverse Pseudofunctor.mapComp'
  rw [he, symm_eqToIso, F.toPrelaxFunctor.map₂Iso_eqToIso, hp, eqToIso_trans, eqToIso_trans]
  exact ⟨_, rfl⟩

/-- The second independent identity placement also makes the crossing a transport. -/
theorem crossing_id_right (h : Normalization F) {a b : B} (f : a ⟶ b) (c : B) :
    ∃ e, F.coordinateInterchanger f (𝟙 c) = eqToIso e := by
  obtain ⟨e, he⟩ := split_eqToIso h f (𝟙 c)
  obtain ⟨p, hp⟩ := h.mapComp_right f (𝟙 c) (𝟙 b)
  rw [coordinateInterchanger_eq_splits]
  unfold splitReverse Pseudofunctor.mapComp'
  rw [he, symm_eqToIso, F.toPrelaxFunctor.map₂Iso_eqToIso, hp, eqToIso_trans, eqToIso_trans]
  exact ⟨_, rfl⟩

omit [Strict B] in
private theorem map_heq_of_eq {A : Type*} [Bicategory A] {P Q : A ⥤ᵖ B} (h : P = Q)
    {a b : A} (f : a ⟶ b) : P.map f ≍ Q.map f := by
  subst Q
  rfl

omit [Strict B] in
private theorem map₂_heq_of_eq {A : Type*} [Bicategory A] {P Q : A ⥤ᵖ B} (h : P = Q)
    {a b : A} {f g : a ⟶ b} (η : f ⟶ g) : P.map₂ η ≍ Q.map₂ η := by
  subst Q
  rfl

omit [Strict B] in
private theorem mapComp_hom_heq_of_eq {A : Type*} [Bicategory A] {P Q : A ⥤ᵖ B} (h : P = Q)
    {a b c : A} (f : a ⟶ b) (g : b ⟶ c) : (P.mapComp f g).hom ≍ (Q.mapComp f g).hom := by
  subst Q
  rfl

private theorem mapComp_assoc_heq {a b c d : B × B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom ≍
      (F.mapComp (f ≫ g) h).hom ≫ (F.mapComp f g).hom ▷ F.map h := by
  apply (F.toPrelaxFunctor.associator_pasting_eq_iff_heq f g h _ _).mp
  rw [Category.assoc (F.mapComp (f ≫ g) h).hom]
  exact F.toOplax.map₂_associator f g h

omit [Strict B] in
private theorem mapComp'_naturality_left {a b c : B × B} {f f' : a ⟶ b} {g : b ⟶ c}
    {p q : a ⟶ c} (e : f ≫ g = p) (e' : f' ≫ g = q)
    (η : f ⟶ f') (θ : p ⟶ q) (h : θ ≍ η ▷ g) :
    F.map₂ θ ≫ (F.mapComp' f' g q e').hom =
      (F.mapComp' f g p e).hom ≫ F.map₂ η ▷ F.map g := by
  subst p q
  rw [F.mapComp'_eq_mapComp, F.mapComp'_eq_mapComp, eq_of_heq h]
  exact F.toOplax.mapComp_naturality_left η g

omit [Strict B] in
private theorem mapComp'_naturality_right {a b c : B × B} {f : a ⟶ b} {g g' : b ⟶ c}
    {p q : a ⟶ c} (e : f ≫ g = p) (e' : f ≫ g' = q)
    (η : g ⟶ g') (θ : p ⟶ q) (h : θ ≍ f ◁ η) :
    F.map₂ θ ≫ (F.mapComp' f g' q e').hom =
      (F.mapComp' f g p e).hom ≫ F.map f ◁ F.map₂ η := by
  subst p q
  rw [F.mapComp'_eq_mapComp, F.mapComp'_eq_mapComp, eq_of_heq h]
  exact F.toOplax.mapComp_naturality_right f η

omit [Strict B] in
private theorem pair_heq {A C : Type*} {P : A → A → Type*} {Q : C → C → Type*}
    {a b a' b' : A} {c d c' d' : C} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : P a b} {p' : P a' b'} {q : Q c d} {q' : Q c' d'} (hp : p ≍ p') (hq : q ≍ q') :
    (p, q) ≍ (p', q') := by
  subst a' b' c' d'
  rw [eq_of_heq hp, eq_of_heq hq]

private theorem whiskerRight_unit_heq {a b : B} {f f' : a ⟶ b} (η : f ⟶ f') :
    η ▷ 𝟙 b ≍ η := by
  rw [whiskerRight_id]
  simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rfl

private theorem whiskerLeft_unit_heq {a b : B} {f f' : a ⟶ b} (η : f ⟶ f') :
    𝟙 a ◁ η ≍ η := by
  rw [id_whiskerLeft]
  simp only [Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rfl

private theorem split_naturality_left {a b c d : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : c ⟶ d) :
    F.map₂ ((η, 𝟙 g) : ((f, g) : (a, c) ⟶ (b, d)) ⟶ (f', g)) ≫
      (split F f' g).hom = (split F f g).hom ≫
        F.map ((𝟙 a, g) : (a, c) ⟶ (a, d)) ◁
        F.map₂ ((η, 𝟙 (𝟙 d)) : ((f, 𝟙 d) : (a, d) ⟶ (b, d)) ⟶ (f', 𝟙 d)) := by
  unfold split
  apply mapComp'_naturality_right
  change (η, 𝟙 g) ≍ (𝟙 a ◁ η, g ◁ 𝟙 (𝟙 d))
  rw [whiskerLeft_id]
  exact pair_heq (Strict.id_comp f).symm (Strict.id_comp f').symm
    (Strict.comp_id g).symm (Strict.comp_id g).symm
    (whiskerLeft_unit_heq η).symm (id₂_heq rfl rfl (heq_of_eq (Strict.comp_id g).symm))

private theorem split_naturality_right {a b c d : B} (f : a ⟶ b) {g g' : c ⟶ d} (η : g ⟶ g') :
    F.map₂ ((𝟙 f, η) : ((f, g) : (a, c) ⟶ (b, d)) ⟶ (f, g')) ≫ (split F f g').hom =
      (split F f g).hom ≫
      F.map₂ ((𝟙 (𝟙 a), η) : ((𝟙 a, g) : (a, c) ⟶ (a, d)) ⟶ (𝟙 a, g')) ▷
        F.map ((f, 𝟙 d) : (a, d) ⟶ (b, d)) := by
  unfold split
  apply mapComp'_naturality_left
  change (𝟙 f, η) ≍ (𝟙 (𝟙 a) ▷ f, η ▷ 𝟙 d)
  rw [id_whiskerRight]
  exact pair_heq (Strict.id_comp f).symm (Strict.id_comp f).symm
    (Strict.comp_id g).symm (Strict.comp_id g').symm
    (id₂_heq rfl rfl (heq_of_eq (Strict.id_comp f).symm)) (whiskerRight_unit_heq η).symm

private theorem pasteRight {a b c d : B × B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (p : F.map (g ≫ h) = F.map g ≫ F.map h) (hp : F.mapComp g h = eqToIso p)
    (q : F.map ((f ≫ g) ≫ h) = F.map (f ≫ g) ≫ F.map h)
    (hq : F.mapComp (f ≫ g) h = eqToIso q) :
    (F.mapComp f (g ≫ h)).hom ≍ (F.mapComp f g).hom ▷ F.map h := by
  have e := mapComp_assoc_heq (F := F) f g h
  rw [hp, hq, eqToIso.hom, eqToIso.hom, whiskerLeft_eqToHom,
    comp_eqToHom_heq_iff] at e
  exact e.trans (eqToHom_comp_heq _ _)

private theorem pasteLeft {a b c d : B × B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (p : F.map (f ≫ g) = F.map f ≫ F.map g) (hp : F.mapComp f g = eqToIso p)
    (q : F.map (f ≫ (g ≫ h)) = F.map f ≫ F.map (g ≫ h))
    (hq : F.mapComp f (g ≫ h) = eqToIso q) :
    (F.mapComp (f ≫ g) h).hom ≍ F.map f ◁ (F.mapComp g h).hom := by
  have e := (mapComp_assoc_heq (F := F) f g h).symm
  rw [hp, hq, eqToIso.hom, eqToIso.hom, eqToHom_whiskerRight,
    comp_eqToHom_heq_iff] at e
  exact e.trans (eqToHom_comp_heq _ _)

/-- The reconstructed tensorator satisfies the composition prism in the first variable,
with its strict boundary transports suppressed by heterogeneous equality. -/
theorem crossing_comp_left_heq (h : Normalization F) {a b e c d : B}
    (f₁ : a ⟶ b) (f₂ : b ⟶ e) (g : c ⟶ d) :
    (F.coordinateInterchanger (f₁ ≫ f₂) g).hom ≍
      (F.coordinateInterchanger f₁ g).hom ▷ (right h d).map f₂ ≫
      (α_ ((right h c).map f₁) ((left h b).map g) ((right h d).map f₂)).hom ≫
        (right h c).map f₁ ◁ (F.coordinateInterchanger f₂ g).hom := by
  let x : (a, c) ⟶ (b, c) := (f₁, 𝟙 c)
  let y : (b, c) ⟶ (e, c) := (f₂, 𝟙 c)
  let z : (e, c) ⟶ (e, d) := (𝟙 e, g)
  let t : (b, c) ⟶ (b, d) := (𝟙 b, g)
  let y' : (b, d) ⟶ (e, d) := (f₂, 𝟙 d)
  have xy : x ≫ y = ((f₁ ≫ f₂, 𝟙 c) : (a, c) ⟶ (e, c)) := by
    change (f₁ ≫ f₂, 𝟙 c ≫ 𝟙 c) = _
    rw [Strict.comp_id]
  have yz : y ≫ z = t ≫ y' := by
    change (f₂ ≫ 𝟙 e, 𝟙 c ≫ g) = (𝟙 b ≫ f₂, g ≫ 𝟙 d)
    rw [Strict.comp_id, Strict.comp_id, Strict.id_comp, Strict.id_comp]
  obtain ⟨p, hp⟩ := h.mapComp_right f₁ (𝟙 c) f₂
  obtain ⟨q, hq⟩ := h.mapComp_left g f₂ (𝟙 d)
  obtain ⟨r, hr⟩ := h.mapComp_right (f₁ ≫ 𝟙 b) (𝟙 c ≫ g) f₂
  have first := pasteRight x t y' q hq r hr
  have outer := (mapComp_assoc_heq (F := F) x y z).symm
  have hp' : (F.mapComp x y).hom = eqToHom p := congrArg Iso.hom hp
  rw [hp', eqToHom_whiskerRight, comp_eqToHom_heq_iff] at outer
  refine (crossing_hom_heq h (f₁ ≫ f₂) g).trans ?_
  rw [← xy]
  refine outer.trans ?_
  obtain ⟨i, _⟩ := split_eqToIso h f₁ g
  have fi : x ≫ t = ((f₁, g) : (a, c) ⟶ (b, d)) := by
    change (f₁ ≫ 𝟙 b, 𝟙 c ≫ g) = _
    rw [Strict.comp_id, Strict.id_comp]
  have hx : (F.mapComp x (y ≫ z)).hom ≍
      (F.coordinateInterchanger f₁ g).hom ▷ F.map y' ≫ (α_ (F.map x) (F.map t) (F.map y')).hom := by
    rw [yz, Strict.associator_eqToIso, eqToIso.hom]
    exact (first.trans (whiskerRight_heq rfl rfl rfl
      (heq_of_eq ((congrArg F.map fi).trans i)) HEq.rfl HEq.rfl
      (crossing_hom_heq h f₁ g).symm)).trans
        (comp_eqToHom_heq ((F.coordinateInterchanger f₁ g).hom ▷ F.map y') _).symm
  have k : F.map y ≫ F.map z = (right h c).map f₂ ≫ (left h e).map g := rfl
  have j : F.map (y ≫ z) = (left h b).map g ≫ (right h d).map f₂ := by
    rw [yz]
    exact q
  have u : F.map (x ≫ (y ≫ z)) =
      ((left h a).map g ≫ (right h d).map f₁) ≫ (right h d).map f₂ :=
    (congrArg F.map ((congrArg (fun k => x ≫ k) yz).trans (Strict.assoc x t y').symm)).trans
      (r.trans (congrArg (fun k => k ≫ F.map y') (congrArg F.map fi |>.trans i)))
  change _ ≍ (F.coordinateInterchanger f₁ g).hom ▷ F.map y' ≫
    (α_ (F.map x) (F.map t) (F.map y')).hom ≫ F.map x ◁ (F.coordinateInterchanger f₂ g).hom
  exact (comp₂_heq rfl rfl
    (heq_of_eq u)
    (heq_of_eq (congrArg (fun k => F.map x ≫ k) j))
    (heq_of_eq (congrArg (fun k => F.map x ≫ k) k)) hx
    (whiskerLeft_heq rfl rfl rfl HEq.rfl (heq_of_eq j) (heq_of_eq k)
      (crossing_hom_heq h f₂ g).symm)).trans (heq_of_eq (Category.assoc _ _ _))

/-- The reconstructed tensorator satisfies the composition prism in the second variable,
with its strict boundary transports suppressed by heterogeneous equality. -/
theorem crossing_comp_right_heq (h : Normalization F) {a b c d e : B}
    (f : a ⟶ b) (g₁ : c ⟶ d) (g₂ : d ⟶ e) :
    (F.coordinateInterchanger f (g₁ ≫ g₂)).hom ≍
      (left h a).map g₁ ◁ (F.coordinateInterchanger f g₂).hom ≫
      (α_ ((left h a).map g₁) ((right h d).map f) ((left h b).map g₂)).inv ≫
        (F.coordinateInterchanger f g₁).hom ▷ (left h b).map g₂ := by
  let x : (a, c) ⟶ (b, c) := (f, 𝟙 c)
  let y : (b, c) ⟶ (b, d) := (𝟙 b, g₁)
  let z : (b, d) ⟶ (b, e) := (𝟙 b, g₂)
  let y' : (a, c) ⟶ (a, d) := (𝟙 a, g₁)
  let x' : (a, d) ⟶ (b, d) := (f, 𝟙 d)
  have yz : y ≫ z = ((𝟙 b, g₁ ≫ g₂) : (b, c) ⟶ (b, e)) := by
    change (𝟙 b ≫ 𝟙 b, g₁ ≫ g₂) = _
    rw [Strict.comp_id]
  have xy : x ≫ y = y' ≫ x' := by
    change (f ≫ 𝟙 b, 𝟙 c ≫ g₁) = (𝟙 a ≫ f, g₁ ≫ 𝟙 d)
    rw [Strict.comp_id, Strict.comp_id, Strict.id_comp, Strict.id_comp]
  obtain ⟨p, hp⟩ := h.mapComp_left g₁ (𝟙 b) g₂
  obtain ⟨q, hq⟩ := h.mapComp_left g₁ f (𝟙 d)
  obtain ⟨r, hr⟩ := h.mapComp_left g₁ (f ≫ 𝟙 b) (𝟙 d ≫ g₂)
  have first := pasteLeft y' x' z q hq r hr
  have outer := mapComp_assoc_heq (F := F) x y z
  have hp' : (F.mapComp y z).hom = eqToHom p := congrArg Iso.hom hp
  rw [hp', whiskerLeft_eqToHom, comp_eqToHom_heq_iff] at outer
  refine (crossing_hom_heq h f (g₁ ≫ g₂)).trans ?_
  rw [← yz]
  refine outer.trans ?_
  have j : F.map (x ≫ y) = F.map y' ≫ F.map x' := (congrArg F.map xy).trans q
  obtain ⟨i, _⟩ := split_eqToIso h f g₂
  have fi : x' ≫ z = ((f, g₂) : (a, d) ⟶ (b, e)) := by
    change (f ≫ 𝟙 b, 𝟙 d ≫ g₂) = _
    rw [Strict.comp_id, Strict.id_comp]
  have hx : (F.mapComp (x ≫ y) z).hom ≍
      F.map y' ◁ (F.coordinateInterchanger f g₂).hom ≫ (α_ (F.map y') (F.map x') (F.map z)).inv := by
    rw [xy, Strict.associator_eqToIso, eqToIso.inv]
    exact (first.trans (whiskerLeft_heq rfl rfl rfl HEq.rfl
      (heq_of_eq ((congrArg F.map fi).trans i)) HEq.rfl
      (crossing_hom_heq h f g₂).symm)).trans
        (comp_eqToHom_heq (F.map y' ◁ (F.coordinateInterchanger f g₂).hom) _).symm
  have u : F.map ((x ≫ y) ≫ z) =
      F.map y' ≫ ((left h a).map g₂ ≫ (right h e).map f) :=
    (congrArg F.map ((congrArg (fun k => k ≫ z) xy).trans (Strict.assoc y' x' z))).trans
      (r.trans (congrArg (fun k => F.map y' ≫ k) (congrArg F.map fi |>.trans i)))
  change _ ≍ F.map y' ◁ (F.coordinateInterchanger f g₂).hom ≫
    (α_ (F.map y') (F.map x') (F.map z)).inv ≫ (F.coordinateInterchanger f g₁).hom ▷ F.map z
  exact (comp₂_heq rfl rfl
    (heq_of_eq u)
    (heq_of_eq (congrArg (fun k => k ≫ F.map z) j))
    HEq.rfl hx
    (whiskerRight_heq rfl rfl rfl (heq_of_eq j) HEq.rfl HEq.rfl
      (crossing_hom_heq h f g₁).symm)).trans (heq_of_eq (Category.assoc _ _ _))

namespace Data

variable (D : Data B)

omit [Strict B] in
private theorem pairId (a b : B) :
    D.tensor.map ((𝟙 a, 𝟙 b) : (a, b) ⟶ (a, b)) = 𝟙 (D.tensor.obj (a, b)) :=
  (D.normalized.mapId (a, b)).choose

omit [Strict B] in
private theorem map_congr_heq {A : Type*} [Bicategory A] (P : A ⥤ᵖ B)
    {a b a' b' : A} (p : a = a') (q : b = b') {f : a ⟶ b} {g : a' ⟶ b'}
    (h : f ≍ g) : P.map f ≍ P.map g := by
  subst a' b'
  obtain rfl := eq_of_heq h
  rfl

omit [Strict B] in
private theorem assocMap {a b : (B × B) × B} (f : a ⟶ b) :
    D.tensor.map ((D.tensor.map f.1, f.2) : (D.tensor.obj a.1, a.2) ⟶ (D.tensor.obj b.1, b.2)) ≍
    D.tensor.map ((f.1.1, D.tensor.map (f.1.2, f.2)) :
      (a.1.1, D.tensor.obj (a.1.2, a.2)) ⟶ (b.1.1, D.tensor.obj (b.1.2, b.2))) :=
  (map_heq_of_eq D.assoc f).trans
    (map_congr_heq (((Pseudofunctor.id B).prod D.tensor).comp D.tensor)
      (Bicategory.Prod.associator_obj B B B a) (Bicategory.Prod.associator_obj B B B b)
      (Bicategory.Prod.associator_map_heq B B B f))

omit [Strict B] in
private theorem assocMap₂ {a b : (B × B) × B} {f g : a ⟶ b} (η : f ⟶ g) :
    D.tensor.map₂ ((D.tensor.map₂ η.1, η.2) :
      ((D.tensor.map f.1, f.2) : (D.tensor.obj a.1, a.2) ⟶ (D.tensor.obj b.1, b.2)) ⟶
        (D.tensor.map g.1, g.2)) ≍
    D.tensor.map₂ ((η.1.1, D.tensor.map₂ (η.1.2, η.2)) :
      ((f.1.1, D.tensor.map (f.1.2, f.2)) :
        (a.1.1, D.tensor.obj (a.1.2, a.2)) ⟶ (b.1.1, D.tensor.obj (b.1.2, b.2))) ⟶
        (g.1.1, D.tensor.map (g.1.2, g.2))) :=
  (map₂_heq_of_eq D.assoc η).trans
    ((((Pseudofunctor.id B).prod D.tensor).comp D.tensor).toPrelaxFunctorStruct.map₂_congr_heq
      (Bicategory.Prod.associator_obj B B B a) (Bicategory.Prod.associator_obj B B B b)
      (Bicategory.Prod.associator_map_heq B B B f) (Bicategory.Prod.associator_map_heq B B B g)
      (Bicategory.Prod.associator_map₂_heq B B B η))

omit [Strict B] in
private theorem map₂_pair_id_left_heq (a b : B) {c d : B} {x y : c ⟶ d} (η : x ⟶ y) :
    D.tensor.map₂ ((D.tensor.map₂ (𝟙 (𝟙 (a, b))), η) :
      ((D.tensor.map (𝟙 (a, b)), x) : (D.tensor.obj (a, b), c) ⟶ (D.tensor.obj (a, b), d)) ⟶
      (D.tensor.map (𝟙 (a, b)), y)) ≍
    D.tensor.map₂ ((𝟙 (𝟙 (D.tensor.obj (a, b))), η) :
      ((𝟙 (D.tensor.obj (a, b)), x) : (D.tensor.obj (a, b), c) ⟶ (D.tensor.obj (a, b), d)) ⟶
      (𝟙 (D.tensor.obj (a, b)), y)) := by
  rw [D.tensor.map₂_id]
  generalize hm : D.tensor.map (𝟙 (a, b)) = m
  obtain rfl : m = 𝟙 (D.tensor.obj (a, b)) := hm.symm.trans (D.pairId a b)
  rfl

omit [Strict B] in
private theorem map₂_pair_id_right_heq (a b : B) {c d : B} {x y : c ⟶ d} (η : x ⟶ y) :
    D.tensor.map₂ ((η, D.tensor.map₂ (𝟙 (𝟙 (a, b)))) :
      ((x, D.tensor.map (𝟙 (a, b))) : (c, D.tensor.obj (a, b)) ⟶ (d, D.tensor.obj (a, b))) ⟶
      (y, D.tensor.map (𝟙 (a, b)))) ≍
    D.tensor.map₂ ((η, 𝟙 (𝟙 (D.tensor.obj (a, b)))) :
      ((x, 𝟙 (D.tensor.obj (a, b))) : (c, D.tensor.obj (a, b)) ⟶ (d, D.tensor.obj (a, b))) ⟶
      (y, 𝟙 (D.tensor.obj (a, b)))) := by
  rw [D.tensor.map₂_id]
  generalize hm : D.tensor.map (𝟙 (a, b)) = m
  obtain rfl : m = 𝟙 (D.tensor.obj (a, b)) := hm.symm.trans (D.pairId a b)
  rfl

omit [Strict B] in
private theorem mapComp_hom_congr_heq {A : Type*} [Bicategory A] (P : A ⥤ᵖ B)
    {a b c a' b' c' : A} (p : a = a') (q : b = b') (r : c = c')
    {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (hf : f ≍ f') (hg : g ≍ g') : (P.mapComp f g).hom ≍ (P.mapComp f' g').hom := by
  subst a' b' c'
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

omit [Strict B] in
private theorem whiskerReassociate {a b c : (B × B) × B} (f : a ⟶ b) (g : b ⟶ c)
    (P : B × (B × B) ⥤ᵖ B) :
    (((Bicategory.Prod.associator B B B).toPseudofunctor.comp P).mapComp f g).hom ≍
      (P.mapComp ((f.1.1, (f.1.2, f.2)) :
        (a.1.1, (a.1.2, a.2)) ⟶ (b.1.1, (b.1.2, b.2)))
        ((g.1.1, (g.1.2, g.2)) : (b.1.1, (b.1.2, b.2)) ⟶ (c.1.1, (c.1.2, c.2)))).hom := by
  let A := Bicategory.Prod.associator B B B
  change P.map₂ (A.mapComp f g).hom ≫ (P.mapComp (A.map f) (A.map g)).hom ≍ _
  rw [A.mapComp_eq_eqToIso, eqToIso.hom, P.toPrelaxFunctor.map₂_eqToHom]
  exact (eqToHom_comp_heq _ _).trans
    (mapComp_hom_congr_heq P (Bicategory.Prod.associator_obj B B B a)
      (Bicategory.Prod.associator_obj B B B b) (Bicategory.Prod.associator_obj B B B c)
      (Bicategory.Prod.associator_map_heq B B B f) (Bicategory.Prod.associator_map_heq B B B g))

omit [Strict B] in
private theorem assocComp {a b c : (B × B) × B} (f : a ⟶ b) (g : b ⟶ c) :
    (((D.tensor.prod (Pseudofunctor.id B)).comp D.tensor).mapComp f g).hom ≍
    ((((Pseudofunctor.id B).prod D.tensor).comp D.tensor).mapComp
      ((f.1.1, (f.1.2, f.2)) : (a.1.1, (a.1.2, a.2)) ⟶ (b.1.1, (b.1.2, b.2)))
      ((g.1.1, (g.1.2, g.2)) : (b.1.1, (b.1.2, b.2)) ⟶ (c.1.1, (c.1.2, c.2)))).hom :=
  (mapComp_hom_heq_of_eq D.assoc f g).trans
    (whiskerReassociate f g (((Pseudofunctor.id B).prod D.tensor).comp D.tensor))

omit [Strict B] in
private theorem compFirstNormal {a b c : (B × B) × B} (f : a ⟶ b) (g : b ⟶ c)
    (p : D.tensor.map (f.1 ≫ g.1) = D.tensor.map f.1 ≫ D.tensor.map g.1)
    (hp : D.tensor.mapComp f.1 g.1 = eqToIso p) :
    (((D.tensor.prod (Pseudofunctor.id B)).comp D.tensor).mapComp f g).hom ≍
      (D.tensor.mapComp ((D.tensor.map f.1, f.2) :
        (D.tensor.obj a.1, a.2) ⟶ (D.tensor.obj b.1, b.2))
        ((D.tensor.map g.1, g.2) : (D.tensor.obj b.1, b.2) ⟶ (D.tensor.obj c.1, c.2))).hom := by
  change D.tensor.map₂ (a := (D.tensor.obj a.1, a.2)) (b := (D.tensor.obj c.1, c.2))
    (Iso.prod (D.tensor.mapComp f.1 g.1) (Iso.refl (f.2 ≫ g.2))).hom ≫
    (D.tensor.mapComp ((D.tensor.map f.1, f.2) :
      (D.tensor.obj a.1, a.2) ⟶ (D.tensor.obj b.1, b.2))
      ((D.tensor.map g.1, g.2) : (D.tensor.obj b.1, b.2) ⟶ (D.tensor.obj c.1, c.2))).hom ≍ _
  rw [hp, ← eqToIso_refl, prod_eqToIso, eqToIso.hom, D.tensor.toPrelaxFunctor.map₂_eqToHom]
  · exact eqToHom_comp_heq _ _
  · rfl

omit [Strict B] in
private theorem compSecondNormal {a b c : B × (B × B)} (f : a ⟶ b) (g : b ⟶ c)
    (p : D.tensor.map (f.2 ≫ g.2) = D.tensor.map f.2 ≫ D.tensor.map g.2)
    (hp : D.tensor.mapComp f.2 g.2 = eqToIso p) :
    ((((Pseudofunctor.id B).prod D.tensor).comp D.tensor).mapComp f g).hom ≍
      (D.tensor.mapComp ((f.1, D.tensor.map f.2) :
        (a.1, D.tensor.obj a.2) ⟶ (b.1, D.tensor.obj b.2))
        ((g.1, D.tensor.map g.2) : (b.1, D.tensor.obj b.2) ⟶ (c.1, D.tensor.obj c.2))).hom := by
  change D.tensor.map₂ (a := (a.1, D.tensor.obj a.2)) (b := (c.1, D.tensor.obj c.2))
    (Iso.prod (Iso.refl (f.1 ≫ g.1)) (D.tensor.mapComp f.2 g.2)).hom ≫
    (D.tensor.mapComp ((f.1, D.tensor.map f.2) :
      (a.1, D.tensor.obj a.2) ⟶ (b.1, D.tensor.obj b.2))
      ((g.1, D.tensor.map g.2) : (b.1, D.tensor.obj b.2) ⟶ (c.1, D.tensor.obj c.2))).hom ≍ _
  rw [hp, ← eqToIso_refl, prod_eqToIso, eqToIso.hom, D.tensor.toPrelaxFunctor.map₂_eqToHom]
  · exact eqToHom_comp_heq _ _
  · rfl

omit [Strict B] in
private theorem mapComp_congr {a b c : B × B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (p : f = f') (q : g = g') :
    (D.tensor.mapComp f g).hom ≍ (D.tensor.mapComp f' g').hom := by
  subst f' g'
  rfl

omit [Strict B] in
private theorem map₂_pair_heq {a b c d : B} {f f' : a ⟶ b} {g g' : c ⟶ d}
    {f₁ f₁' : a ⟶ b} {g₁ g₁' : c ⟶ d} (p : f = f₁) (q : f' = f₁')
    (r : g = g₁) (s : g' = g₁') {η : f ⟶ f'} {η₁ : f₁ ⟶ f₁'}
    {θ : g ⟶ g'} {θ₁ : g₁ ⟶ g₁'} (u : η ≍ η₁) (v : θ ≍ θ₁) :
    D.tensor.map₂ ((η, θ) : ((f, g) : (a, c) ⟶ (b, d)) ⟶ (f', g')) ≍
    D.tensor.map₂ ((η₁, θ₁) : ((f₁, g₁) : (a, c) ⟶ (b, d)) ⟶ (f₁', g₁')) := by
  subst f₁ f₁' g₁ g₁'
  rw [eq_of_heq u, eq_of_heq v]

private theorem crossingWhiskerLeft (t : B) {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) :
    (D.tensor.coordinateInterchanger ((left D.normalized t).map f) g).hom ≍
      (left D.normalized t).map₂ (D.tensor.coordinateInterchanger f g).hom := by
  let x : ((t, a), c) ⟶ ((t, b), c) := ((𝟙 t, f), 𝟙 c)
  let y : ((t, b), c) ⟶ ((t, b), d) := ((𝟙 t, 𝟙 b), g)
  obtain ⟨p, hp⟩ := D.normalized.mapComp_left f (𝟙 t) (𝟙 b)
  have cid : ((D.tensor.map (𝟙 (t, b)), g) :
      (D.tensor.obj (t, b), c) ⟶ (D.tensor.obj (t, b), d)) =
      (𝟙 (D.tensor.obj (t, b)), g) := Prod.ext (D.pairId t b) rfl
  refine (crossing_hom_heq D.normalized _ g).trans
    ((D.mapComp_congr rfl cid).symm.trans ((D.compFirstNormal x y p hp).symm.trans
      ((D.assocComp x y).trans ?_)))
  let f₀ : (a, c) ⟶ (b, c) := (f, 𝟙 c)
  let g₀ : (b, c) ⟶ (b, d) := (𝟙 b, g)
  obtain ⟨q, hq⟩ := D.normalized.mapComp_left (D.tensor.map f₀) (𝟙 t) (D.tensor.map g₀)
  change D.tensor.map₂ ((𝟙 (𝟙 t ≫ 𝟙 t), (D.tensor.mapComp f₀ g₀).hom) :
    ((𝟙 t ≫ 𝟙 t, D.tensor.map (f₀ ≫ g₀)) :
      (t, D.tensor.obj (a, c)) ⟶ (t, D.tensor.obj (b, d))) ⟶
      (𝟙 t ≫ 𝟙 t, D.tensor.map f₀ ≫ D.tensor.map g₀)) ≫
    (D.tensor.mapComp ((𝟙 t, D.tensor.map f₀) :
      (t, D.tensor.obj (a, c)) ⟶ (t, D.tensor.obj (b, c)))
      ((𝟙 t, D.tensor.map g₀) : (t, D.tensor.obj (b, c)) ⟶ (t, D.tensor.obj (b, d)))).hom ≍ _
  rw [hq, eqToIso.hom]
  refine (comp_eqToHom_heq _ _).trans ?_
  obtain ⟨r, _⟩ := split_eqToIso D.normalized f g
  have fg : f₀ ≫ g₀ = ((f, g) : (a, c) ⟶ (b, d)) := by
    change (f ≫ 𝟙 b, 𝟙 c ≫ g) = _
    rw [Strict.comp_id, Strict.id_comp]
  exact D.map₂_pair_heq (Strict.comp_id (𝟙 t)) (Strict.comp_id (𝟙 t))
    ((congrArg D.tensor.map fg).trans r) rfl
    (id₂_heq rfl rfl (heq_of_eq (Strict.comp_id (𝟙 t)))) (crossing_hom_heq D.normalized f g).symm

private theorem crossingWhiskerMiddle {a b c d : B} (f : a ⟶ b) (t : B) (g : c ⟶ d) :
    (D.tensor.coordinateInterchanger ((right D.normalized t).map f) g).hom ≍
      (D.tensor.coordinateInterchanger f ((left D.normalized t).map g)).hom := by
  let x : ((a, t), c) ⟶ ((b, t), c) := ((f, 𝟙 t), 𝟙 c)
  let y : ((b, t), c) ⟶ ((b, t), d) := ((𝟙 b, 𝟙 t), g)
  obtain ⟨p, hp⟩ := D.normalized.mapComp_right f (𝟙 t) (𝟙 b)
  obtain ⟨q, hq⟩ := D.normalized.mapComp_left (𝟙 c) (𝟙 t) g
  have lid : ((D.tensor.map (𝟙 (b, t)), g) :
      (D.tensor.obj (b, t), c) ⟶ (D.tensor.obj (b, t), d)) =
      (𝟙 (D.tensor.obj (b, t)), g) := Prod.ext (D.pairId b t) rfl
  have rid : ((f, D.tensor.map (𝟙 (t, c))) :
      (a, D.tensor.obj (t, c)) ⟶ (b, D.tensor.obj (t, c))) =
      (f, 𝟙 (D.tensor.obj (t, c))) := Prod.ext rfl (D.pairId t c)
  exact (crossing_hom_heq D.normalized _ g).trans
    ((D.mapComp_congr rfl lid).symm.trans ((D.compFirstNormal x y p hp).symm.trans
      ((D.assocComp x y).trans ((D.compSecondNormal (a := (a, (t, c))) (b := (b, (t, c))) (c := (b, (t, d)))
        (x.1.1, (x.1.2, x.2)) (y.1.1, (y.1.2, y.2)) q hq).trans
        ((D.mapComp_congr rid rfl).trans (crossing_hom_heq D.normalized f _).symm)))))

private theorem crossingWhiskerRight {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) (t : B) :
    (D.tensor.coordinateInterchanger f ((right D.normalized t).map g)).hom ≍
      (right D.normalized t).map₂ (D.tensor.coordinateInterchanger f g).hom := by
  let x : ((a, c), t) ⟶ ((b, c), t) := ((f, 𝟙 c), 𝟙 t)
  let y : ((b, c), t) ⟶ ((b, d), t) := ((𝟙 b, g), 𝟙 t)
  obtain ⟨p, hp⟩ := D.normalized.mapComp_left (𝟙 t) g (𝟙 t)
  have cid : ((f, D.tensor.map (𝟙 (c, t))) :
      (a, D.tensor.obj (c, t)) ⟶ (b, D.tensor.obj (c, t))) =
      (f, 𝟙 (D.tensor.obj (c, t))) := Prod.ext rfl (D.pairId c t)
  refine (crossing_hom_heq D.normalized f _).trans
    ((D.mapComp_congr cid rfl).symm.trans
      ((D.compSecondNormal (a := (a, (c, t))) (b := (b, (c, t))) (c := (b, (d, t)))
        (x.1.1, (x.1.2, x.2)) (y.1.1, (y.1.2, y.2)) p hp).symm.trans
        ((D.assocComp x y).symm.trans ?_)))
  let f₀ : (a, c) ⟶ (b, c) := (f, 𝟙 c)
  let g₀ : (b, c) ⟶ (b, d) := (𝟙 b, g)
  obtain ⟨q, hq⟩ := D.normalized.mapComp_right (D.tensor.map f₀) (𝟙 t) (D.tensor.map g₀)
  change D.tensor.map₂ (((D.tensor.mapComp f₀ g₀).hom, 𝟙 (𝟙 t ≫ 𝟙 t)) :
    ((D.tensor.map (f₀ ≫ g₀), 𝟙 t ≫ 𝟙 t) :
      (D.tensor.obj (a, c), t) ⟶ (D.tensor.obj (b, d), t)) ⟶
      (D.tensor.map f₀ ≫ D.tensor.map g₀, 𝟙 t ≫ 𝟙 t)) ≫
    (D.tensor.mapComp ((D.tensor.map f₀, 𝟙 t) :
      (D.tensor.obj (a, c), t) ⟶ (D.tensor.obj (b, c), t))
      ((D.tensor.map g₀, 𝟙 t) : (D.tensor.obj (b, c), t) ⟶ (D.tensor.obj (b, d), t))).hom ≍ _
  rw [hq, eqToIso.hom]
  refine (comp_eqToHom_heq _ _).trans ?_
  obtain ⟨r, _⟩ := split_eqToIso D.normalized f g
  have fg : f₀ ≫ g₀ = ((f, g) : (a, c) ⟶ (b, d)) := by
    change (f ≫ 𝟙 b, 𝟙 c ≫ g) = _
    rw [Strict.comp_id, Strict.id_comp]
  exact D.map₂_pair_heq ((congrArg D.tensor.map fg).trans r) rfl
    (Strict.comp_id (𝟙 t)) (Strict.comp_id (𝟙 t))
    (crossing_hom_heq D.normalized f g).symm (id₂_heq rfl rfl (heq_of_eq (Strict.comp_id (𝟙 t))))

private theorem crossing_comp_left (h : Normalization F) {a b e c d : B}
    (f₁ : a ⟶ b) (f₂ : b ⟶ e) (g : c ⟶ d) :
    (F.coordinateInterchanger (f₁ ≫ f₂) g).hom =
      (left h a).map g ◁ eqToHom ((right h d).map_comp f₁ f₂) ≫
        (α_ _ _ _).inv ≫ (F.coordinateInterchanger f₁ g).hom ▷ (right h d).map f₂ ≫ (α_ _ _ _).hom ≫
          (right h c).map f₁ ◁ (F.coordinateInterchanger f₂ g).hom ≫ (α_ _ _ _).inv ≫
            eqToHom ((right h c).map_comp f₁ f₂).symm ▷ (left h e).map g := by
  let L (x : B) {y z : B} (k : y ⟶ z) := F.map ((𝟙 x, k) : (x, y) ⟶ (x, z))
  let R (x : B) {y z : B} (k : y ⟶ z) := F.map ((k, 𝟙 x) : (y, x) ⟶ (z, x))
  let i (x : B) : R x (f₁ ≫ f₂) = R x f₁ ≫ R x f₂ := (right h x).map_comp f₁ f₂
  let middle := (F.coordinateInterchanger f₁ g).hom ▷ R d f₂ ≫
    (α_ (R c f₁) (L b g) (R d f₂)).hom ≫ R c f₁ ◁ (F.coordinateInterchanger f₂ g).hom
  have hm : (F.coordinateInterchanger (f₁ ≫ f₂) g).hom ≍ middle := crossing_comp_left_heq h f₁ f₂ g
  change _ = L a g ◁ eqToHom (i d) ≫ (α_ (L a g) (R d f₁) (R d f₂)).inv ≫
    (F.coordinateInterchanger f₁ g).hom ▷ R d f₂ ≫ (α_ (R c f₁) (L b g) (R d f₂)).hom ≫
    R c f₁ ◁ (F.coordinateInterchanger f₂ g).hom ≫ (α_ (R c f₁) (R c f₂) (L e g)).inv ≫
      eqToHom (i c).symm ▷ L e g
  rw [Strict.associator_eqToIso (L a g) (R d f₁) (R d f₂),
    Strict.associator_eqToIso (R c f₁) (R c f₂) (L e g)]
  simp only [eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    eqToHom_trans_assoc, eqToHom_trans]
  apply eq_of_heq
  apply hm.trans
  apply HEq.symm
  simp only [← Category.assoc, comp_eqToHom_heq_iff]
  simp only [Category.assoc, eqToHom_comp_heq_iff]
  rfl

private theorem crossing_comp_right (h : Normalization F) {a b c d e : B}
    (f : a ⟶ b) (g₁ : c ⟶ d) (g₂ : d ⟶ e) :
    (F.coordinateInterchanger f (g₁ ≫ g₂)).hom =
      eqToHom ((left h a).map_comp g₁ g₂) ▷ (right h e).map f ≫
        (α_ _ _ _).hom ≫ (left h a).map g₁ ◁ (F.coordinateInterchanger f g₂).hom ≫ (α_ _ _ _).inv ≫
          (F.coordinateInterchanger f g₁).hom ▷ (left h b).map g₂ ≫ (α_ _ _ _).hom ≫
            (right h c).map f ◁ eqToHom ((left h b).map_comp g₁ g₂).symm := by
  let L (x : B) {y z : B} (k : y ⟶ z) := F.map ((𝟙 x, k) : (x, y) ⟶ (x, z))
  let R (x : B) {y z : B} (k : y ⟶ z) := F.map ((k, 𝟙 x) : (y, x) ⟶ (z, x))
  let i (x : B) : L x (g₁ ≫ g₂) = L x g₁ ≫ L x g₂ := (left h x).map_comp g₁ g₂
  let middle := L a g₁ ◁ (F.coordinateInterchanger f g₂).hom ≫
    (α_ (L a g₁) (R d f) (L b g₂)).inv ≫ (F.coordinateInterchanger f g₁).hom ▷ L b g₂
  have hm : (F.coordinateInterchanger f (g₁ ≫ g₂)).hom ≍ middle := crossing_comp_right_heq h f g₁ g₂
  change _ = eqToHom (i a) ▷ R e f ≫ (α_ (L a g₁) (L a g₂) (R e f)).hom ≫
    L a g₁ ◁ (F.coordinateInterchanger f g₂).hom ≫ (α_ (L a g₁) (R d f) (L b g₂)).inv ≫
      (F.coordinateInterchanger f g₁).hom ▷ L b g₂ ≫ (α_ (R c f) (L b g₁) (L b g₂)).hom ≫
        R c f ◁ eqToHom (i b).symm
  rw [Strict.associator_eqToIso (L a g₁) (L a g₂) (R e f),
    Strict.associator_eqToIso (R c f) (L b g₁) (L b g₂)]
  simp only [eqToIso.hom, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    eqToHom_trans_assoc, eqToHom_trans]
  apply eq_of_heq
  apply hm.trans
  apply HEq.symm
  simp only [← Category.assoc, comp_eqToHom_heq_iff]
  simp only [Category.assoc, eqToHom_comp_heq_iff]
  rfl

omit [Strict B] in
private theorem map₂_whiskerLeft_eqToHom (S : StrictPseudofunctor B B) {a b c : B}
    (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    S.map₂ (f ◁ η) = eqToHom (S.map_comp f g) ≫ S.map f ◁ S.map₂ η ≫
      eqToHom (S.map_comp f g').symm := by
  simpa only [S.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] using S.map₂_whisker_left f η

omit [Strict B] in
private theorem map₂_whiskerRight_eqToHom (S : StrictPseudofunctor B B) {a b c : B}
    {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    S.map₂ (η ▷ g) = eqToHom (S.map_comp f g) ≫ S.map₂ η ▷ S.map g ≫
      eqToHom (S.map_comp f' g).symm := by
  simpa only [S.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] using S.map₂_whisker_right η g

omit [Strict B] in
private theorem assocObj (a b c : B) :
    D.tensor.obj (D.tensor.obj (a, b), c) = D.tensor.obj (a, D.tensor.obj (b, c)) := by
  have e := congrArg (fun P => P.obj ((a, b), c)) D.assoc
  change _ = (((Pseudofunctor.id B).prod D.tensor).comp D.tensor).obj
    ((Bicategory.Prod.associator B B B).obj ((a, b), c)) at e
  rw [Bicategory.Prod.associator_obj] at e
  exact e

/-- The cubical pseudofunctor induces the landed semistrict monoidal structure. -/
@[instance_reducible] noncomputable def semistrict : SemistrictMonoidal B where
  toStrict := inferInstance
  tensorObj a b := D.tensor.obj (a, b)
  tensorUnit := D.unit
  tensorLeftMap a {_ _} g := (left D.normalized a).map g
  tensorRightMap f b := (right D.normalized b).map f
  tensorLeftMap₂ a {_ _ _ _} η := (left D.normalized a).map₂ η
  tensorRightMap₂ η b := (right D.normalized b).map₂ η
  tensorator := D.tensor.coordinateInterchanger
  tensorLeftMap₂_id a {_ _} g := (left D.normalized a).map₂_id g
  tensorLeftMap₂_comp a {_ _ _ _ _} η θ := (left D.normalized a).map₂_comp η θ
  tensorLeftMap_id a b := (left D.normalized a).map_id b
  tensorLeftMap_comp a {_ _ _} f g := (left D.normalized a).map_comp f g
  tensorLeftMap₂_whiskerLeft a {_ _ _} f {_ _} η :=
    map₂_whiskerLeft_eqToHom (left D.normalized a) f η
  tensorLeftMap₂_whiskerRight a {_ _ _ _ _} η g :=
    map₂_whiskerRight_eqToHom (left D.normalized a) η g
  tensorRightMap₂_id f b := (right D.normalized b).map₂_id f
  tensorRightMap₂_comp η θ b := (right D.normalized b).map₂_comp η θ
  tensorRightMap_id a b := (right D.normalized b).map_id a
  tensorRightMap_comp f g b := (right D.normalized b).map_comp f g
  tensorRightMap₂_whiskerLeft {_ _ _} f {_ _} η b :=
    map₂_whiskerLeft_eqToHom (right D.normalized b) f η
  tensorRightMap₂_whiskerRight η g b :=
    map₂_whiskerRight_eqToHom (right D.normalized b) η g
  tensorObj_assoc a b c :=
    D.assocObj a b c
  tensorUnit_tensorObj a := congrArg (fun P => P.obj a) D.left_unit
  tensorObj_tensorUnit a := congrArg (fun P => P.obj a) D.right_unit
  tensorLeftMap_tensorUnit g := map_heq_of_eq D.left_unit g
  tensorLeftMap₂_tensorUnit η := map₂_heq_of_eq D.left_unit η
  tensorRightMap_tensorUnit f := map_heq_of_eq D.right_unit f
  tensorRightMap₂_tensorUnit η := map₂_heq_of_eq D.right_unit η
  tensorLeftMap_tensorObj a b {_ _} g := by
    have e := D.assocMap (((𝟙 a, 𝟙 b), g) : ((a, b), _) ⟶ ((a, b), _))
    rw [D.pairId] at e
    exact e
  tensorLeftMap₂_tensorObj a b {_ _ _ _} η := by
    exact (D.map₂_pair_id_left_heq a b η).symm.trans
      (D.assocMap₂ (((𝟙 (𝟙 a), 𝟙 (𝟙 b)), η) :
        ((((𝟙 a, 𝟙 b), _)) : ((a, b), _) ⟶ ((a, b), _)) ⟶ ((𝟙 a, 𝟙 b), _)))
  tensorLeftMap_tensorRightMap a {b b'} g c := by
    have e := (D.assocMap (((𝟙 a, g), 𝟙 c) : ((a, b), c) ⟶ ((a, b'), c))).symm
    exact e
  tensorLeftMap₂_tensorRightMap₂ a {b b' g g'} η c := by
    have e := (D.assocMap₂ (((𝟙 (𝟙 a), η), 𝟙 (𝟙 c)) :
      (((𝟙 a, g), 𝟙 c) : ((a, b), c) ⟶ ((a, b'), c)) ⟶ ((𝟙 a, g'), 𝟙 c))).symm
    exact e
  tensorRightMap_tensorObj f b c := by
    have e := (D.assocMap (((f, 𝟙 b), 𝟙 c) : ((_, b), c) ⟶ ((_, b), c))).symm
    rw [D.pairId] at e
    exact e
  tensorRightMap₂_tensorObj η b c := by
    exact (D.map₂_pair_id_right_heq b c η).symm.trans
      (D.assocMap₂ (((η, 𝟙 (𝟙 b)), 𝟙 (𝟙 c)) :
        (((_, 𝟙 b), 𝟙 c) : ((_, b), c) ⟶ ((_, b), c)) ⟶ ((_, 𝟙 b), 𝟙 c))).symm
  tensorator_hom_naturality_left η g := (D.tensor.coordinateInterchanger_naturality_left η g).symm
  tensorator_hom_naturality_right {_ _ _ _} f {_ _} η := (D.tensor.coordinateInterchanger_naturality_right f η).symm
  tensorator_hom_comp_left f₁ f₂ g := crossing_comp_left D.normalized f₁ f₂ g
  tensorator_hom_comp_right f g₁ g₂ := crossing_comp_right D.normalized f g₁ g₂
  tensorator_hom_tensorLeftMap a {_ _ _ _} f g := D.crossingWhiskerLeft a f g
  tensorator_hom_tensorRightMap_left {_ _} f b {_ _} g := D.crossingWhiskerMiddle f b g
  tensorator_hom_tensorRightMap_right f g b := D.crossingWhiskerRight f g b

/-- The normalized split identifies the two-variable local action on a pair of cells
with its word of whiskered fixed-slot cells. -/
theorem map₂_heq_whiskerWord {a b c d : B} {f f' : a ⟶ b} {g g' : c ⟶ d}
    (η : f ⟶ f') (θ : g ⟶ g') :
    D.tensor.map₂ ((η, θ) : ((f, g) : (a, c) ⟶ (b, d)) ⟶ (f', g')) ≍
    (left D.normalized a).map₂ θ ▷ (right D.normalized d).map f ≫
      (left D.normalized a).map g' ◁ (right D.normalized d).map₂ η := by
  let u : ((f, g) : (a, c) ⟶ (b, d)) ⟶ (f, g') := (𝟙 f, θ)
  let v : ((f, g') : (a, c) ⟶ (b, d)) ⟶ (f', g') := (η, 𝟙 g')
  have e : u ≫ v = (η, θ) := by
    change (𝟙 f ≫ η, θ ≫ 𝟙 g') = _
    rw [Category.id_comp, Category.comp_id]
  have hl := split_naturality_left (F := D.tensor) η g'
  have hr := split_naturality_right (F := D.tensor) f θ
  have h :
      D.tensor.map₂ (u ≫ v) ≫ (split D.tensor f' g').hom =
      (split D.tensor f g).hom ≫
        (left D.normalized a).map₂ θ ▷ (right D.normalized d).map f ≫
        (left D.normalized a).map g' ◁ (right D.normalized d).map₂ η := by
    rw [D.tensor.map₂_comp, Category.assoc]
    change D.tensor.map₂ u ≫ D.tensor.map₂ v ≫ (split D.tensor f' g').hom =
      (split D.tensor f g).hom ≫ _ ≫ _
    rw [show D.tensor.map₂ v ≫ (split D.tensor f' g').hom = _ from hl]
    rw [← Category.assoc, show D.tensor.map₂ u ≫ (split D.tensor f g').hom = _ from hr,
      Category.assoc]
    rfl
  obtain ⟨p, hp⟩ := split_eqToIso D.normalized f g
  obtain ⟨q, hq⟩ := split_eqToIso D.normalized f' g'
  rw [e, hp, hq, eqToIso.hom, eqToIso.hom] at h
  exact (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq h).trans (eqToHom_comp_heq _ _))

/-- In a general compositor, the first pair's left arrow crosses the second
pair's right arrow. The first right arrow and the second left arrow whisker it. -/
theorem mapComp_hom_heq_crossing {a b c d e k : B} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g₁ : d ⟶ e) (g₂ : e ⟶ k) :
    (D.tensor.mapComp ((f₁, g₁) : (a, d) ⟶ (b, e)) ((f₂, g₂) : (b, e) ⟶ (c, k))).hom ≍
    (left D.normalized a).map g₁ ◁ ((D.tensor.coordinateInterchanger f₁ g₂).hom ▷ (right D.normalized k).map f₂) := by
  let x : (a, d) ⟶ (a, e) := (𝟙 a, g₁)
  let y : (a, e) ⟶ (b, e) := (f₁, 𝟙 e)
  let z : (b, e) ⟶ (b, k) := (𝟙 b, g₂)
  let w : (b, k) ⟶ (c, k) := (f₂, 𝟙 k)
  let v : (b, e) ⟶ (c, k) := (f₂, g₂)
  have xy : x ≫ y = ((f₁, g₁) : (a, d) ⟶ (b, e)) := by
    change (𝟙 a ≫ f₁, g₁ ≫ 𝟙 e) = _
    rw [Strict.id_comp, Strict.comp_id]
  have zw : z ≫ w = v := by
    change (𝟙 b ≫ f₂, g₂ ≫ 𝟙 k) = _
    rw [Strict.id_comp, Strict.comp_id]
  have yz : y ≫ z = ((f₁, g₂) : (a, e) ⟶ (b, k)) := by
    change (f₁ ≫ 𝟙 b, 𝟙 e ≫ g₂) = _
    rw [Strict.comp_id, Strict.id_comp]
  obtain ⟨p, hp⟩ := D.normalized.mapComp_left g₁ f₁ (𝟙 e)
  obtain ⟨q, hq⟩ := D.normalized.mapComp_left g₁ (f₁ ≫ f₂) (𝟙 e ≫ g₂)
  obtain ⟨r, hr⟩ := D.normalized.mapComp_left g₂ f₂ (𝟙 k)
  obtain ⟨s, hs⟩ := D.normalized.mapComp_right (f₁ ≫ 𝟙 b) (𝟙 e ≫ g₂) f₂
  have outer := pasteLeft x y v p hp q hq
  have inner := pasteRight y z w r hr s hs
  obtain ⟨m, _⟩ := split_eqToIso D.normalized f₁ g₂
  rw [← xy]
  apply outer.trans
  change D.tensor.map x ◁ (D.tensor.mapComp y v).hom ≍
    D.tensor.map x ◁ ((D.tensor.coordinateInterchanger f₁ g₂).hom ▷ D.tensor.map w)
  rw [← zw]
  have h₁ : (D.tensor.mapComp y z).hom ▷ D.tensor.map w ≍
      (D.tensor.coordinateInterchanger f₁ g₂).hom ▷ D.tensor.map w :=
    whiskerRight_heq rfl rfl rfl (heq_of_eq ((congrArg D.tensor.map yz).trans m))
      HEq.rfl HEq.rfl (crossing_hom_heq D.normalized f₁ g₂).symm
  apply whiskerLeft_heq rfl rfl rfl HEq.rfl _ _ (inner.trans h₁)
  · exact heq_of_eq ((congrArg D.tensor.map (Strict.assoc y z w).symm).trans
      (s.trans (congrArg (· ≫ D.tensor.map w) ((congrArg D.tensor.map yz).trans m))))
  · exact heq_of_eq ((congrArg (D.tensor.map y ≫ ·) r).trans (Strict.assoc _ _ _).symm)

/-- The landed two-variable prelax functor recovers the input on objects,
1-morphisms and 2-morphisms. The arrows and cells use the normalized split. -/
theorem recoverPrelax :
    let : SemistrictMonoidal B := D.semistrict
    SemistrictMonoidal.tensorPrelaxFunctor (B := B) = D.tensor.toPrelaxFunctor := by
  let : SemistrictMonoidal B := D.semistrict
  apply PrelaxFunctor.hext
  · intro x
    rcases x with ⟨a, b⟩
    rw [SemistrictMonoidal.tensorPrelaxFunctor_obj]
    rfl
  · rintro ⟨a, c⟩ ⟨b, d⟩ ⟨f, g⟩
    obtain ⟨e, _⟩ := split_eqToIso D.normalized f g
    exact (SemistrictMonoidal.tensorPrelaxFunctor_map (B := B)
      ((f, g) : (a, c) ⟶ (b, d))).trans (heq_of_eq e.symm)
  · rintro ⟨a, c⟩ ⟨b, d⟩ ⟨f, g⟩ ⟨f', g'⟩ ⟨η, θ⟩
    exact (SemistrictMonoidal.tensorPrelaxFunctor_map₂ (B := B) (η, θ)).trans
      (D.map₂_heq_whiskerWord η θ).symm

/-- The identity comparison of the landed presentation recovers the input. -/
theorem recoverMapId (a b : B) :
    let : SemistrictMonoidal B := D.semistrict
    SemistrictMonoidal.tensorMapId a b ≍ D.tensor.mapId (a, b) := by
  let : SemistrictMonoidal B := D.semistrict
  obtain ⟨p, hp⟩ := D.normalized.mapId (a, b)
  obtain ⟨q, _⟩ := split_eqToIso D.normalized (𝟙 a) (𝟙 b)
  apply Iso.hext _ _ q.symm rfl
  rw [SemistrictMonoidal.tensorMapId_hom, hp, eqToIso.hom]
  exact (eqToHom_heq_id_cod _ _ _).trans (eqToHom_heq_id_cod _ _ _).symm

/-- The landed composition comparison recovers both components of the input
isomorphism. Its non-transport component consists of the middle crossing. -/
theorem recoverMapComp {a b c d e k : B} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g₁ : d ⟶ e) (g₂ : e ⟶ k) :
    let : SemistrictMonoidal B := D.semistrict
    SemistrictMonoidal.tensorMapComp f₁ f₂ g₁ g₂ ≍
      D.tensor.mapComp ((f₁, g₁) : (a, d) ⟶ (b, e)) ((f₂, g₂) : (b, e) ⟶ (c, k)) := by
  let : SemistrictMonoidal B := D.semistrict
  obtain ⟨p, _⟩ := split_eqToIso D.normalized (f₁ ≫ f₂) (g₁ ≫ g₂)
  obtain ⟨q, _⟩ := split_eqToIso D.normalized f₁ g₁
  obtain ⟨r, _⟩ := split_eqToIso D.normalized f₂ g₂
  apply Iso.hext _ _ p.symm (congrArg₂ (· ≫ ·) q.symm r.symm)
  exact (SemistrictMonoidal.tensorMapComp_hom_heq f₁ f₂ g₁ g₂).trans
    (D.mapComp_hom_heq_crossing f₁ f₂ g₁ g₂).symm

end Data

end Strict

section NativeComparison

variable [SemistrictMonoidal B]

open TauCeti.SemistrictMonoidal

/-- In the native presentation the comparison for two separated pairs recovers the
original tensorator. This applies to both directions of the comparison. -/
theorem tensorMapComp_separated {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) :
    tensorMapComp f (𝟙 b) (𝟙 c) g ≍ tensorator f g := by
  apply Iso.hext
  · rw [Strict.id_comp, Strict.comp_id]
  · rw [tensorLeftMap_id, tensorRightMap_id, Strict.id_comp, Strict.comp_id]
  · refine (tensorMapComp_hom_heq f (𝟙 b) (𝟙 c) g).trans ?_
    rw [tensorLeftMap_id, tensorRightMap_id]
    exact (whiskerLeft_unit_heq _).trans (whiskerRight_unit_heq _)

end NativeComparison

end CubicalTensor

end CategoryTheory
