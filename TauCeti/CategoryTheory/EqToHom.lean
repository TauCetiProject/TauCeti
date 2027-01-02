/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# Transporting categorical morphisms along object equalities

This file provides general lemmas for removing and rearranging the conjugations by `eqToHom` that
arise when categorical objects are identified propositionally. They apply in an arbitrary category
and avoid exposing the definitional equality of the objects being transported.

## Main results

* `TauCeti.eqToHom_self_comp`: transporting along an equality of an object with itself, which may
  only be definitional, leaves a composite unchanged.
* `TauCeti.eqToHom_conjugate_cancel`: transporting a morphism and then transporting it back leaves
  it unchanged.
* `TauCeti.eqToHom_conjugate_eq_id_iff`, `TauCeti.eqToHom_conjugate_eq_comp_iff` and
  `TauCeti.eqToHom_conjugate_add_iff`: the transport of a morphism is the identity, the composite
  of the transports of two morphisms or the sum of their transports if and only if the morphism
  itself is the identity, their composite or their sum.
* `TauCeti.eqToHom_conjugate_comp_eqToHom_comp`: the transport of a morphism composed with a
  morphism transported along its source only.
* `TauCeti.eqToHom_conjugate_comp_eq_zero`: transports of two morphisms with composite zero have
  composite zero.
* `TauCeti.eqToHom_conjugate_square`: conjugating every edge preserves and reflects commutativity of
  a square.
* `TauCeti.eqToHom_conjugate_inj`: two morphisms have equal conjugates if and only if they are
  equal.
* `TauCeti.eqToHom_conjugate_vertical_square_iff_horizontal_square`: a square with conjugated
  vertical edges commutes if and only if the square obtained by moving the conjugations to the
  horizontal edges does.
* `TauCeti.eqToHom_eq_iso_hom_map_eqToHom`: transport along an index equality is conjugate, through
  identifications `Y i ≅ F.obj (X i)`, to the image under a functor `F` of the transport.
* `TauCeti.eqToIso_conjugate_trans`: conjugating an isomorphism in two stages by `eqToIso` agrees
  with conjugating along the composite object equalities.
* `CategoryTheory.Functor.map_heq`: a functor sends morphisms which agree up to equalities of their
  endpoints to morphisms which agree in the same way.
* `CategoryTheory.Functor.mono_of_map_heq` and `CategoryTheory.Functor.epi_of_map_heq`: a faithful
  functor reflects monomorphisms and epimorphisms up to heterogeneous equality of morphisms.
* `CategoryTheory.MorphismProperty.map_of_heq_of_comp_eq_id`: transport morphism properties along
  heterogeneous equalities and strict functor retractions.
* `CategoryTheory.Functor.eqToHom_conjugate_map_conjugate`: transporting a morphism along object
  equalities, applying a functor, and transporting along equalities of the images agrees with
  applying the functor and transporting directly along the composed equalities.
* `CategoryTheory.Functor.map_comp_eqToHom_of_isThin`: on a thin category, the images under a
  functor of two morphisms between equal endpoints agree up to the transports along those
  equalities.
* `CategoryTheory.Functor.map_homOfLE_eq` and `CategoryTheory.Functor.unop_map_homOfLE_eq`: a
  functor out of a preorder sends inequalities with equal endpoints to the same morphism, up to the
  identifications of the endpoints.
* `CategoryTheory.Functor.eqToHom_conjugate_map_eqToHom_conjugate`: transporting `F.map` of a
  conjugated morphism back along the induced object equalities recovers the conjugate of `F.map`.
* `CategoryTheory.Functor.map_comp_eq_iff_of_eqToHom_conjugate`: after an epimorphism, a
  triangle of conjugated images under a functor `F` commutes if and only if the corresponding
  triangle of images under `F` does.
* `CategoryTheory.Functor.whiskeringLeft_eqToIso_hom_app_app`,
  `CategoryTheory.Functor.map_comp_whiskeringLeft_eqToIso_op_id_app` and
  `CategoryTheory.Functor.whiskeringLeft_transport_comp_hom_app`: components of precomposition
  comparisons that transport along an equality of functors.
* `TauCeti.unop_heq`: `Quiver.Hom.unop` preserves heterogeneous equality of morphisms between
  equal endpoints.
* `TauCeti.comp_eqToHom_eq_eqToHom_comp_iff`: equality of morphisms up to endpoint transports is
  equivalent to the corresponding equation factored through intermediate equal objects.
* `TauCeti.natTrans_eq_of_app_eqToHom`, `TauCeti.eqToIso_hom_app_eqToHom`,
  `TauCeti.natTrans_comp_app_eqToHom`, `TauCeti.whiskerRight_app_eqToHom` and
  `TauCeti.whiskerLeft_app_eqToHom`: uniqueness of natural transformations whose components are
  `eqToHom`, together with closure under `eqToIso`, vertical composition and left/right
  whiskering.
* `CategoryTheory.WideSubcategory.eqToHom_hom`: the underlying morphism of an `eqToHom` in a
  wide subcategory is `eqToHom` on the underlying objects.
-/

public section

namespace TauCeti

open CategoryTheory

/-- Composing with `eqToHom h` for `h : Y = Y` does nothing. This is useful when `h` is a proof
between objects that are definitionally equal but not syntactically equal, so that `simp` with
`eqToHom_refl` does not apply. -/
theorem eqToHom_self_comp {C : Type*} [Category* C] {Y Z : C} (h : Y = Y) (f : Y ⟶ Z) :
    eqToHom h ≫ f = f := by simp

/-- Transporting a morphism along object equalities and then back leaves it unchanged. -/
theorem eqToHom_conjugate_cancel {C : Type*} [Category* C] {X X' Y Y' : C}
    (hX : X = X') (hY : Y = Y') (f : X' ⟶ Y') :
    eqToHom hX.symm ≫ (eqToHom hX ≫ f ≫ eqToHom hY.symm) ≫ eqToHom hY = f := by
  subst X'
  subst Y'
  simp

/-- **Transport detects the identity**: conjugating `f : Y ⟶ Y` by the object equality `X = Y`
gives `𝟙 X` if and only if `f = 𝟙 Y`. -/
theorem eqToHom_conjugate_eq_id_iff {C : Type*} [Category* C] {X Y : C} (h : X = Y)
    (f : Y ⟶ Y) : eqToHom h ≫ f ≫ eqToHom h.symm = 𝟙 X ↔ f = 𝟙 Y := by
  subst h
  simp

/-- **Transport respects composition**: the transport of `f` is the composite of the transports
of `g` and `h` if and only if `f = g ≫ h`. -/
theorem eqToHom_conjugate_eq_comp_iff {C : Type*} [Category* C] {X X' Y Y' Z Z' : C}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (f : X' ⟶ Z') (g : X' ⟶ Y') (h : Y' ⟶ Z') :
    eqToHom hX ≫ f ≫ eqToHom hZ.symm =
        (eqToHom hX ≫ g ≫ eqToHom hY.symm) ≫ eqToHom hY ≫ h ≫ eqToHom hZ.symm ↔
      f = g ≫ h := by
  subst hX hY hZ
  simp

/-- If `f ≫ g = h`, then the transport of `f` followed by the transport of `g` along its source is
the transport of `h` along its source. -/
theorem eqToHom_conjugate_comp_eqToHom_comp {C : Type*} [Category* C] {X X' Y Y' Z : C}
    (hX : X = X') (hY : Y = Y') {f : X' ⟶ Y'} {g : Y' ⟶ Z} {h : X' ⟶ Z} (hfg : f ≫ g = h) :
    (eqToHom hX ≫ f ≫ eqToHom hY.symm) ≫ eqToHom hY ≫ g = eqToHom hX ≫ h := by
  simp [hfg]

/-- Transports of two morphisms with composite zero have composite zero. -/
theorem eqToHom_conjugate_comp_eq_zero {C : Type*} [Category* C] [Limits.HasZeroMorphisms C]
    {X X' Y Y' Z Z' : C} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {f : X' ⟶ Y'} {g : Y' ⟶ Z'}
    (h : f ≫ g = 0) :
    (eqToHom hX ≫ f ≫ eqToHom hY.symm) ≫ eqToHom hY ≫ g ≫ eqToHom hZ.symm = 0 := by
  simp [reassoc_of% h]

/-- **Transport respects addition**: in a preadditive category, the transport of `f` is the sum of
the transports of `g` and `h` if and only if `f = g + h`. -/
theorem eqToHom_conjugate_add_iff {C : Type*} [Category* C] [Preadditive C] {X X' Y Y' : C}
    (hX : X = X') (hY : Y' = Y) {f g h : X' ⟶ Y'} :
    eqToHom hX ≫ f ≫ eqToHom hY = (eqToHom hX ≫ g ≫ eqToHom hY) + (eqToHom hX ≫ h ≫ eqToHom hY) ↔
      f = g + h := by
  subst hX hY
  simp

/-- **Conjugating a commuting square by object equalities leaves it commuting**, and nothing else
becomes commuting that way: the square of transported edges commutes exactly when the original
one does. -/
theorem eqToHom_conjugate_square {C : Type*} [Category* C] {X X' Y Y' Z Z' W W' : C}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hW : W = W')
    (f : X' ⟶ Y') (g : Y' ⟶ Z') (f' : X' ⟶ W') (g' : W' ⟶ Z') :
    (eqToHom hX ≫ f ≫ eqToHom hY.symm) ≫ eqToHom hY ≫ g ≫ eqToHom hZ.symm =
        (eqToHom hX ≫ f' ≫ eqToHom hW.symm) ≫ eqToHom hW ≫ g' ≫ eqToHom hZ.symm ↔
      f ≫ g = f' ≫ g' := by
  subst hX
  subst hY
  subst hZ
  subst hW
  simp

/-- **Conjugation by object equalities is injective**: two morphisms have the same conjugate if
and only if they are equal. -/
theorem eqToHom_conjugate_inj {C : Type*} [Category* C] {X X' Y Y' : C} (hX : X' = X)
    (hY : Y = Y') {f g : X ⟶ Y} :
    eqToHom hX ≫ f ≫ eqToHom hY = eqToHom hX ≫ g ≫ eqToHom hY ↔ f = g := by
  subst hX hY
  simp

/-- **Conjugations may be moved between the horizontal and the vertical edges of a square**: the
square with horizontal edges `p`, `q` and conjugated vertical edges `f`, `g` commutes if and only
if the square with conjugated horizontal edges `p`, `q` and vertical edges `f`, `g` does. -/
theorem eqToHom_conjugate_vertical_square_iff_horizontal_square {C : Type*} [Category* C]
    {A A' B B' D D' E E' : C} (hA : A = A') (hB : B = B') (hD : D = D') (hE : E = E')
    (p : A' ⟶ B') (q : E' ⟶ D') (f : B ⟶ D) (g : A ⟶ E) :
    p ≫ (eqToHom hB.symm ≫ f ≫ eqToHom hD) = (eqToHom hA.symm ≫ g ≫ eqToHom hE) ≫ q ↔
      (eqToHom hA ≫ p ≫ eqToHom hB.symm) ≫ f = g ≫ eqToHom hE ≫ q ≫ eqToHom hD.symm := by
  subst hA hB hD hE
  simp

/-- **Transport along an index equality commutes with identifications through a functor**: given
families `X` in `C` and `Y` in `D` with isomorphisms `e i : Y i ≅ F.obj (X i)`, the transport
`Y i ⟶ Y j` along `i = j` is the conjugate by `e` of the image under `F` of the transport
`X i ⟶ X j`. -/
theorem eqToHom_eq_iso_hom_map_eqToHom {ι C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X : ι → C} {Y : ι → D} (e : ∀ i, Y i ≅ F.obj (X i)) {i j : ι} (h : i = j) :
    eqToHom (congrArg Y h) = (e i).hom ≫ F.map (eqToHom (congrArg X h)) ≫ (e j).inv := by
  subst h
  simp

/-- **Two-stage transport of an isomorphism**: conjugating `e : Y ≅ Z` by `eqToIso` along
`X = Y` and `Z = V`, and then along `W = X` and `V = U`, agrees with conjugating along the
composite equalities `W = Y` and `Z = U`. -/
theorem eqToIso_conjugate_trans {C : Type*} [Category* C] {U V W X Y Z : C}
    (h₁ : W = X) (h₂ : X = Y) (e : Y ≅ Z) (h₃ : Z = V) (h₄ : V = U) :
    eqToIso (h₁.trans h₂) ≪≫ e ≪≫ eqToIso (h₃.trans h₄) =
      eqToIso h₁ ≪≫ (eqToIso h₂ ≪≫ e ≪≫ eqToIso h₃) ≪≫ eqToIso h₄ := by
  subst h₁ h₂ h₃ h₄
  simp

open Opposite in
/-- Taking `Quiver.Hom.unop` of heterogeneously equal morphisms in the opposite quiver between
equal endpoints yields heterogeneously equal morphisms. -/
theorem unop_heq {C : Type*} [Quiver C] {X₁ X₂ Y₁ Y₂ : Cᵒᵖ}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hf : f₁ ≍ f₂) :
    f₁.unop ≍ f₂.unop := by
  subst hX hY
  obtain rfl := eq_of_heq hf
  rfl

/-- Two morphisms between equal endpoints satisfy `f ≫ eqToHom hY = eqToHom hX ≫ g` if and only
if the equation holds after factoring the left and right transports through intermediate equal
objects `X₀` and `Y₀`. -/
theorem comp_eqToHom_eq_eqToHom_comp_iff {C : Type*} [Category* C]
    {X₁ X₂ X₀ Y₁ Y₂ Y₀ : C} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (hX₁ : X₁ = X₀) (hX₂ : X₀ = X₂) (hY₁ : Y₁ = Y₀) (hY₂ : Y₂ = Y₀) :
    f ≫ eqToHom hY = eqToHom hX ≫ g ↔
      f ≫ eqToHom hY₁ = eqToHom hX₁ ≫ eqToHom hX₂ ≫ g ≫ eqToHom hY₂ := by
  subst hX hY hX₁ hY₁
  simp

/-- Two natural transformations whose components are all `eqToHom` are equal. -/
theorem natTrans_eq_of_app_eqToHom {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} {α β : F ⟶ G}
    (hα : ∀ X, ∃ h, α.app X = eqToHom h)
    (hβ : ∀ X, ∃ h, β.app X = eqToHom h) : α = β := by
  apply NatTrans.ext
  funext X
  obtain ⟨_, hαX⟩ := hα X
  obtain ⟨_, hβX⟩ := hβ X
  simp [hαX, hβX]

/-- The components of `eqToIso h` for an equality of functors `h : F = G` are `eqToHom`. -/
theorem eqToIso_hom_app_eqToHom {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (h : F = G) (X : C) :
    ∃ hX, (eqToIso h).hom.app X = eqToHom hX :=
  ⟨congrArg (fun K : C ⥤ D ↦ K.obj X) h, by simp⟩

/-- Vertical composition preserves the property that a natural transformation's component is
`eqToHom`. -/
theorem natTrans_comp_app_eqToHom {C D : Type*} [Category* C] [Category* D]
    {F G H : C ⥤ D} {α : F ⟶ G} {β : G ⟶ H} {X : C}
    (hα : ∃ h, α.app X = eqToHom h)
    (hβ : ∃ h, β.app X = eqToHom h) :
    ∃ h, (α ≫ β).app X = eqToHom h := by
  obtain ⟨h₁, hα⟩ := hα
  obtain ⟨h₂, hβ⟩ := hβ
  exact ⟨h₁.trans h₂, by simp [hα, hβ]⟩

/-- Right whiskering preserves the property that a natural transformation's component is
`eqToHom`. -/
theorem whiskerRight_app_eqToHom {C D E : Type*}
    [Category* C] [Category* D] [Category* E]
    {F G : C ⥤ D} {α : F ⟶ G} {H : D ⥤ E} {X : C}
    (hα : ∃ h, α.app X = eqToHom h) :
    ∃ h, (Functor.whiskerRight α H).app X = eqToHom h := by
  obtain ⟨h₁, hα⟩ := hα
  exact ⟨congrArg H.obj h₁, by simp [hα, eqToHom_map]⟩

/-- Left whiskering preserves the property that a natural transformation's component is
`eqToHom`. -/
theorem whiskerLeft_app_eqToHom {C D E : Type*}
    [Category* C] [Category* D] [Category* E]
    {H : C ⥤ D} {F G : D ⥤ E} {α : F ⟶ G} {X : C}
    (hα : ∃ h, α.app (H.obj X) = eqToHom h) :
    ∃ h, (Functor.whiskerLeft H α).app X = eqToHom h := by
  obtain ⟨h₁, hα⟩ := hα
  exact ⟨h₁, by simp [hα]⟩

end TauCeti

namespace CategoryTheory.Functor

/-- A functor sends morphisms which agree up to equalities of their endpoints to morphisms which
agree in the same way. -/
theorem map_heq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y X' Y' : C}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hX : X = X') (hY : Y = Y') (h : f ≍ f') :
    F.map f ≍ F.map f' := by
  subst hX hY
  rw [eq_of_heq h]

/-- A faithful functor reflects monomorphisms up to heterogeneous equality of morphisms. -/
theorem mono_of_map_heq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [F.Faithful]
    {X Y : C} {A B : D} {f : X ⟶ Y} {g : A ⟶ B} (hX : F.obj X = A) (hY : F.obj Y = B)
    (h : F.map f ≍ g) [Mono g] : Mono f := by
  have : Mono (F.map f) := by
    subst hX hY
    rwa [eq_of_heq h]
  exact F.mono_of_mono_map this

/-- A faithful functor reflects epimorphisms up to heterogeneous equality of morphisms. -/
theorem epi_of_map_heq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [F.Faithful]
    {X Y : C} {A B : D} {f : X ⟶ Y} {g : A ⟶ B} (hX : F.obj X = A) (hY : F.obj Y = B)
    (h : F.map f ≍ g) [Epi g] : Epi f := by
  have : Epi (F.map f) := by
    subst hX hY
    rwa [eq_of_heq h]
  exact F.epi_of_epi_map this

/-- Transporting a morphism along object equalities, applying a functor `F`, and transporting along
equalities of the images agrees with applying `F` and transporting directly along the composed
equalities. -/
theorem eqToHom_conjugate_map_conjugate {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X X' Y Y' : C} {A B : D} (hX : X = X') (hY : Y = Y')
    (hA : A = F.obj X) (hB : B = F.obj Y) (f : X' ⟶ Y') :
    eqToHom hA ≫ F.map (eqToHom hX ≫ f ≫ eqToHom hY.symm) ≫ eqToHom hB.symm =
      eqToHom (hA.trans (congrArg F.obj hX)) ≫ F.map f ≫
        eqToHom (hB.trans (congrArg F.obj hY)).symm := by
  subst hX hY hA hB
  simp

/-- On a thin category, such as a preorder, the images under a functor `F` of two morphisms
`f : X ⟶ Y` and `g : X' ⟶ Y'` between equal endpoints agree up to the transports along those
equalities, since `f` and `g` agree up to the same transports. -/
theorem map_comp_eqToHom_of_isThin {C D : Type*} [Category* C] [Category* D] [Quiver.IsThin C]
    (F : C ⥤ D) {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') (hX : X = X') (hY : Y = Y') :
    F.map f ≫ eqToHom (congrArg F.obj hY) = eqToHom (congrArg F.obj hX) ≫ F.map g := by
  subst hX hY
  simp [Subsingleton.elim f g]

/-- A functor out of a preorder sends inequalities with equal endpoints to the same morphism, up to
the identifications of the endpoints. -/
theorem map_homOfLE_eq {α D : Type*} [Preorder α] [Category* D] (G : α ⥤ D) {a a' b b' : α}
    (ha : a = a') (hb : b = b') (h : a ≤ b) :
    G.map (homOfLE h) =
      eqToHom (congrArg G.obj ha) ≫ G.map (homOfLE (ha ▸ hb ▸ h)) ≫
        eqToHom (congrArg G.obj hb).symm := by
  subst ha hb
  simp

/-- The variant of `CategoryTheory.Functor.map_homOfLE_eq` for the opposites of the morphisms given
by a functor `α ⥤ Dᵒᵖ`. -/
theorem unop_map_homOfLE_eq {α D : Type*} [Preorder α] [Category* D] (G : α ⥤ Dᵒᵖ)
    {a a' b b' : α} (ha : a = a') (hb : b = b') (h : a ≤ b) :
    (G.map (homOfLE h)).unop =
      eqToHom (congrArg (fun j ↦ Opposite.unop (G.obj j)) hb) ≫
        (G.map (homOfLE (ha ▸ hb ▸ h))).unop ≫
          eqToHom (congrArg (fun j ↦ Opposite.unop (G.obj j)) ha).symm := by
  subst ha hb
  simp

/-- Transporting `F.map` of a conjugated morphism back along the induced object equalities
recovers the conjugate of `F.map u`. -/
theorem eqToHom_conjugate_map_eqToHom_conjugate {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A₁ A₂ B₁ B₂ : C} {P Q : D}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hP : P = F.obj A₁) (hQ : Q = F.obj B₁)
    (hP' : P = F.obj A₂) (hQ' : Q = F.obj B₂) (u : A₁ ⟶ B₁) :
    eqToHom hP' ≫ F.map (eqToHom hA.symm ≫ u ≫ eqToHom hB) ≫ eqToHom hQ'.symm =
      eqToHom hP ≫ F.map u ≫ eqToHom hQ.symm := by
  subst hA hB hP hQ
  simp

/-- Given an epimorphism `u : J ⟶ F.obj I` and the composites `ηB`, `ηA`, `ψ` of `u` and
`eqToHom`s with the images under `F` of `eB`, `eA`, `f`, the functor `F` identifies `eB ≫ f` with
`eA` if and only if the triangle `ηB ≫ ψ = ηA` commutes. -/
theorem map_comp_eq_iff_of_eqToHom_conjugate {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {I B A : C} {J B' A' : D}
    {hB : B' = F.obj B} {hA : F.obj A = A'}
    {u : J ⟶ F.obj I} [Epi u]
    {eB : I ⟶ B} {eA : I ⟶ A} {f : B ⟶ A}
    {ηB : J ⟶ B'} {ηA : J ⟶ A'} {ψ : B' ⟶ A'}
    (hηB : ηB = u ≫ F.map eB ≫ eqToHom hB.symm)
    (hηA : ηA = u ≫ F.map eA ≫ eqToHom hA)
    (hψ : ψ = eqToHom hB ≫ F.map f ≫ eqToHom hA) :
    F.map (eB ≫ f) = F.map eA ↔ ηB ≫ ψ = ηA := by
  subst hB hA hηB hηA hψ
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc,
    ← Functor.map_comp, cancel_epi]

open Opposite

/-- In a thin category, transport of an identity precomposition cancels the two mapped arrows. -/
theorem map_comp_whiskeringLeft_eqToIso_op_id_app
    {C : Type*} [Category* C] [Quiver.IsThin C] {A : Type*} [Category* A]
    (F : C ⥤ C) (q : F = 𝟭 C) (P : Cᵒᵖ ⥤ A) {V W : C}
    (i : F.obj W ⟶ V) (j : V ⟶ W) :
    P.map i.op ≫ (F.op ⋙ P).map j.op ≫
      ((eqToIso (congrArg
        (fun G : C ⥤ C ↦ (Functor.whiskeringLeft Cᵒᵖ Cᵒᵖ A).obj G.op) q) ≪≫
        Functor.whiskeringLeftObjIdIso (C := Cᵒᵖ) (E := A)).hom.app P).app (op V) = 𝟙 _ := by
  subst F
  simp [Functor.whiskeringLeft, ← P.map_comp,
    Subsingleton.elim (i.op ≫ j.op) (𝟙 (op V))]

/-- The component of equality transport by precomposition is the image of object equality. -/
theorem whiskeringLeft_eqToIso_hom_app_app
    {C : Type*} [Category* C] {D : Type*} [Category* D] {A : Type*} [Category* A]
    (F G : C ⥤ D) (q : F = G) (P : D ⥤ A) (V : C) :
    (((eqToIso (congrArg
      (fun G : C ⥤ D ↦ (Functor.whiskeringLeft C D A).obj G) q)).hom.app P).app V) =
        P.map (eqToHom (congrArg (fun G : C ⥤ D ↦ G.obj V) q)) := by
  subst G
  simp

/-- The component at `P` of a successive precomposition comparison `α`, `β`, followed by the
composition comparison, equality transport along `q : F ⋙ G = H` and a final isomorphism `ε`,
is the composite of the components of `α`, `β`, the transported equality and `ε`. -/
theorem whiskeringLeft_transport_comp_hom_app
    {C : Type*} [Category* C] {D : Type*} [Category* D]
    {E : Type*} [Category* E] {A : Type*} [Category* A]
    {B : Type*} [Category* B]
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E) (q : F ⋙ G = H)
    {S : (E ⥤ A) ⥤ B} {U : (D ⥤ A) ⥤ B} {T : (C ⥤ A) ⥤ B}
    {V : (E ⥤ A) ⥤ B}
    (α : S ≅ (whiskeringLeft D E A).obj G ⋙ U)
    (β : U ≅ (whiskeringLeft C D A).obj F ⋙ T)
    (ε : (whiskeringLeft C E A).obj H ⋙ T ≅ V) (P : E ⥤ A) :
    (α ≪≫ isoWhiskerLeft ((whiskeringLeft D E A).obj G) β ≪≫
        (associator _ _ _).symm ≪≫
        isoWhiskerRight ((whiskeringLeftObjCompIso (E := A) F G).symm ≪≫
          eqToIso (congrArg (fun K : C ⥤ E ↦ (whiskeringLeft C E A).obj K) q)) T ≪≫
        ε).hom.app P =
      α.hom.app P ≫ β.hom.app (G ⋙ P) ≫
        T.map ((eqToIso (congrArg
          (fun K : C ⥤ E ↦ (whiskeringLeft C E A).obj K) q)).hom.app P) ≫
        ε.hom.app P := by
  -- Unfold the single canonical composition comparison here, before any client takes components.
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, isoWhiskerLeft_hom,
    whiskerLeft_app, isoWhiskerRight_hom, whiskerRight_app, associator_inv_app,
    whiskeringLeftObjCompIso, Iso.refl_inv, NatTrans.id_app, Category.id_comp]
  exact congrArg
    (fun f : (F ⋙ G) ⋙ P ⟶ H ⋙ P ↦
      α.hom.app P ≫ β.hom.app (G ⋙ P) ≫ T.map f ≫ ε.hom.app P)
    (Category.id_comp ((eqToIso (congrArg
      (fun K : C ⥤ E ↦ (whiskeringLeft C E A).obj K) q)).hom.app P))

end CategoryTheory.Functor

namespace CategoryTheory.WideSubcategory

/-- The underlying morphism of an `eqToHom` in a wide subcategory is the `eqToHom` on the
underlying objects. -/
@[simp]
lemma eqToHom_hom {C : Type*} [Category* C] {P : MorphismProperty C} [P.IsMultiplicative]
    {X Y : WideSubcategory P} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg WideSubcategory.obj h) := by
  subst h
  rfl

end CategoryTheory.WideSubcategory

namespace CategoryTheory.MorphismProperty

/-- Transport a morphism property along a strict functor retraction `G ⋙ F = 𝟭 D` and a
heterogeneous equality `G.map f ≍ g`. -/
theorem map_of_heq_of_comp_eq_id {C D : Type*} [Category* C] [Category* D] (W : MorphismProperty D)
    {F : C ⥤ D} {G : D ⥤ C} (hGF : G ⋙ F = 𝟭 D) {X Y : D} {f : X ⟶ Y} (hf : W f)
    {A B : C} {g : A ⟶ B} (hA : G.obj X = A) (hB : G.obj Y = B) (h : G.map f ≍ g) :
    W (F.map g) := by
  have hX := ((congrArg F.obj hA.symm).trans (Functor.congr_obj hGF X))
  have hY := ((congrArg F.obj hB.symm).trans (Functor.congr_obj hGF Y))
  exact W.of_eq hf hX.symm hY.symm
    ((conj_eqToHom_iff_heq' _ _ hX hY.symm).mpr
      ((F.map_heq hA hB h).symm.trans (Functor.hcongr_hom hGF f)))

end CategoryTheory.MorphismProperty
