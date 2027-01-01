/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action

/-!
# Actions of group objects in slices and equivariant maps

Let a group object `G` over `S` act on `X` over `S`, and let `b : B ⟶ G` be a point of `G` with
values in `B`. The morphism `(t, x) ↦ b(t) x` from `B × X` to `X` is the base change of `B ⟶ S`
along `X ⟶ S`: the automorphism `(t, x) ↦ (t, b(t) x)` of `B × X` identifies it with the
projection, whose square is `CategoryTheory.Over.isPullback_snd_left_fst_left`.

A homomorphism on points between monoids in different slices gives a notion of equivariance
over the map of bases. This uses only the cartesian monoidal structures of the slices.

## Main declarations

* `CategoryTheory.Over.IsEquivariantAlong`: equivariance over a map of bases.
* `CategoryTheory.Over.IsEquivariantAlong.comp`: composition of equivariant maps.

* `CategoryTheory.Over.isPullback_whiskerRight_smul_left`: the cartesian square of the action
  through a point `b : B ⟶ G`.
* `CategoryTheory.Over.isPullback_smul_left`: the cartesian square of the action `G × X ⟶ X`.
* `CategoryTheory.Over.isPullback_associator_snd_smul_left`: the cartesian square of
  `(t, g, x) ↦ g x` from `B × G × X` to `X`.

For the cocycle condition of a linearisation, take `b` to be multiplication in
`isPullback_whiskerRight_smul_left` and `B = G` in `isPullback_associator_snd_smul_left`.
The remaining square is the projection square
`CategoryTheory.Over.isPullback_whiskerRight_snd_left` for multiplication.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

attribute [local instance] Over.cartesianMonoidalCategory

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] [HasPullbacks C] {S : C}

/-- Let `b` be a `B`-valued point of `G`. The morphism `(t, x) ↦ b(t) x` from `B × X` to `X` is
the base change of `B ⟶ S` along `X ⟶ S`. -/
theorem isPullback_whiskerRight_smul_left {G B : Over S} [GrpObj G] (b : B ⟶ G) (X : Over S)
    [ModObj G X] :
    IsPullback ((b ▷ X).left ≫ γ[G,X].left) (fst B X).left X.hom B.hom := by
  rw [← Over.comp_left]
  have hact : (b ▷ X) ≫ γ[G,X] = (fst B X ≫ b) • snd B X := by
    rw [TauCeti.comp_smul_eq_fst_smul_snd, whiskerRight_fst, whiskerRight_snd]
  -- The shear `(t, x) ↦ (t, b(t) x)`, with inverse `(t, x) ↦ (t, b(t)⁻¹ x)`.
  let σ : B ⊗ X ≅ B ⊗ X :=
    { hom := lift (fst B X) ((fst B X ≫ b) • snd B X)
      inv := lift (fst B X) ((fst B X ≫ b)⁻¹ • snd B X)
      hom_inv_id := by ext1 <;> simp [ModObj.comp_smul, GrpObj.comp_inv]
      inv_hom_id := by ext1 <;> simp [ModObj.comp_smul] }
  refine (isPullback_snd_left_fst_left B X).of_iso' ((Over.forget S).mapIso σ) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp [σ, hact]
  · simp [σ]

/-- The action `G × X ⟶ X` is the base change of `G ⟶ S` along `X ⟶ S`. -/
theorem isPullback_smul_left (G X : Over S) [GrpObj G] [ModObj G X] :
    IsPullback γ[G,X].left (fst G X).left X.hom G.hom := by
  simpa only [id_whiskerRight, Over.id_left, Category.id_comp] using
    isPullback_whiskerRight_smul_left (𝟙 G) X

/-- Let a group object `G` act on `X`. The morphism `(t, g, x) ↦ g x` from `B × G × X` to `X` is the
base change of `B × G ⟶ S` along `X ⟶ S`. -/
theorem isPullback_associator_snd_smul_left (B G X : Over S) [GrpObj G] [ModObj G X] :
    IsPullback (((α_ B G X).hom ≫ snd B (G ⊗ X)).left ≫ γ[G,X].left) (fst (B ⊗ G) X).left X.hom
      (B ⊗ G).hom := by
  have h : (α_ B G X).hom ≫ snd B (G ⊗ X) = snd B G ▷ X := by ext1 <;> simp
  rw [h]
  exact isPullback_whiskerRight_smul_left (snd B G) X

end CategoryTheory.Over

open Opposite
open scoped MonObj

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] {S X : C}
  [CartesianMonoidalCategory (Over S)] [CartesianMonoidalCategory (Over X)]
  {G : Mon (Over S)} {H : Mon (Over X)} {f : X ⟶ S}

/-- A morphism `t : Q ⟶ P` over `f : X ⟶ S`, from an object with an action of `H` to one with an
action of `G`, is equivariant along a homomorphism `φ` from the points of `H` to those of `G` if
`t (b • q) = φ b • t q` for all points `b` of `H` and `q` of `Q`. -/
structure IsEquivariantAlong (φ : yonedaMon.obj H ⟶ (Over.map f).op ⋙ yonedaMon.obj G)
    {P : Over S} {Q : Over X} [ModObj G.X P] [ModObj H.X Q] (t : (Over.map f).obj Q ⟶ P) :
    Prop where
  /-- Equivariance on points over every test object. -/
  map_smul_comp ⦃T : Over X⦄ (b : T ⟶ H.X) (q : T ⟶ Q) :
    let c : (Over.map f).obj T ⟶ G.X := φ.app (op T) b
    (Over.map f).map (b • q) ≫ t = c • ((Over.map f).map q ≫ t)

variable {Y : C} [CartesianMonoidalCategory (Over Y)] {L : Mon (Over Y)} {g : Y ⟶ X}
  {φ : yonedaMon.obj H ⟶ (Over.map f).op ⋙ yonedaMon.obj G}
  {ψ : yonedaMon.obj L ⟶ (Over.map g).op ⋙ yonedaMon.obj H}
  {χ : yonedaMon.obj L ⟶ (Over.map (g ≫ f)).op ⋙ yonedaMon.obj G}
  (hχ : ∀ ⦃T : Over Y⦄ (b : (yonedaMon.obj L).obj (op T)),
    φ.app (op ((Over.map g).obj T)) (ψ.app (op T) b) =
      (yonedaMon.obj G).map ((Over.mapComp g f).inv.app T).op (χ.app (op T) b))
  {P : Over S} {Q : Over X} {O : Over Y}
  [ModObj G.X P] [ModObj H.X Q] [ModObj L.X O]
  {t : (Over.map f).obj Q ⟶ P} {t' : (Over.map g).obj O ⟶ Q}

include hχ in
/-- If `χ` on points is the composite of `ψ` and `φ`, the composite of maps equivariant along
`ψ` and `φ` is equivariant along `χ`. -/
theorem IsEquivariantAlong.comp (ht : IsEquivariantAlong φ t) (ht' : IsEquivariantAlong ψ t') :
    IsEquivariantAlong χ ((Over.mapComp g f).hom.app O ≫ (Over.map f).map t' ≫ t) where
  map_smul_comp T b q := by
    have hw (x : T ⟶ O) : (Over.map (g ≫ f)).map x ≫ (Over.mapComp g f).hom.app O ≫
          (Over.map f).map t' ≫ t =
        (Over.mapComp g f).hom.app T ≫ (Over.map f).map ((Over.map g).map x ≫ t') ≫ t := by
      rw [(Over.mapComp g f).hom.naturality_assoc x]
      rw [Functor.comp_map, (Over.map f).map_comp, Category.assoc]
    have hb : (Over.mapComp g f).hom.app T ≫
        φ.app (op ((Over.map g).obj T)) (ψ.app (op T) b) = χ.app (op T) b :=
      (congrArg ((Over.mapComp g f).hom.app T ≫ ·) (hχ b)).trans
        ((Over.mapComp g f).hom_inv_id_app_assoc T _)
    simp only [hw, ht'.map_smul_comp,
      ht.map_smul_comp (T := (Over.map g).obj T) (ψ.app (op T) b) ((Over.map g).map q ≫ t'),
      ← hb]
    exact ModObj.comp_smul _ _ _

include hχ in
/-- If `χ` on points is the composite of `ψ` and `φ`, a map whose underlying morphism is
the composite of maps equivariant along `ψ` and `φ` is equivariant along `χ`. -/
theorem IsEquivariantAlong.comp_of_left_eq (ht : IsEquivariantAlong φ t)
    (ht' : IsEquivariantAlong ψ t') {u : (Over.map (g ≫ f)).obj O ⟶ P}
    (hu : u.left = t'.left ≫ t.left) : IsEquivariantAlong χ u := by
  have e : u = (Over.mapComp g f).hom.app O ≫ (Over.map f).map t' ≫ t := by
    ext1
    simpa using hu
  rw [e]
  exact ht.comp hχ ht'

end CategoryTheory.Over
