/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Comp
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Intertwine

/-!
# Pullback of étale cohomology along a morphism over a fixed base

Let `p : Y ⟶ X` and `p' : Y' ⟶ X` be morphisms of schemes, `h : Y' ⟶ Y` a morphism over `X`, and
`F` an abelian sheaf on the small étale site of `X`. This file defines the pullback

`h^* : Hⁿ(Y, p⁻¹ F) →+ Hⁿ(Y', p'⁻¹ F)`

(`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMapOver`). It is the map of covers `h^♯` of
`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap` for the square `h ≫ p = p' ≫ 𝟙 X`, whose target is
`Hⁿ(Y', p'⁻¹ (𝟙 X)⁻¹ F)`, followed by the identification `(𝟙 X)⁻¹ F ≅ F`. For an endomorphism `a`
of `Y` over `X` it is the action `a^♮`
(`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMapOver_eq_smallEtaleCoverAction`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_smallEtaleCoverMapOver` and
  `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMapOver_smallEtaleCoverMap`: the composite of `h^*`
  with the map of covers of a square, in either order, is the map of covers of the pasted square.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_congr` and
  `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_congr_base`: the map of covers for equal top or
  bottom morphisms.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMapOver_comp`: `(h ∘ h')^* = h'^* ∘ h^*`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMapOver`: `h^*` intertwines
  the actions of endomorphisms `a` of `Y` and `a'` of `Y'` over `X` with `h ∘ a' = a ∘ h`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMapOver_naturality` and
  `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMapOver_δ`: naturality in `F` and compatibility with
  connecting homomorphisms.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w u

open CategoryTheory Limits Abelian

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

section Congr

variable {X Y X' Y' : Scheme.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X')
  [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})]

/-- Equal top morphisms `h₁ = h₂` of two squares with the same other sides have the same map of
covers. -/
theorem smallEtaleCoverMap_congr {g : X' ⟶ X} {h₁ h₂ : Y' ⟶ Y} (hh : h₁ = h₂)
    (w₁ : h₁ ≫ p = p' ≫ g) (w₂ : h₂ ≫ p = p' ≫ g)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    smallEtaleCoverMap p p' g h₁ w₁ F n = smallEtaleCoverMap p p' g h₂ w₂ F n := by
  subst hh
  rfl

/-- Replacing the bottom morphism `g₁` of a square by an equal morphism `g₂` changes the map of
covers by the identification `g₁⁻¹ F ≅ g₂⁻¹ F` on coefficients. -/
theorem smallEtaleCoverMap_congr_base {g₁ g₂ : X' ⟶ X} (h : Y' ⟶ Y) (hg : g₁ = g₂)
    (w₁ : h ≫ p = p' ≫ g₁) (w₂ : h ≫ p = p' ≫ g₂)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleCoverMap p p' g₂ h w₂ F n x =
      Sheaf.H.map ((p'.smallEtalePullback AddCommGrpCat.{u}).map
        ((smallEtalePullbackCongr hg AddCommGrpCat.{u}).hom.app F)) n
        (smallEtaleCoverMap p p' g₁ h w₁ F n x) := by
  subst hg
  simp

end Congr

section Over

variable {X Y Y' : Scheme.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X) (h : Y' ⟶ Y) (w : h ≫ p = p')
  [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})]

/-- **Pullback of étale cohomology along a morphism over `X`.** For `p : Y ⟶ X`, `p' : Y' ⟶ X` and
`h : Y' ⟶ Y` with `h ≫ p = p'`, the map `Hⁿ(Y, p⁻¹ F) →+ Hⁿ(Y', p'⁻¹ F)`: the map of covers of the
square `h ≫ p = p' ≫ 𝟙 X`, followed by the identification `(𝟙 X)⁻¹ F ≅ F` on coefficients. -/
def smallEtaleCoverMapOver (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n →+
      Sheaf.H ((p'.smallEtalePullback AddCommGrpCat.{u}).obj F) n :=
  (Sheaf.H.map ((p'.smallEtalePullback AddCommGrpCat.{u}).map
    ((smallEtalePullbackId X AddCommGrpCat.{u}).hom.app F)) n).comp
      (smallEtaleCoverMap p p' (𝟙 X) h (w.trans (Category.comp_id p').symm) F n)

/-- The defining formula of `smallEtaleCoverMapOver`. -/
lemma smallEtaleCoverMapOver_apply (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleCoverMapOver p p' h w F n x =
      Sheaf.H.map ((p'.smallEtalePullback AddCommGrpCat.{u}).map
        ((smallEtalePullbackId X AddCommGrpCat.{u}).hom.app F)) n
          (smallEtaleCoverMap p p' (𝟙 X) h (w.trans (Category.comp_id p').symm) F n x) :=
  (rfl)

/-- The map of covers of the square `h ≫ p = p' ≫ 𝟙 X` is the pullback along `h` over `X`, followed
by the identification `F ≅ (𝟙 X)⁻¹ F` on coefficients. -/
lemma smallEtaleCoverMap_eq_map_smallEtaleCoverMapOver (w' : h ≫ p = p' ≫ 𝟙 X)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleCoverMap p p' (𝟙 X) h w' F n x =
      Sheaf.H.map ((p'.smallEtalePullback AddCommGrpCat.{u}).map
        ((smallEtalePullbackId X AddCommGrpCat.{u}).inv.app F)) n
          (smallEtaleCoverMapOver p p' h w F n x) := by
  rw [smallEtaleCoverMapOver_apply, ← Sheaf.H.map_comp_apply, ← Functor.map_comp,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Sheaf.H.map_id_apply]

/-- The pullback along an endomorphism `a` of `Y` over `X` is the action `a^♮`. -/
theorem smallEtaleCoverMapOver_eq_smallEtaleCoverAction (a : Y ⟶ Y) (ha : a ≫ p = p)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    smallEtaleCoverMapOver p p a ha F n = p.smallEtaleCoverAction a ha F n := by
  ext x
  rw [smallEtaleCoverMapOver_apply, smallEtaleCoverMap_eq_map_smallEtaleCoverAction (ha := ha),
    ← Sheaf.H.map_comp_apply, ← Functor.map_comp, Iso.inv_hom_id_app]
  exact (congrArg (fun f ↦ Sheaf.H.map f n _) (CategoryTheory.Functor.map_id _ _)).trans
    (Sheaf.H.map_id_apply _)

/-- The pullback along the identity is the identity. -/
@[simp]
theorem smallEtaleCoverMapOver_id (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    smallEtaleCoverMapOver p p (𝟙 Y) (Category.id_comp p) F n = AddMonoidHom.id _ := by
  rw [smallEtaleCoverMapOver_eq_smallEtaleCoverAction, smallEtaleCoverAction_id]

/-- The pullback along a morphism over `X` is natural in the coefficient sheaf on `X`. -/
theorem smallEtaleCoverMapOver_naturality
    {F₁ F₂ : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}} (f : F₁ ⟶ F₂) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F₁) n) :
    smallEtaleCoverMapOver p p' h w F₂ n
        (Sheaf.H.map ((p.smallEtalePullback AddCommGrpCat.{u}).map f) n x) =
      Sheaf.H.map ((p'.smallEtalePullback AddCommGrpCat.{u}).map f) n
        (smallEtaleCoverMapOver p p' h w F₁ n x) := by
  rw [smallEtaleCoverMapOver_apply, smallEtaleCoverMapOver_apply, smallEtaleCoverMap_naturality,
    ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  congr 3
  exact (smallEtalePullbackId X AddCommGrpCat.{u}).hom.naturality f

/-- The pullback along a morphism over `X` commutes with the connecting homomorphisms of a short
exact sequence of abelian sheaves on `X`, pulled back to `Y` and to `Y'`. -/
theorem smallEtaleCoverMapOver_δ
    {S : ShortComplex (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})} (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (hn : n₀ + 1 = n₁)
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj S.X₃) n₀) :
    smallEtaleCoverMapOver p p' h w S.X₁ n₁
        (Sheaf.H.δ (hS.map_of_exact (p.smallEtalePullback AddCommGrpCat.{u})) n₀ n₁ hn x) =
      Sheaf.H.δ (hS.map_of_exact (p'.smallEtalePullback AddCommGrpCat.{u})) n₀ n₁ hn
        (smallEtaleCoverMapOver p p' h w S.X₃ n₀ x) := by
  rw [smallEtaleCoverMapOver_apply, smallEtaleCoverMapOver_apply, smallEtaleCoverMap_δ (hS := hS)]
  exact (Sheaf.H.δ_naturality n₀ n₁ hn _ _
    ((p'.smallEtalePullback AddCommGrpCat.{u}).mapShortComplex.map
      (S.mapNatTrans (smallEtalePullbackId X AddCommGrpCat.{u}).hom)) _).symm

end Over

section Paste

variable {X Y X' Y' Y'' : Scheme.{u}}
  [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y'') AddCommGrpCat.{u})]

/-- The pullback along a morphism `h : Y' ⟶ Y` over `X`, followed by the map of covers of a square
`h' ≫ p' = p'' ≫ g`, is the map of covers of the square `(h' ≫ h) ≫ p = p'' ≫ g`. -/
theorem smallEtaleCoverMap_smallEtaleCoverMapOver (p : Y ⟶ X) (p' : Y' ⟶ X) (p'' : Y'' ⟶ X')
    (h : Y' ⟶ Y) (w : h ≫ p = p') (g : X' ⟶ X) (h' : Y'' ⟶ Y') (w' : h' ≫ p' = p'' ≫ g)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleCoverMap p' p'' g h' w' F n (smallEtaleCoverMapOver p p' h w F n x) =
      smallEtaleCoverMap p p'' g (h' ≫ h) (by rw [Category.assoc, w, w']) F n x := by
  have hid := congrArg (fun e ↦ e.hom.app F) (smallEtalePullbackComp_id_right AddCommGrpCat.{u} g)
  have hc : (g.smallEtalePullbackComp (𝟙 X) AddCommGrpCat.{u}).inv.app F ≫
      (smallEtalePullbackCongr (Category.comp_id g) AddCommGrpCat.{u}).hom.app F =
        (g.smallEtalePullback AddCommGrpCat.{u}).map
          ((smallEtalePullbackId X AddCommGrpCat.{u}).hom.app F) := by
    rw [← Iso.symm_hom, hid]
    simp only [Iso.trans_hom, Category.assoc, ← NatTrans.comp_app]
    simp
  rw [smallEtaleCoverMapOver_apply, smallEtaleCoverMap_naturality,
    smallEtaleCoverMap_congr_base p p'' (h' ≫ h) (Category.comp_id g)
      (by rw [Category.assoc, w, w', Category.comp_id]),
    smallEtaleCoverMap_comp p p' p'' (𝟙 X) h (w.trans (Category.comp_id p').symm) g h' w',
    ← Sheaf.H.map_comp_apply, ← Functor.map_comp, hc]

/-- The map of covers of a square `h ≫ p = p' ≫ g`, followed by the pullback along a morphism
`h' : Y'' ⟶ Y'` over `X'`, is the map of covers of the square `(h' ≫ h) ≫ p = p'' ≫ g`. -/
theorem smallEtaleCoverMapOver_smallEtaleCoverMap (p : Y ⟶ X) (p' : Y' ⟶ X') (p'' : Y'' ⟶ X')
    (g : X' ⟶ X) (h : Y' ⟶ Y) (w : h ≫ p = p' ≫ g) (h' : Y'' ⟶ Y') (w' : h' ≫ p' = p'')
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleCoverMapOver p' p'' h' w' ((g.smallEtalePullback AddCommGrpCat.{u}).obj F) n
        (smallEtaleCoverMap p p' g h w F n x) =
      smallEtaleCoverMap p p'' g (h' ≫ h) (by rw [Category.assoc, w, reassoc_of% w']) F n x := by
  have hid := congrArg (fun e ↦ e.hom.app F) (smallEtalePullbackComp_id_left AddCommGrpCat.{u} g)
  have hc : (smallEtalePullbackComp (𝟙 X') g AddCommGrpCat.{u}).inv.app F ≫
      (smallEtalePullbackCongr (Category.id_comp g) AddCommGrpCat.{u}).hom.app F =
        (smallEtalePullbackId X' AddCommGrpCat.{u}).hom.app
          ((g.smallEtalePullback AddCommGrpCat.{u}).obj F) := by
    rw [← Iso.symm_hom, hid]
    simp only [Iso.trans_hom, Category.assoc, ← NatTrans.comp_app]
    simp
  rw [smallEtaleCoverMapOver_apply,
    smallEtaleCoverMap_congr_base p p'' (h' ≫ h) (Category.id_comp g)
      (by rw [Category.assoc, w, reassoc_of% w', Category.id_comp]),
    smallEtaleCoverMap_comp p p' p'' g h w (𝟙 X') h' (w'.trans (Category.comp_id p'').symm),
    ← Sheaf.H.map_comp_apply, ← Functor.map_comp, hc]

/-- **The pullback along a composite over `X`** is the composite of the pullbacks:
`(h ∘ h')^* = h'^* ∘ h^*`. -/
theorem smallEtaleCoverMapOver_comp (p : Y ⟶ X) (p' : Y' ⟶ X) (p'' : Y'' ⟶ X)
    (h : Y' ⟶ Y) (w : h ≫ p = p') (h' : Y'' ⟶ Y') (w' : h' ≫ p' = p'')
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleCoverMapOver p p'' (h' ≫ h) (by rw [Category.assoc, w, w']) F n x =
      smallEtaleCoverMapOver p' p'' h' w' F n (smallEtaleCoverMapOver p p' h w F n x) := by
  rw [smallEtaleCoverMapOver_apply, smallEtaleCoverMapOver_apply p' p'',
    smallEtaleCoverMap_smallEtaleCoverMapOver]

end Paste

section Intertwine

variable {X Y Y' : Scheme.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X) (h : Y' ⟶ Y) (w : h ≫ p = p')
  [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})]

/-- **The pullback along a morphism over `X` intertwines the actions**: for endomorphisms `a` of `Y`
and `a'` of `Y'` over `X` with `h ∘ a' = a ∘ h`, `a'^♮ ∘ h^* = h^* ∘ a^♮`. -/
theorem smallEtaleCoverAction_smallEtaleCoverMapOver (a : Y ⟶ Y) (ha : a ≫ p = p)
    (a' : Y' ⟶ Y') (ha' : a' ≫ p' = p') (hh : a' ≫ h = h ≫ a)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    p'.smallEtaleCoverAction a' ha' F n (smallEtaleCoverMapOver p p' h w F n x) =
      smallEtaleCoverMapOver p p' h w F n (p.smallEtaleCoverAction a ha F n x) := by
  rw [← smallEtaleCoverMapOver_eq_smallEtaleCoverAction,
    ← smallEtaleCoverMapOver_eq_smallEtaleCoverAction, ← smallEtaleCoverMapOver_comp,
    ← smallEtaleCoverMapOver_comp]
  simp only [hh]

end Intertwine

end

end AlgebraicGeometry.Scheme.Hom
