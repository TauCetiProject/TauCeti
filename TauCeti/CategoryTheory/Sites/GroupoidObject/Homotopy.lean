/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.GroupoidObject.Comp

/-!
# Homotopies between morphisms of groupoid objects

Let `F` and `F'` be morphisms `(X, R) ⟶ (X', R')` of groupoid objects in presheaves of sets. A
homotopy from `F` to `F'` is a morphism `η : X ⟶ R'` which attaches to every section `x` of `X` an
arrow `η x` from `F x` to `F' x`, such that for every arrow `r` of `R`, from `x` to `y`, the
composite of `F r` followed by `η y` is the composite of `η x` followed by `F' r`. In other words,
it is a family of natural transformations between the functors on groupoids of sections which
commutes with restriction. Homotopies are the 2-morphisms of groupoid objects, and they induce
2-morphisms between the induced morphisms of quotient stacks
(`TauCeti.Stack.quotient.homotopyEquivMapIso`).

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.Homotopy F F'`: homotopies from `F` to `F'`.
* `TauCeti.CategoryTheory.GroupoidObject.Homotopy.refl`,
  `TauCeti.CategoryTheory.GroupoidObject.Homotopy.symm`,
  `TauCeti.CategoryTheory.GroupoidObject.Homotopy.trans`: the constant homotopy, inverses and
  composites.

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1.
-/

public section

universe w' w v u

open CategoryTheory Opposite

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {G G' : GroupoidObject.{w} C}

/-- A homotopy between morphisms `F` and `F'` of groupoid objects `(X, R) ⟶ (X', R')`: a morphism
`η : X ⟶ R'` such that `η x` is an arrow from `F x` to `F' x` and, for every arrow `r` from `x` to
`y`, `F r` followed by `η y` is `η x` followed by `F' r`. -/
@[ext]
structure Homotopy (F F' : Hom G G') where
  /-- The arrow from `F x` to `F' x` attached to a section `x` of `X`. -/
  hom : G.X ⟶ G'.R
  /-- The arrow attached to `x` starts at `F x`. -/
  s_hom ⦃U : Cᵒᵖ⦄ (x : G.X.obj U) : G'.s.app U (hom.app U x) = F.homX.app U x
  /-- The arrow attached to `x` ends at `F' x`. -/
  t_hom ⦃U : Cᵒᵖ⦄ (x : G.X.obj U) : G'.t.app U (hom.app U x) = F'.homX.app U x
  /-- The arrows are natural with respect to the arrows of `G`. -/
  homR_c_hom ⦃U : Cᵒᵖ⦄ (r : G.R.obj U) :
    G'.c (F.homR.app U r) (hom.app U (G.t.app U r)) (by rw [F.t_homR, s_hom]) =
      G'.c (hom.app U (G.s.app U r)) (F'.homR.app U r) (by rw [t_hom, F'.s_homR])

namespace Homotopy

attribute [simp] s_hom t_hom

variable {F F' F'' : Hom G G'}

/-- The constant homotopy, which attaches to `x` the identity of `F x`. -/
def refl (F : Hom G G') : Homotopy F F where
  hom := F.homX ≫ G'.e
  s_hom _ _ := G'.s_e _
  t_hom _ _ := G'.t_e _
  homR_c_hom _ _ := (G'.c_e' _ _ _).trans (G'.e_c' _ _ _).symm

/-- The constant homotopy attaches to `x` the identity arrow of `F x`. -/
@[simp]
lemma refl_hom (F : Hom G G') : (refl F).hom = F.homX ≫ G'.e :=
  (rfl)

/-- The inverse homotopy, which attaches to `x` the inverse of `η x`. -/
def symm (η : Homotopy F F') : Homotopy F' F where
  hom := η.hom ≫ G'.i
  s_hom _ _ := (G'.s_i _).trans (η.t_hom _)
  t_hom _ _ := (G'.t_i _).trans (η.s_hom _)
  homR_c_hom U r := by
    -- in the groupoid of sections, this is the inverse of the naturality square of `η`
    let φ : (⟨F.homX.app U (G.s.app U r)⟩ : Fiber.{w} G' U) ⟶ ⟨F.homX.app U (G.t.app U r)⟩ :=
      ⟨F.homR.app U r, F.s_homR r, F.t_homR r⟩
    let φ' : (⟨F'.homX.app U (G.s.app U r)⟩ : Fiber.{w} G' U) ⟶ ⟨F'.homX.app U (G.t.app U r)⟩ :=
      ⟨F'.homR.app U r, F'.s_homR r, F'.t_homR r⟩
    let α (x : G.X.obj U) : (⟨F.homX.app U x⟩ : Fiber.{w} G' U) ⟶ ⟨F'.homX.app U x⟩ :=
      ⟨η.hom.app U x, η.s_hom x, η.t_hom x⟩
    have h : φ ≫ α _ = α _ ≫ φ' := Fiber.hom_ext (η.homR_c_hom r)
    have h' : φ' ≫ inv (α _) = inv (α _) ≫ φ := by
      rw [IsIso.comp_inv_eq, Category.assoc, h, IsIso.inv_hom_id_assoc]
    have h'' := congrArg Fiber.Hom.arr h'
    simp only [Fiber.comp_arr, Fiber.inv_arr] at h''
    simp only [NatTrans.comp_app, types_comp_apply]
    -- the arrows of `φ`, `φ'` and `α x` are `F r`, `F' r` and `η x` by construction
    exact h''

/-- The inverse homotopy attaches to `x` the inverse of the arrow `η x`. -/
@[simp]
lemma symm_hom (η : Homotopy F F') : η.symm.hom = η.hom ≫ G'.i :=
  (rfl)

/-- The composite of two homotopies, which attaches to `x` the composite of `η x` followed by
`θ x`. -/
def trans (η : Homotopy F F') (θ : Homotopy F' F'') : Homotopy F F'' where
  hom := G'.compArrows η.hom θ.hom (by ext U x; simp)
  s_hom _ _ := by simp
  t_hom _ _ := by simp
  homR_c_hom U r := by
    have h₁ := G'.c_assoc (F.homR.app U r) (η.hom.app U (G.t.app U r)) (θ.hom.app U (G.t.app U r))
      (by rw [F.t_homR, s_hom]) (by rw [t_hom, s_hom])
    have h₂ := G'.c_assoc (η.hom.app U (G.s.app U r)) (F'.homR.app U r) (θ.hom.app U (G.t.app U r))
      (by rw [t_hom, F'.s_homR]) (by rw [F'.t_homR, s_hom])
    have h₃ := G'.c_assoc (η.hom.app U (G.s.app U r)) (θ.hom.app U (G.s.app U r))
      (F''.homR.app U r) (by rw [t_hom, s_hom]) (by rw [t_hom, F''.s_homR])
    simp only [η.homR_c_hom r] at h₁
    simp only [θ.homR_c_hom r] at h₂
    simp only [compArrows_app_apply]
    exact h₁.symm.trans (h₂.trans h₃.symm)

/-- The family of arrows of the composite homotopy is the composite of the families of arrows of
`η` and `θ`. -/
@[simp]
lemma trans_hom (η : Homotopy F F') (θ : Homotopy F' F'') :
    (η.trans θ).hom = G'.compArrows η.hom θ.hom (by ext U x; simp) :=
  (rfl)

/-- The composite homotopy attaches to `x` the composite of the arrows `η x` and `θ x`. -/
lemma trans_hom_app_apply (η : Homotopy F F') (θ : Homotopy F' F'') {U : Cᵒᵖ} (x : G.X.obj U) :
    (η.trans θ).hom.app U x = G'.c (η.hom.app U x) (θ.hom.app U x) (by rw [t_hom, s_hom]) := by
  simp

end Homotopy

end TauCeti.CategoryTheory.GroupoidObject
