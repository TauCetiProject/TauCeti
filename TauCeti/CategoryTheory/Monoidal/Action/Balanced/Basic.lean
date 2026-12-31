/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Products.Bifunctor

/-!
# Balanced functors

Let `C` be a monoidal category, `M` a category with a right action of `C` and `N` a category with
a left action of `C`. A `C`-balanced functor `M × N ⥤ P` is a functor `F` together with natural
isomorphisms `F (m ⊙ᵣ c, n) ≅ F (m, c ⊙ₗ n)`, the *balancing*, compatible with the associators and
unitors of the two actions. A morphism of balanced functors is a natural transformation commuting
with the balancings.

Balanced functors are the functors out of the relative tensor product `M ⊠_C N` of module
categories: the relative tensor product is characterised by a balanced functor `M × N ⥤ M ⊠_C N`
through which every balanced functor factors, uniquely up to unique isomorphism. This file sets up
the category of balanced functors and the precomposition functor
`TauCeti.ModuleBalancedFunctor.precompose F Q : (P ⥤ Q) ⥤ ModuleBalancedFunctor C M N Q`
attached to a balanced functor `F` into `P`, which expresses this factorisation. No linearity,
exactness or finiteness is assumed.

## Main definitions

* `TauCeti.ModuleBalancedFunctor C M N P`: the `C`-balanced functors `M × N ⥤ P`.
* `TauCeti.ModuleBalancedFunctor.Hom`: the balanced natural transformations, the morphisms of the
  category `TauCeti.ModuleBalancedFunctor.category`.
* `TauCeti.ModuleBalancedFunctor.forget`: the faithful functor to `M × N ⥤ P`.
* `TauCeti.ModuleBalancedFunctor.comp F G`: a balanced functor `F` followed by a functor `G`.
* `TauCeti.ModuleBalancedFunctor.precompose F Q`: the functor `G ↦ F.comp G` from `P ⥤ Q` to the
  balanced functors into `Q`.

## References

* [C. L. Douglas, C. Schommer-Pries, N. Snyder, *The balanced tensor product of module
  categories*](https://arxiv.org/abs/1406.4204), §3 (balanced functors and balanced natural
  transformations).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Prod MonoidalCategory MonoidalLeftAction MonoidalRightAction

variable (C : Type*) [Category* C] [MonoidalCategory C]
  (M : Type*) [Category* M] [MonoidalRightAction C M]
  (N : Type*) [Category* N] [MonoidalLeftAction C N]
  (P : Type*) [Category* P]

/-- A `C`-balanced functor `M × N ⥤ P`, for a right action of `C` on `M` and a left action of `C`
on `N`: a functor `F` with natural isomorphisms `F (m ⊙ᵣ c, n) ≅ F (m, c ⊙ₗ n)` that are
compatible with the associators of the two actions. Compatibility with the unitors is then
automatic, see `TauCeti.ModuleBalancedFunctor.balancing_unit`. -/
structure ModuleBalancedFunctor where
  /-- The underlying functor. -/
  toFunctor : M × N ⥤ P
  /-- The balancing isomorphism `F (m ⊙ᵣ c, n) ≅ F (m, c ⊙ₗ n)`. -/
  balancing (m : M) (c : C) (n : N) : toFunctor.obj (m ⊙ᵣ c, n) ≅ toFunctor.obj (m, c ⊙ₗ n)
  /-- The balancing is natural in `m`, `c` and `n`. -/
  balancing_naturality {m m' : M} {c c' : C} {n n' : N} (f : m ⟶ m') (g : c ⟶ c') (h : n ⟶ n') :
    toFunctor.map ((f ⊙ᵣₘ g) ×ₘ h) ≫ (balancing m' c' n').hom =
      (balancing m c n).hom ≫ toFunctor.map (f ×ₘ (g ⊙ₗₘ h))
  /-- Balancing by `c ⊗ c'` is balancing by `c'` followed by balancing by `c`, up to the
  associators of the two actions. -/
  balancing_tensor (m : M) (c c' : C) (n : N) :
    toFunctor.map ((αᵣ m c c').hom ×ₘ 𝟙 n) ≫ (balancing (m ⊙ᵣ c) c' n).hom ≫
        (balancing m c (c' ⊙ₗ n)).hom =
      (balancing m (c ⊗ c') n).hom ≫ toFunctor.map (𝟙 m ×ₘ (αₗ c c' n).hom)

namespace ModuleBalancedFunctor

attribute [reassoc] balancing_naturality balancing_tensor

variable {C M N P}

section Naturality

variable (F : ModuleBalancedFunctor C M N P)

/-- Naturality of the balancing in the variable acted on from the right. -/
@[reassoc (attr := simp)]
theorem balancing_naturality_left {m m' : M} (f : m ⟶ m') (c : C) (n : N) :
    F.toFunctor.map ((f ⊵ᵣ c) ×ₘ 𝟙 n) ≫ (F.balancing m' c n).hom =
      (F.balancing m c n).hom ≫ F.toFunctor.map (f ×ₘ 𝟙 (c ⊙ₗ n)) := by
  simpa [MonoidalRightAction.actionHom_def] using F.balancing_naturality f (𝟙 c) (𝟙 n)

/-- Naturality of the balancing in the acting object. -/
@[reassoc (attr := simp)]
theorem balancing_naturality_middle (m : M) {c c' : C} (g : c ⟶ c') (n : N) :
    F.toFunctor.map ((m ⊴ᵣ g) ×ₘ 𝟙 n) ≫ (F.balancing m c' n).hom =
      (F.balancing m c n).hom ≫ F.toFunctor.map (𝟙 m ×ₘ (g ⊵ₗ n)) := by
  simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
    F.balancing_naturality (𝟙 m) g (𝟙 n)

/-- Naturality of the balancing in the variable acted on from the left. -/
@[reassoc (attr := simp)]
theorem balancing_naturality_right (m : M) (c : C) {n n' : N} (h : n ⟶ n') :
    F.toFunctor.map (𝟙 (m ⊙ᵣ c) ×ₘ h) ≫ (F.balancing m c n').hom =
      (F.balancing m c n).hom ≫ F.toFunctor.map (𝟙 m ×ₘ (c ⊴ₗ h)) := by
  simpa [MonoidalLeftAction.actionHom_def] using F.balancing_naturality (𝟙 m) (𝟙 c) h

/-- The inverse of the balancing is natural in `m`, `c` and `n`. -/
@[reassoc]
theorem balancing_inv_naturality {m m' : M} {c c' : C} {n n' : N} (f : m ⟶ m') (g : c ⟶ c')
    (h : n ⟶ n') :
    F.toFunctor.map (f ×ₘ (g ⊙ₗₘ h)) ≫ (F.balancing m' c' n').inv =
      (F.balancing m c n).inv ≫ F.toFunctor.map ((f ⊙ᵣₘ g) ×ₘ h) := by
  rw [Iso.comp_inv_eq, Category.assoc, F.balancing_naturality, Iso.inv_hom_id_assoc]

/-- The two balancings by `c'` and then by `c` compose to the balancing by `c ⊗ c'`, up to the
associators of the two actions. -/
@[reassoc]
theorem balancing_hom_comp_balancing_hom (m : M) (c c' : C) (n : N) :
    (F.balancing (m ⊙ᵣ c) c' n).hom ≫ (F.balancing m c (c' ⊙ₗ n)).hom =
      F.toFunctor.map ((αᵣ m c c').inv ×ₘ 𝟙 n) ≫ (F.balancing m (c ⊗ c') n).hom ≫
        F.toFunctor.map (𝟙 m ×ₘ (αₗ c c' n).hom) := by
  rw [← F.balancing_tensor, ← F.toFunctor.map_comp_assoc]
  simp

/-- Balancing by the unit is trivial, up to the unitors of the two actions. This follows from the
naturality of the balancing and its compatibility with the associators, so it is not part of the
definition of a balanced functor. -/
@[reassoc (attr := simp)]
theorem balancing_unit (m : M) (n : N) :
    (F.balancing m (𝟙_ C) n).hom ≫ F.toFunctor.map (𝟙 m ×ₘ (λₗ n).hom) =
      F.toFunctor.map ((ρᵣ m).hom ×ₘ 𝟙 n) := by
  -- First the case of `m ⊙ᵣ 𝟙_ C`, cancelling the balancing at `(m, 𝟙_ C, n)`.
  have key : (F.balancing (m ⊙ᵣ 𝟙_ C) (𝟙_ C) n).hom ≫ F.toFunctor.map (𝟙 _ ×ₘ (λₗ n).hom) =
      F.toFunctor.map ((ρᵣ (m ⊙ᵣ 𝟙_ C)).hom ×ₘ 𝟙 n) := by
    rw [← cancel_mono (F.balancing m (𝟙_ C) n).hom, Category.assoc,
      F.balancing_naturality_right, F.balancing_hom_comp_balancing_hom_assoc,
      ← F.toFunctor.map_comp, prod_comp, Category.id_comp,
      ← MonoidalLeftAction.rightUnitor_actionHom, ← F.balancing_naturality_middle,
      ← F.toFunctor.map_comp_assoc, prod_comp, Category.id_comp,
      MonoidalRightAction.actionHom_rightUnitor, Iso.inv_hom_id_assoc]
  -- Then cancel the isomorphism `F.map (ρᵣ (m ⊙ᵣ 𝟙_ C) ×ₘ 𝟙 n)`, using naturality in `m`.
  have hρ : (ρᵣ[C] (m ⊙ᵣ 𝟙_ C)).hom = (ρᵣ[C] m).hom ⊵ᵣ 𝟙_ C := by simp
  have hswap : F.toFunctor.map ((ρᵣ[C] m).hom ×ₘ 𝟙 (𝟙_ C ⊙ₗ n)) ≫
      F.toFunctor.map (𝟙 m ×ₘ (λₗ n).hom) =
        F.toFunctor.map (𝟙 _ ×ₘ (λₗ n).hom) ≫ F.toFunctor.map ((ρᵣ m).hom ×ₘ 𝟙 n) := by
    simp [← F.toFunctor.map_comp]
  rw [hρ] at key
  rw [← cancel_epi (F.toFunctor.mapIso (Iso.prod (ρᵣ[C] (m ⊙ᵣ 𝟙_ C)) (Iso.refl n))).hom]
  simp only [Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, hρ]
  rw [F.balancing_naturality_left_assoc, hswap, reassoc_of% key]

end Naturality

/-- A morphism of balanced functors: a natural transformation commuting with the balancings. -/
@[ext]
structure Hom (F G : ModuleBalancedFunctor C M N P) where
  /-- The underlying natural transformation. -/
  hom : F.toFunctor ⟶ G.toFunctor
  /-- The natural transformation commutes with the balancings. -/
  comm (m : M) (c : C) (n : N) :
    hom.app (m ⊙ᵣ c, n) ≫ (G.balancing m c n).hom = (F.balancing m c n).hom ≫ hom.app (m, c ⊙ₗ n)

attribute [reassoc (attr := simp)] Hom.comm

/-- The `C`-balanced functors `M × N ⥤ P` form a category, with the identity and the composition
of natural transformations. -/
instance category : Category (ModuleBalancedFunctor C M N P) where
  Hom := Hom
  id F := { hom := 𝟙 F.toFunctor, comm := fun _ _ _ ↦ by simp }
  comp τ σ := { hom := τ.hom ≫ σ.hom, comm := fun _ _ _ ↦ by simp }

@[ext]
theorem hom_ext {F G : ModuleBalancedFunctor C M N P} {τ σ : F ⟶ G} (h : τ.hom = σ.hom) : τ = σ :=
  Hom.ext h

@[simp]
theorem id_hom (F : ModuleBalancedFunctor C M N P) : Hom.hom (𝟙 F) = 𝟙 F.toFunctor := (rfl)

@[simp]
theorem comp_hom {F G H : ModuleBalancedFunctor C M N P} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).hom = τ.hom ≫ σ.hom := (rfl)

/-- A morphism of balanced functors commutes with the inverses of the balancings. -/
@[reassoc (attr := simp)]
theorem Hom.comm_inv {F G : ModuleBalancedFunctor C M N P} (τ : F ⟶ G) (m : M) (c : C) (n : N) :
    τ.hom.app (m, c ⊙ₗ n) ≫ (G.balancing m c n).inv =
      (F.balancing m c n).inv ≫ τ.hom.app (m ⊙ᵣ c, n) := by
  rw [Iso.comp_inv_eq, Category.assoc, τ.comm, Iso.inv_hom_id_assoc]

/-- An isomorphism of balanced functors, from a natural isomorphism whose forward map commutes
with the balancings. -/
def isoMk {F G : ModuleBalancedFunctor C M N P} (e : F.toFunctor ≅ G.toFunctor)
    (h : ∀ (m : M) (c : C) (n : N),
      e.hom.app (m ⊙ᵣ c, n) ≫ (G.balancing m c n).hom =
        (F.balancing m c n).hom ≫ e.hom.app (m, c ⊙ₗ n)) :
    F ≅ G where
  hom := { hom := e.hom, comm := h }
  inv :=
    { hom := e.inv
      comm m c n := by
        rw [← cancel_epi (e.hom.app (m ⊙ᵣ c, n)), e.hom_inv_id_app_assoc, reassoc_of% (h m c n),
          e.hom_inv_id_app, Category.comp_id] }
  hom_inv_id := by ext1; exact e.hom_inv_id
  inv_hom_id := by ext1; exact e.inv_hom_id

@[simp]
theorem isoMk_hom_hom {F G : ModuleBalancedFunctor C M N P} (e : F.toFunctor ≅ G.toFunctor)
    (h : ∀ (m : M) (c : C) (n : N),
      e.hom.app (m ⊙ᵣ c, n) ≫ (G.balancing m c n).hom =
        (F.balancing m c n).hom ≫ e.hom.app (m, c ⊙ₗ n)) :
    (isoMk e h).hom.hom = e.hom := (rfl)

@[simp]
theorem isoMk_inv_hom {F G : ModuleBalancedFunctor C M N P} (e : F.toFunctor ≅ G.toFunctor)
    (h : ∀ (m : M) (c : C) (n : N),
      e.hom.app (m ⊙ᵣ c, n) ≫ (G.balancing m c n).hom =
        (F.balancing m c n).hom ≫ e.hom.app (m, c ⊙ₗ n)) :
    (isoMk e h).inv.hom = e.inv := (rfl)

variable (C M N P) in
/-- The functor sending a balanced functor to its underlying functor. -/
@[expose, reducible, simps]
def forget : ModuleBalancedFunctor C M N P ⥤ (M × N ⥤ P) where
  obj F := F.toFunctor
  map τ := τ.hom

instance : (forget C M N P).Faithful where
  map_injective h := hom_ext h

section Precompose

variable {Q : Type*} [Category* Q]

/-- A balanced functor `F : M × N ⥤ P` followed by a functor `G : P ⥤ Q`, balanced by the image
of the balancing of `F` under `G`. -/
@[expose, reducible]
def comp (F : ModuleBalancedFunctor C M N P) (G : P ⥤ Q) : ModuleBalancedFunctor C M N Q where
  toFunctor := F.toFunctor ⋙ G
  balancing m c n := G.mapIso (F.balancing m c n)
  balancing_naturality f g h := by
    simp only [Functor.comp_map, Functor.mapIso_hom, ← G.map_comp, F.balancing_naturality]
  balancing_tensor m c c' n := by
    simp only [Functor.comp_map, Functor.mapIso_hom, ← G.map_comp, F.balancing_tensor]

theorem comp_toFunctor (F : ModuleBalancedFunctor C M N P) (G : P ⥤ Q) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G := (rfl)

@[simp]
theorem comp_toFunctor_obj (F : ModuleBalancedFunctor C M N P) (G : P ⥤ Q) (p : M × N) :
    (F.comp G).toFunctor.obj p = G.obj (F.toFunctor.obj p) := (rfl)

@[simp]
theorem comp_toFunctor_map (F : ModuleBalancedFunctor C M N P) (G : P ⥤ Q) {p p' : M × N}
    (f : p ⟶ p') : (F.comp G).toFunctor.map f = G.map (F.toFunctor.map f) := (rfl)

@[simp]
theorem comp_balancing (F : ModuleBalancedFunctor C M N P) (G : P ⥤ Q) (m : M) (c : C) (n : N) :
    (F.comp G).balancing m c n = G.mapIso (F.balancing m c n) := (rfl)

variable (Q) in
/-- Precomposition with a balanced functor `F : M × N ⥤ P`: a functor `G : P ⥤ Q` goes to the
balanced functor `F.comp G`, and a natural transformation to its left whiskering by `F`. A
balanced functor `F` exhibits `P` as the relative tensor product `M ⊠_C N` with respect to
functors into `Q` exactly when this functor is an equivalence. -/
@[expose, reducible, simps obj map_hom]
def precompose (F : ModuleBalancedFunctor C M N P) : (P ⥤ Q) ⥤ ModuleBalancedFunctor C M N Q where
  obj G := F.comp G
  map {G G'} τ :=
    { hom := Functor.whiskerLeft F.toFunctor τ
      comm m c n := (τ.naturality (F.balancing m c n).hom).symm }

end Precompose

end ModuleBalancedFunctor

end TauCeti
