/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex
public import TauCeti.CategoryTheory.Monoidal.Center.Relative.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Functor

/-!
# The Davydov–Yetter complex

Let `F : C ⥤ D` be a monoidal functor between monoidal categories, and let `X` and `Y` be objects
of the relative centre `Z(F)` (`CategoryTheory.Functor.RelativeCenter`). Write `Tₙ(F)` for the
`n`-fold tensor functor `F.tensorPow n : (Fin n → C) ⥤ D`, sending `(X₀, …, X_{n-1})` to
`F X₀ ⊗ (⋯ ⊗ F X_{n-1})`. A Davydov–Yetter `n`-cochain with coefficients `X` and `Y`
(`CategoryTheory.Functor.DavydovYetterCochain`) is a natural transformation
`X ⊗ Tₙ(F)(-) ⟶ Tₙ(F)(-) ⊗ Y`. In degree `0` it is a morphism `X ⊗ 𝟙_ D ⟶ 𝟙_ D ⊗ Y`, that is a
morphism `X ⟶ Y` up to unitors.

An `n`-cochain `f` has `n + 2` cofaces, which are `(n + 1)`-cochains. At `(X₀, …, Xₙ)`:

* `DavydovYetterCochain.cofaceZero f` moves `X` past `F X₀` with the half-braiding of `X` and
  then applies `f` at `(X₁, …, Xₙ)`;
* `DavydovYetterCochain.cofaceInner a f`, for `a : Fin n`, applies `f` at the tuple with `X_a` and
  `X_{a+1}` tensored together, identified with `T_{n+1}(F)` through the tensorator of `F`
  (`CategoryTheory.Functor.tensorPowContractNthIso`);
* `DavydovYetterCochain.cofaceLast f` applies `f` at `(X₀, …, X_{n-1})` and then moves `Y` past
  `F Xₙ` with the half-braiding of `Y`, splitting off the last factor by
  `CategoryTheory.Functor.tensorPowSuccIso`.

They are assembled into `DavydovYetterCochain.coface i` for `i : Fin (n + 2)`, numbered from the
side of `X`, and satisfy the first cosimplicial identity
`coface j.succ (coface i f) = coface i.castSucc (coface j f)` for `i ≤ j`
(`DavydovYetterCochain.coface_succ_coface`). Its proof reduces to the monoidality of the two
half-braidings, the associativity of the tensorator of `F`, and the coherences of
`CategoryTheory.Functor.tensorPowContractNthIso` and `CategoryTheory.Functor.tensorPowSuccIso`.

When `D` is `R`-linear with `R`-bilinear tensor product, the cochains form `R`-modules and the
cofaces are `R`-linear. The Davydov–Yetter complex `CategoryTheory.Functor.davydovYetterComplex`
is the cochain complex of `R`-modules with differential `δ = ∑ᵢ (-1)ⁱ cofaceᵢ`; its degree `n`
cohomology is the Davydov–Yetter cohomology `H_DYⁿ(F; X, Y)`. That `δ ≫ δ = 0` follows from the
cosimplicial identity alone, by
`AlgebraicTopology.AlternatingCofaceMapComplex.sum_zsmul_comp_sum_zsmul_eq_zero`; no codegeneracies
are needed. Nothing here uses linearity of `C` or `F`, rigidity, or semisimplicity: these enter
only when the complex is compared with the comonad cochain complex of the central comonad.

## Main declarations

* `CategoryTheory.Functor.DavydovYetterCochain`: the Davydov–Yetter cochains;
* `CategoryTheory.Functor.DavydovYetterCochain.coface`: the coface maps, and
  `CategoryTheory.Functor.DavydovYetterCochain.coface_succ_coface`, the cosimplicial identity;
* `CategoryTheory.Functor.davydovYetterComplex`: the Davydov–Yetter complex, with differential
  `CategoryTheory.Functor.davydovYetterComplex_d_hom_apply`.

## References

* A. Davydov, *Twisting of monoidal structures*, arXiv:q-alg/9703001.
* D. Yetter, *Braided deformations of monoidal categories and Vassiliev invariants*, Contemp.
  Math. 230 (1998).
* A. M. Gainutdinov, J. Haferkamp, C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, Definition 3.3, (3.10)–(3.12).
-/

public section

open CategoryTheory MonoidalCategory TauCeti

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-!
### String-diagram identities

The coface maps and their cosimplicial identities reduce to the following identities in `D`,
stated for arbitrary objects and morphisms standing for the tensor powers, the components of a
cochain and the half-braidings. Stating them in this generality keeps the proofs below independent
of the definitional unfolding of the tensor powers.
-/

section Coherence

variable {X Y A A' B B' : D}

private theorem cofaceZero_naturality_aux (a : A ⟶ A') (b : B ⟶ B') (βA : X ⊗ A ⟶ A ⊗ X)
    (βA' : X ⊗ A' ⟶ A' ⊗ X) (φ : X ⊗ B ⟶ B ⊗ Y) (φ' : X ⊗ B' ⟶ B' ⊗ Y)
    (hβ : X ◁ a ≫ βA' = βA ≫ a ▷ X) (hφ : X ◁ b ≫ φ' = φ ≫ b ▷ Y) :
    X ◁ (a ⊗ₘ b) ≫ (α_ X A' B').inv ≫ βA' ▷ B' ≫ (α_ A' X B').hom ≫ A' ◁ φ' ≫ (α_ A' B' Y).inv =
      (α_ X A B).inv ≫ βA ▷ B ≫ (α_ A X B).hom ≫ A ◁ φ ≫ (α_ A B Y).inv ≫ (a ⊗ₘ b) ▷ Y := by
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ a) ▷ B ⊗≫ ((X ⊗ A') ◁ b ≫ βA' ▷ B') ⊗≫ A' ◁ φ' ⊗≫ 𝟙 _ := by
      rw [tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ a ≫ βA') ▷ B ⊗≫ A' ◁ (X ◁ b ≫ φ') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ βA ▷ B ⊗≫ (a ▷ (X ⊗ B) ≫ A' ◁ φ) ⊗≫ A' ◁ b ▷ Y ⊗≫ 𝟙 _ := by
      rw [hβ, hφ]; monoidal
    _ = _ := by
      rw [← whisker_exchange, tensorHom_def]; monoidal

@[reassoc]
private theorem cofaceLast_naturality_aux (a : A ⟶ A') (b : B ⟶ B') (βB : Y ⊗ B ⟶ B ⊗ Y)
    (βB' : Y ⊗ B' ⟶ B' ⊗ Y) (φ : X ⊗ A ⟶ A ⊗ Y) (φ' : X ⊗ A' ⟶ A' ⊗ Y)
    (hβ : Y ◁ b ≫ βB' = βB ≫ b ▷ Y) (hφ : X ◁ a ≫ φ' = φ ≫ a ▷ Y) :
    X ◁ (a ⊗ₘ b) ≫ (α_ X A' B').inv ≫ φ' ▷ B' ≫ (α_ A' Y B').hom ≫ A' ◁ βB' ≫ (α_ A' B' Y).inv =
      (α_ X A B).inv ≫ φ ▷ B ≫ (α_ A Y B).hom ≫ A ◁ βB ≫ (α_ A B Y).inv ≫ (a ⊗ₘ b) ▷ Y := by
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ a) ▷ B ⊗≫ ((X ⊗ A') ◁ b ≫ φ' ▷ B') ⊗≫ A' ◁ βB' ⊗≫ 𝟙 _ := by
      rw [tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ a ≫ φ') ▷ B ⊗≫ A' ◁ (Y ◁ b ≫ βB') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ φ ▷ B ⊗≫ (a ▷ (Y ⊗ B) ≫ A' ◁ βB) ⊗≫ A' ◁ b ▷ Y ⊗≫ 𝟙 _ := by
      rw [hφ, hβ]; monoidal
    _ = _ := by
      rw [← whisker_exchange, tensorHom_def]; monoidal

private theorem cofaceZero_cofaceZero_aux {A₀ A₁ M B : D} (μ : A₀ ⊗ A₁ ⟶ M) (δ : M ⟶ A₀ ⊗ A₁)
    (hμδ : μ ≫ δ = 𝟙 _) (β₀ : X ⊗ A₀ ⟶ A₀ ⊗ X) (β₁ : X ⊗ A₁ ⟶ A₁ ⊗ X) (βM : X ⊗ M ⟶ M ⊗ X)
    (hβ : X ◁ μ ≫ βM = (α_ _ _ _).inv ≫ β₀ ▷ A₁ ≫ (α_ _ _ _).hom ≫ A₀ ◁ β₁ ≫ (α_ _ _ _).inv ≫
      μ ▷ X) (φ : X ⊗ B ⟶ B ⊗ Y) :
    X ◁ ((α_ A₀ A₁ B).inv ≫ μ ▷ B) ≫ (α_ X M B).inv ≫ βM ▷ B ≫ (α_ M X B).hom ≫ M ◁ φ ≫
      (α_ M B Y).inv ≫ (δ ▷ B ≫ (α_ A₀ A₁ B).hom) ▷ Y =
    (α_ X A₀ (A₁ ⊗ B)).inv ≫ β₀ ▷ (A₁ ⊗ B) ≫ (α_ A₀ X (A₁ ⊗ B)).hom ≫
      A₀ ◁ ((α_ X A₁ B).inv ≫ β₁ ▷ B ≫ (α_ A₁ X B).hom ≫ A₁ ◁ φ ≫ (α_ A₁ B Y).inv) ≫
      (α_ A₀ (A₁ ⊗ B) Y).inv := by
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ μ ≫ βM) ▷ B ⊗≫ M ◁ φ ⊗≫ δ ▷ B ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ β₀ ▷ A₁ ▷ B ⊗≫ A₀ ◁ β₁ ▷ B ⊗≫ (μ ▷ (X ⊗ B) ≫ M ◁ φ) ⊗≫ δ ▷ B ▷ Y ⊗≫ 𝟙 _ := by
      rw [hβ]; monoidal
    _ = 𝟙 _ ⊗≫ β₀ ▷ A₁ ▷ B ⊗≫ A₀ ◁ β₁ ▷ B ⊗≫ (A₀ ⊗ A₁) ◁ φ ⊗≫ (μ ≫ δ) ▷ B ▷ Y ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hμδ]; monoidal

private theorem cofaceInner_cofaceZero_aux {A₀ B B' : D} (β₀ : X ⊗ A₀ ⟶ A₀ ⊗ X) (c : B ⟶ B')
    (c' : B' ⟶ B) (φ : X ⊗ B' ⟶ B' ⊗ Y) :
    X ◁ A₀ ◁ c ≫ (α_ X A₀ B').inv ≫ β₀ ▷ B' ≫ (α_ A₀ X B').hom ≫ A₀ ◁ φ ≫ (α_ A₀ B' Y).inv ≫
      (A₀ ◁ c') ▷ Y =
    (α_ X A₀ B).inv ≫ β₀ ▷ B ≫ (α_ A₀ X B).hom ≫ A₀ ◁ (X ◁ c ≫ φ ≫ c' ▷ Y) ≫
      (α_ A₀ B Y).inv := by
  calc
    _ = 𝟙 _ ⊗≫ ((X ⊗ A₀) ◁ c ≫ β₀ ▷ B') ⊗≫ A₀ ◁ φ ⊗≫ A₀ ◁ c' ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

private theorem cofaceLast_cofaceZero_aux {A₀ B L S : D} (β₀ : X ⊗ A₀ ⟶ A₀ ⊗ X) (βL : Y ⊗ L ⟶ L ⊗ Y)
    (s : B ⊗ L ⟶ S) (s' : S ⟶ B ⊗ L) (φ : X ⊗ B ⟶ B ⊗ Y) :
    X ◁ (A₀ ◁ s' ≫ (α_ A₀ B L).inv) ≫ (α_ X (A₀ ⊗ B) L).inv ≫
      ((α_ X A₀ B).inv ≫ β₀ ▷ B ≫ (α_ A₀ X B).hom ≫ A₀ ◁ φ ≫ (α_ A₀ B Y).inv) ▷ L ≫
      (α_ (A₀ ⊗ B) Y L).hom ≫ (A₀ ⊗ B) ◁ βL ≫ (α_ (A₀ ⊗ B) L Y).inv ≫
      ((α_ A₀ B L).hom ≫ A₀ ◁ s) ▷ Y =
    (α_ X A₀ S).inv ≫ β₀ ▷ S ≫ (α_ A₀ X S).hom ≫
      A₀ ◁ (X ◁ s' ≫ (α_ X B L).inv ≫ φ ▷ L ≫ (α_ B Y L).hom ≫ B ◁ βL ≫ (α_ B L Y).inv ≫
        s ▷ Y) ≫ (α_ A₀ S Y).inv := by
  calc
    _ = 𝟙 _ ⊗≫ ((X ⊗ A₀) ◁ s' ≫ β₀ ▷ (B ⊗ L)) ⊗≫ A₀ ◁ φ ▷ L ⊗≫ A₀ ◁ B ◁ βL ⊗≫
          A₀ ◁ s ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

private theorem cofaceLast_cofaceInner_aux {V Z L : D} (s : Z ⟶ V ⊗ L) (c : V ⟶ B) (c' : B ⟶ V)
    (s' : V ⊗ L ⟶ Z) (φ : X ⊗ B ⟶ B ⊗ Y) (β : Y ⊗ L ⟶ L ⊗ Y) :
    X ◁ s ≫ (α_ X V L).inv ≫ (X ◁ c ≫ φ ≫ c' ▷ Y) ▷ L ≫ (α_ V Y L).hom ≫ V ◁ β ≫
        (α_ V L Y).inv ≫ s' ▷ Y =
      X ◁ (s ≫ c ▷ L) ≫ (α_ X B L).inv ≫ φ ▷ L ≫ (α_ B Y L).hom ≫ B ◁ β ≫
        (α_ B L Y).inv ≫ (c' ▷ L ≫ s') ▷ Y := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ s ⊗≫ X ◁ c ▷ L ⊗≫ φ ▷ L ⊗≫ (c' ▷ (Y ⊗ L) ≫ V ◁ β) ⊗≫ s' ▷ Y ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem cofaceLast_cofaceLast_aux {W V Z A₁ A₂ M : D} (s₁ : Z ⟶ V ⊗ A₂) (s₀ : V ⟶ W ⊗ A₁)
    (s₀' : W ⊗ A₁ ⟶ V) (s₁' : V ⊗ A₂ ⟶ Z) (φ : X ⊗ W ⟶ W ⊗ Y) (β₁ : Y ⊗ A₁ ⟶ A₁ ⊗ Y)
    (β₂ : Y ⊗ A₂ ⟶ A₂ ⊗ Y) (βM : Y ⊗ M ⟶ M ⊗ Y) (μ : A₁ ⊗ A₂ ⟶ M) (δ : M ⟶ A₁ ⊗ A₂)
    (hμδ : μ ≫ δ = 𝟙 _)
    (hβ : Y ◁ μ ≫ βM = (α_ _ _ _).inv ≫ β₁ ▷ A₂ ≫ (α_ _ _ _).hom ≫ A₁ ◁ β₂ ≫ (α_ _ _ _).inv ≫
      μ ▷ Y) :
    X ◁ s₁ ≫ (α_ X V A₂).inv ≫
        (X ◁ s₀ ≫ (α_ X W A₁).inv ≫ φ ▷ A₁ ≫ (α_ W Y A₁).hom ≫ W ◁ β₁ ≫ (α_ W A₁ Y).inv ≫
          s₀' ▷ Y) ▷ A₂ ≫ (α_ V Y A₂).hom ≫ V ◁ β₂ ≫ (α_ V A₂ Y).inv ≫ s₁' ▷ Y =
      X ◁ (s₁ ≫ s₀ ▷ A₂ ≫ (α_ W A₁ A₂).hom ≫ W ◁ μ) ≫ (α_ X W M).inv ≫ φ ▷ M ≫
        (α_ W Y M).hom ≫ W ◁ βM ≫ (α_ W M Y).inv ≫
        (W ◁ δ ≫ (α_ W A₁ A₂).inv ≫ s₀' ▷ A₂ ≫ s₁') ▷ Y := by
  have hβ' : (α_ _ _ _).inv ≫ β₁ ▷ A₂ ≫ (α_ _ _ _).hom ≫ A₁ ◁ β₂ ≫ (α_ _ _ _).inv =
      Y ◁ μ ≫ βM ≫ δ ▷ Y := by
    rw [reassoc_of% hβ, ← comp_whiskerRight, hμδ, id_whiskerRight, Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ s₁ ⊗≫ X ◁ s₀ ▷ A₂ ⊗≫ φ ▷ A₁ ▷ A₂ ⊗≫ W ◁ β₁ ▷ A₂ ⊗≫
          (s₀' ▷ (Y ⊗ A₂) ≫ V ◁ β₂) ⊗≫ s₁' ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ s₁ ⊗≫ X ◁ s₀ ▷ A₂ ⊗≫ φ ▷ (A₁ ⊗ A₂) ⊗≫
          W ◁ ((α_ _ _ _).inv ≫ β₁ ▷ A₂ ≫ (α_ _ _ _).hom ≫ A₁ ◁ β₂ ≫ (α_ _ _ _).inv) ⊗≫
          s₀' ▷ A₂ ▷ Y ⊗≫ s₁' ▷ Y ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ s₁ ⊗≫ X ◁ s₀ ▷ A₂ ⊗≫ (φ ▷ (A₁ ⊗ A₂) ≫ (W ⊗ Y) ◁ μ) ⊗≫ W ◁ βM ⊗≫
          W ◁ δ ▷ Y ⊗≫ s₀' ▷ A₂ ▷ Y ⊗≫ s₁' ▷ Y ⊗≫ 𝟙 _ := by
      rw [hβ']; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem conj_app_eq {J : Type*} [Category J] {G : J ⥤ D} {X Y : D}
    (f : G ⋙ tensorLeft X ⟶ G ⋙ tensorRight Y) {y₁ y₂ : J} (θ : y₁ ⟶ y₂) {Z : D}
    (e₁ : G.obj y₁ ≅ Z) (e₂ : G.obj y₂ ≅ Z) (h : e₁.hom = G.map θ ≫ e₂.hom) :
    X ◁ e₁.inv ≫ f.app y₁ ≫ e₁.hom ▷ Y = X ◁ e₂.inv ≫ f.app y₂ ≫ e₂.hom ▷ Y := by
  have h' : e₁.inv ≫ G.map θ = e₂.inv := by rw [Iso.inv_comp_eq, Iso.eq_comp_inv, h]
  have hf := f.naturality θ
  dsimp at hf
  rw [h, comp_whiskerRight, ← reassoc_of% hf, ← MonoidalCategory.whiskerLeft_comp_assoc, h']

variable {F} in
private theorem conj_last_app_eq {J : Type*} [Category J] {G : J ⥤ D} {X : D}
    {Y : F.RelativeCenter} (f : G ⋙ tensorLeft X ⟶ G ⋙ tensorRight Y.obj) {y₁ y₂ : J}
    (θ : y₁ ⟶ y₂) {u₁ u₂ : C} (ℓ : u₁ ⟶ u₂) {Z : D} (e₁ : G.obj y₁ ⊗ F.obj u₁ ≅ Z)
    (e₂ : G.obj y₂ ⊗ F.obj u₂ ≅ Z) (h : e₁.hom = (G.map θ ⊗ₘ F.map ℓ) ≫ e₂.hom) :
    X ◁ e₁.inv ≫ (α_ _ _ _).inv ≫ f.app y₁ ▷ F.obj u₁ ≫ (α_ _ _ _).hom ≫
        G.obj y₁ ◁ (Y.halfBraiding.β u₁).hom ≫ (α_ _ _ _).inv ≫ e₁.hom ▷ Y.obj =
      X ◁ e₂.inv ≫ (α_ _ _ _).inv ≫ f.app y₂ ▷ F.obj u₂ ≫ (α_ _ _ _).hom ≫
        G.obj y₂ ◁ (Y.halfBraiding.β u₂).hom ≫ (α_ _ _ _).inv ≫ e₂.hom ▷ Y.obj := by
  have h' : e₁.inv ≫ (G.map θ ⊗ₘ F.map ℓ) = e₂.inv := by rw [Iso.inv_comp_eq, Iso.eq_comp_inv, h]
  have hf := f.naturality θ
  dsimp at hf
  rw [h, comp_whiskerRight, ← cofaceLast_naturality_aux_assoc _ _ _ _ _ _
    (Y.halfBraiding.naturality ℓ) hf, ← MonoidalCategory.whiskerLeft_comp_assoc, h']

end Coherence

/-- The Davydov–Yetter `n`-cochains of a monoidal functor `F` with coefficients `X` and `Y` in its
relative centre: the natural transformations `X ⊗ Tₙ(F)(-) ⟶ Tₙ(F)(-) ⊗ Y` between functors
`(Fin n → C) ⥤ D`, where `Tₙ(F) = F.tensorPow n`. -/
abbrev DavydovYetterCochain (X Y : F.RelativeCenter) (n : ℕ) :=
  F.tensorPow n ⋙ tensorLeft X.obj ⟶ F.tensorPow n ⋙ tensorRight Y.obj

namespace DavydovYetterCochain

variable {F} {X Y : F.RelativeCenter}

/-- The coface of index `0`: at `(X₀, …, Xₙ)`, move `X` past `F X₀` with the half-braiding of `X`,
then apply the cochain at `(X₁, …, Xₙ)`. -/
def cofaceZero {n : ℕ} (f : F.DavydovYetterCochain X Y n) :
    F.DavydovYetterCochain X Y (n + 1) where
  app x := (α_ X.obj (F.obj (x 0)) _).inv ≫ (X.halfBraiding.β (x 0)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      F.obj (x 0) ◁ f.app (fun j ↦ x j.succ) ≫ (α_ _ _ _).inv
  naturality {x x'} g := by
    have h := f.naturality (fun j ↦ g j.succ)
    dsimp at h ⊢
    simp only [Category.assoc]
    exact cofaceZero_naturality_aux _ _ _ _ _ _ (X.halfBraiding.naturality (g 0)) h

/-- The inner coface of index `a + 1`, for `a : Fin n`: apply the cochain at the tuple whose
entries `a` and `a + 1` are tensored together, identified with `T_{n+1}(F)` through the tensorator
of `F` (`CategoryTheory.Functor.tensorPowContractNthIso`). -/
def cofaceInner {n : ℕ} (a : Fin n) (f : F.DavydovYetterCochain X Y n) :
    F.DavydovYetterCochain X Y (n + 1) where
  app x := X.obj ◁ (F.tensorPowContractNthIso a).inv.app x ≫ f.app ((piContractNth C a).obj x) ≫
      (F.tensorPowContractNthIso a).hom.app x ▷ Y.obj
  naturality {x x'} g := by
    have h := f.naturality ((piContractNth C a).map g)
    have hinv := (F.tensorPowContractNthIso a).inv.naturality g
    have hhom := (F.tensorPowContractNthIso a).hom.naturality g
    dsimp at h hinv hhom ⊢
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hinv, MonoidalCategory.whiskerLeft_comp_assoc,
      reassoc_of% h, Category.assoc, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, hhom]

/-- The coface of index `n + 1`: at `(X₀, …, Xₙ)`, apply the cochain at `(X₀, …, X_{n-1})`, then
move `Y` past `F Xₙ` with the half-braiding of `Y`. The last factor `F Xₙ` is split off by
`CategoryTheory.Functor.tensorPowSuccIso`. -/
def cofaceLast {n : ℕ} (f : F.DavydovYetterCochain X Y n) :
    F.DavydovYetterCochain X Y (n + 1) where
  app x := X.obj ◁ (F.tensorPowSuccIso n).inv.app x ≫ (α_ _ _ _).inv ≫
      f.app (fun j ↦ x j.castSucc) ▷ F.obj (x (Fin.last n)) ≫ (α_ _ _ _).hom ≫
      _ ◁ (Y.halfBraiding.β (x (Fin.last n))).hom ≫ (α_ _ _ _).inv ≫
      (F.tensorPowSuccIso n).hom.app x ▷ Y.obj
  naturality {x x'} g := by
    have h := f.naturality (fun j ↦ g j.castSucc)
    have he := (F.tensorPowSuccIso n).hom.naturality g
    dsimp at h he ⊢
    rw [← cancel_epi (X.obj ◁ (F.tensorPowSuccIso n).hom.app x),
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← he, MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [Category.assoc, ← comp_whiskerRight, ← he]
    simp only [← Iso.app_hom, ← Iso.app_inv, MonoidalCategory.whiskerLeft_hom_inv_assoc,
      comp_whiskerRight]
    exact cofaceLast_naturality_aux_assoc _ _ _ _ _ _ (Y.halfBraiding.naturality _) h _

@[simp]
theorem cofaceZero_app {n : ℕ} (f : F.DavydovYetterCochain X Y n)
    (x : Fin (n + 1) → C) :
    (cofaceZero f).app x =
      (α_ X.obj (F.obj (x 0)) _).inv ≫ (X.halfBraiding.β (x 0)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        F.obj (x 0) ◁ f.app (fun j ↦ x j.succ) ≫ (α_ _ _ _).inv :=
  (rfl)

@[simp]
theorem cofaceInner_app {n : ℕ} (a : Fin n) (f : F.DavydovYetterCochain X Y n)
    (x : Fin (n + 1) → C) :
    (cofaceInner a f).app x =
      X.obj ◁ (F.tensorPowContractNthIso a).inv.app x ≫ f.app ((piContractNth C a).obj x) ≫
        (F.tensorPowContractNthIso a).hom.app x ▷ Y.obj :=
  (rfl)

@[simp]
theorem cofaceLast_app {n : ℕ} (f : F.DavydovYetterCochain X Y n)
    (x : Fin (n + 1) → C) :
    (cofaceLast f).app x =
      X.obj ◁ (F.tensorPowSuccIso n).inv.app x ≫ (α_ _ _ _).inv ≫
        f.app (fun j ↦ x j.castSucc) ▷ F.obj (x (Fin.last n)) ≫ (α_ _ _ _).hom ≫
        _ ◁ (Y.halfBraiding.β (x (Fin.last n))).hom ≫ (α_ _ _ _).inv ≫
        (F.tensorPowSuccIso n).hom.app x ▷ Y.obj :=
  (rfl)

/-- The cosimplicial identity `d¹ d⁰ = d⁰ d⁰`, from the monoidality of the half-braiding of `X`. -/
theorem cofaceInner_zero_cofaceZero {n : ℕ} (f : F.DavydovYetterCochain X Y n) :
    cofaceInner 0 (cofaceZero f) = cofaceZero (cofaceZero f) := by
  ext x
  simp only [cofaceInner_app, cofaceZero_app,
    tensorPowContractNthIso_zero_inv_app, tensorPowContractNthIso_zero_hom_app, Category.assoc]
  exact cofaceZero_cofaceZero_aux _ _ (Functor.Monoidal.μ_δ _ _ _) _ _ _
    (X.halfBraiding.monoidal _ _) _

/-- The cosimplicial identity `dᵃ⁺² d⁰ = d⁰ dᵃ⁺¹`. -/
theorem cofaceInner_succ_cofaceZero {n : ℕ} (a : Fin n)
    (f : F.DavydovYetterCochain X Y n) :
    cofaceInner a.succ (cofaceZero f) = cofaceZero (cofaceInner a f) := by
  cases n with
  | zero => exact a.elim0
  | succ m => ?_
  ext x
  simp only [cofaceInner_app, cofaceZero_app,
    tensorPowContractNthIso_succ_inv_app, tensorPowContractNthIso_succ_hom_app, Category.assoc]
  exact cofaceInner_cofaceZero_aux _ _ _ _

/-- The cosimplicial identity `dⁿ⁺² d⁰ = d⁰ dⁿ⁺¹`: the two half-braidings act on opposite
ends. -/
theorem cofaceLast_cofaceZero {n : ℕ} (f : F.DavydovYetterCochain X Y n) :
    cofaceLast (cofaceZero f) = cofaceZero (cofaceLast f) := by
  ext x
  simp only [cofaceLast_app, cofaceZero_app]
  exact cofaceLast_cofaceZero_aux _ _ _ _ _

/-- The cosimplicial identity `dᵇ⁺² dᵃ⁺¹ = dᵃ⁺¹ dᵇ⁺¹` for `a ≤ b`, from the associativity of the
tensorator of `F` when `a = b`. -/
theorem cofaceInner_succ_cofaceInner {n : ℕ} (a b : Fin n) (h : a ≤ b)
    (f : F.DavydovYetterCochain X Y n) :
    cofaceInner b.succ (cofaceInner a f) = cofaceInner a.castSucc (cofaceInner b f) := by
  ext x
  have := conj_app_eq f (piContractNthContractNthHom a b h x)
    ((F.tensorPowContractNthIso a).app ((piContractNth C b.succ).obj x) ≪≫
      (F.tensorPowContractNthIso b.succ).app x)
    ((F.tensorPowContractNthIso b).app ((piContractNth C a.castSucc).obj x) ≪≫
      (F.tensorPowContractNthIso a.castSucc).app x)
    (by simpa using F.tensorPowContractNthIso_hom_app_comp_hom_app_succ a b h x)
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.app_inv, Iso.app_hom,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] at this
  simpa only [cofaceInner_app, Category.assoc] using this

/-- The cosimplicial identity `dⁿ⁺² dᵃ⁺¹ = dᵃ⁺¹ dⁿ⁺¹`. -/
theorem cofaceLast_cofaceInner {n : ℕ} (a : Fin n)
    (f : F.DavydovYetterCochain X Y n) :
    cofaceLast (cofaceInner a f) = cofaceInner a.castSucc (cofaceLast f) := by
  ext x
  have := conj_last_app_eq f (piContractNthInitHom a x) (piContractNthLastHom a x)
    (whiskerRightIso ((F.tensorPowContractNthIso a).app (fun j ↦ x j.castSucc))
      (F.obj (x (Fin.last (n + 1)))) ≪≫ (F.tensorPowSuccIso (n + 1)).app x)
    ((F.tensorPowSuccIso n).app ((piContractNth C a.castSucc).obj x) ≪≫
      (F.tensorPowContractNthIso a.castSucc).app x)
    (by simpa using
      F.tensorPowContractNthIso_hom_app_whiskerRight_comp_tensorPowSuccIso_hom_app a x)
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.app_inv, Iso.app_hom, whiskerRightIso_inv,
    whiskerRightIso_hom, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc] at this
  simp only [cofaceLast_app, cofaceInner_app]
  refine (cofaceLast_cofaceInner_aux _ _ _ _ _ _).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  exact this

/-- The cosimplicial identity `dⁿ⁺² dⁿ⁺¹ = dⁿ⁺¹ dⁿ⁺¹`, from the monoidality of the half-braiding
of `Y`. -/
theorem cofaceLast_cofaceLast {n : ℕ} (f : F.DavydovYetterCochain X Y n) :
    cofaceLast (cofaceLast f) = cofaceInner (Fin.last n) (cofaceLast f) := by
  ext x
  have := conj_last_app_eq f (piContractNthLastInitHom n x) (piContractNthLastLastHom n x)
    ((F.tensorPowSuccIso n).app ((piContractNth C (Fin.last n)).obj x) ≪≫
      (F.tensorPowContractNthIso (Fin.last n)).app x)
    (whiskerLeftIso _ (Functor.Monoidal.μIso F _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((F.tensorPowSuccIso n).app (fun j ↦ x j.castSucc)) _ ≪≫
      (F.tensorPowSuccIso (n + 1)).app x)
    (by simpa using F.tensorPowSuccIso_hom_app_comp_tensorPowContractNthIso_last_hom_app n x)
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.app_inv, Iso.app_hom, whiskerRightIso_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] at this
  simp only [cofaceLast_app, cofaceInner_app]
  refine (cofaceLast_cofaceLast_aux _ _ _ _ _ _ _ _ _ _ (Functor.Monoidal.μ_δ _ _ _)
    (Y.halfBraiding.monoidal _ _)).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  exact this.symm

/-- The coface maps of the Davydov–Yetter complex: `coface 0` is `cofaceZero`, `coface (a + 1)` is
`cofaceInner a` for `a : Fin n`, and `coface (n + 1)` is `cofaceLast`. -/
def coface {n : ℕ} (i : Fin (n + 2)) (f : F.DavydovYetterCochain X Y n) :
    F.DavydovYetterCochain X Y (n + 1) :=
  Fin.cases (cofaceZero f)
    (fun j ↦ Fin.lastCases (cofaceLast f) (fun a ↦ cofaceInner a f) j) i

@[simp]
theorem coface_zero {n : ℕ} (f : F.DavydovYetterCochain X Y n) :
    coface 0 f = cofaceZero f :=
  (rfl)

@[simp]
theorem coface_castSucc_succ {n : ℕ} (a : Fin n) (f : F.DavydovYetterCochain X Y n) :
    coface a.castSucc.succ f = cofaceInner a f := by
  simp only [coface, Fin.cases_succ, Fin.lastCases_castSucc]

@[simp]
theorem coface_last {n : ℕ} (f : F.DavydovYetterCochain X Y n) :
    coface (Fin.last (n + 1)) f = cofaceLast f := by
  rw [← Fin.succ_last]
  simp only [coface, Fin.cases_succ, Fin.lastCases_last]

/-- The first cosimplicial identity for the Davydov–Yetter cofaces. -/
theorem coface_succ_coface {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j)
    (f : F.DavydovYetterCochain X Y n) :
    coface j.succ (coface i f) = coface i.castSucc (coface j f) := by
  cases i using Fin.cases with
  | zero =>
    rw [show (0 : Fin (n + 2)).castSucc = 0 from rfl, coface_zero,
      coface_zero]
    cases j using Fin.cases with
    | zero =>
      rw [show (0 : Fin (n + 2)).succ = (0 : Fin (n + 1)).castSucc.succ from rfl,
        coface_castSucc_succ, coface_zero]
      exact cofaceInner_zero_cofaceZero f
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, Fin.succ_last, coface_last, coface_last]
        exact cofaceLast_cofaceZero f
      | cast b =>
        rw [show b.castSucc.succ.succ = b.succ.castSucc.succ from rfl,
          coface_castSucc_succ, coface_castSucc_succ]
        exact cofaceInner_succ_cofaceZero b f
  | succ i =>
    cases j using Fin.cases with
    | zero => exact absurd h (by simp)
    | succ j =>
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last =>
          rw [show (Fin.last n).succ.castSucc = (Fin.last n).castSucc.succ from rfl,
            Fin.succ_last, Fin.succ_last, coface_last, coface_last,
            coface_castSucc_succ]
          exact cofaceLast_cofaceLast f
        | cast b => exact absurd h (by simp [Fin.le_def])
      | cast a =>
        rw [show a.castSucc.succ.castSucc = a.castSucc.castSucc.succ from rfl,
          coface_castSucc_succ, coface_castSucc_succ]
        cases j using Fin.lastCases with
        | last =>
          rw [Fin.succ_last, Fin.succ_last, coface_last, coface_last]
          exact cofaceLast_cofaceInner a f
        | cast b =>
          rw [show b.castSucc.succ.succ = b.succ.castSucc.succ from rfl,
            coface_castSucc_succ, coface_castSucc_succ]
          exact cofaceInner_succ_cofaceInner a b
            (Fin.castSucc_le_castSucc_iff.mp (Fin.succ_le_succ_iff.mp h)) f

section Linear

variable [Preadditive D] [MonoidalPreadditive D]

theorem coface_add {n : ℕ} (i : Fin (n + 2)) (f g : F.DavydovYetterCochain X Y n) :
    coface i (f + g) = coface i f + coface i g := by
  cases i using Fin.cases with
  | zero => ext x; simp
  | succ j =>
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last]
      ext x
      simp
    | cast a => ext x; simp

variable {R : Type*} [Semiring R] [CategoryTheory.Linear R D] [MonoidalLinear R D]

theorem coface_smul {n : ℕ} (i : Fin (n + 2)) (r : R) (f : F.DavydovYetterCochain X Y n) :
    coface i (r • f) = r • coface i f := by
  cases i using Fin.cases with
  | zero => ext x; simp
  | succ j =>
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last]
      ext x
      simp
    | cast a => ext x; simp

variable (R) in
/-- The coface maps of the Davydov–Yetter complex, as `R`-linear maps. -/
def cofaceLinearMap {n : ℕ} (i : Fin (n + 2)) :
    F.DavydovYetterCochain X Y n →ₗ[R] F.DavydovYetterCochain X Y (n + 1) where
  toFun := coface i
  map_add' := coface_add i
  map_smul' := coface_smul i

@[simp]
theorem cofaceLinearMap_apply {n : ℕ} (i : Fin (n + 2)) (f : F.DavydovYetterCochain X Y n) :
    cofaceLinearMap R i f = coface i f :=
  (rfl)

end Linear

end DavydovYetterCochain

section Complex

open DavydovYetterCochain

variable [Preadditive D] [MonoidalPreadditive D] (R : Type*) [Ring R] [CategoryTheory.Linear R D]
  [MonoidalLinear R D] (X Y : F.RelativeCenter)

/-- The Davydov–Yetter complex `C_DY(F; X, Y)` of a monoidal functor `F` with coefficients `X`
and `Y` in the relative centre: in degree `n` it is the `R`-module of Davydov–Yetter `n`-cochains,
and its differential is the alternating sum `∑ᵢ (-1)ⁱ dⁱ` of the coface maps. -/
@[expose] noncomputable def davydovYetterComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (F.DavydovYetterCochain X Y n))
    (fun n ↦ ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ModuleCat.ofHom (cofaceLinearMap R i))
    (AlgebraicTopology.AlternatingCofaceMapComplex.sum_zsmul_comp_sum_zsmul_eq_zero _
      fun _ _ _ h ↦ by
        ext f : 2
        exact coface_succ_coface h f)

@[simp]
theorem davydovYetterComplex_X (n : ℕ) :
    (F.davydovYetterComplex R X Y).X n = ModuleCat.of R (F.DavydovYetterCochain X Y n) :=
  (rfl)

/-- The differential of the Davydov–Yetter complex, evaluated at a cochain, is the alternating sum
of its images under the coface maps. -/
theorem davydovYetterComplex_d_hom_apply (n : ℕ) (f : F.DavydovYetterCochain X Y n) :
    ((F.davydovYetterComplex R X Y).d n (n + 1)).hom f =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • coface i f := by
  have hd : (F.davydovYetterComplex R X Y).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ModuleCat.ofHom (cofaceLinearMap R i) :=
    CochainComplex.of_d (fun n ↦ ModuleCat.of R (F.DavydovYetterCochain X Y n))
      (fun n ↦ ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ModuleCat.ofHom (cofaceLinearMap R i)) n
  -- The same alternating sum, with the morphisms typed by their `ModuleCat.of` objects rather than
  -- by the complex, where `LinearMap.sum_apply` applies.
  have hK : (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      ModuleCat.ofHom (cofaceLinearMap R i (X := X) (Y := Y))).hom f =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • coface i f := by
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
      ModuleCat.hom_ofHom, cofaceLinearMap_apply]
  rw [hd]
  exact hK

end Complex

end CategoryTheory.Functor
