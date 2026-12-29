/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Coherent balances of bifunctors

The three-variable natural family and its tensor and unit equations follow ENO,
Fusion categories and homotopy theory, Definition 3.1, printed pp. 220–221,
and Douglas, Schommer-Pries and Snyder, The balanced tensor product of module
categories, Definitions 3.1–3.2, author manuscript p. 15. Separate additivity,
linearity and finite-colimit preservation are additional properties of the bifunctor,
not assumptions for the coherence diagrams.

Integration aided by Muse Spark and Codex.
-/

public section
noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

variable (C : Type*) [Category C] [MonoidalCategory C]
  {M N P : Type*} [Category M] [Category N] [Category P]
  [MonoidalRightAction C M] [MonoidalLeftAction C N]

/-- A natural balance with the DSPS tensor and unit laws, on a given bifunctor. -/
structure BifunctorBalance (B : M ⥤ N ⥤ P) where
  /-- Move the acting object from the first variable to the second. -/
  iso (m : M) (c : C) (n : N) : (B.obj (m ⊙ᵣ c)).obj n ≅ (B.obj m).obj (c ⊙ₗ n)
  /-- Naturality in the right-module object. -/
  naturality_first {m m' : M} (f : m ⟶ m') (c : C) (n : N) :
    (B.map (f ⊵ᵣ c)).app n ≫ (iso m' c n).hom =
      (iso m c n).hom ≫ (B.map f).app (c ⊙ₗ n)
  /-- Naturality in the acting object, with the same action on both sides. -/
  naturality_middle (m : M) {c c' : C} (f : c ⟶ c') (n : N) :
    (B.map (m ⊴ᵣ f)).app n ≫ (iso m c' n).hom =
      (iso m c n).hom ≫ (B.obj m).map (f ⊵ₗ n)
  /-- Naturality in the left-module object. -/
  naturality_last (m : M) (c : C) {n n' : N} (f : n ⟶ n') :
    (B.obj (m ⊙ᵣ c)).map f ≫ (iso m c n').hom =
      (iso m c n).hom ≫ (B.obj m).map (c ⊴ₗ f)
  /-- The balance of a tensor product moves the second actor and then the first. -/
  tensor (m : M) (c d : C) (n : N) :
    (B.map (αᵣ m c d).hom).app n ≫ (iso (m ⊙ᵣ c) d n).hom ≫
        (iso m c (d ⊙ₗ n)).hom =
      (iso m (c ⊗ d) n).hom ≫ (B.obj m).map (αₗ c d n).hom
  /-- The balance at the unit agrees with the native action unitors. -/
  unit (m : M) (n : N) :
    (iso m (𝟙_ C) n).hom ≫ (B.obj m).map (λₗ n).hom =
      (B.map (ρᵣ m).hom).app n

attribute [reassoc] BifunctorBalance.naturality_first BifunctorBalance.naturality_middle
  BifunctorBalance.naturality_last BifunctorBalance.tensor

/-- An isomorphism of bifunctors that preserves their given balances. -/
structure BalancedIso {B B' : M ⥤ N ⥤ P}
    (b : BifunctorBalance C B) (b' : BifunctorBalance C B') where
  /-- The underlying natural isomorphism in both variables. -/
  iso : B ≅ B'
  /-- The square expressing preservation of the balance. -/
  balance (m : M) (c : C) (n : N) :
    (b.iso m c n).hom ≫ (iso.hom.app m).app (c ⊙ₗ n) =
      (iso.hom.app (m ⊙ᵣ c)).app n ≫ (b'.iso m c n).hom

namespace BifunctorBalance

variable {C} {B : M ⥤ N ⥤ P} (b : BifunctorBalance C B)

open Functor.LaxLeftLinear

/-- Precomposing the second variable by a native left-linear functor preserves its complete
balance. This supplies the induced left middle-multiplication balance. -/
@[expose] def precomposeLeft (L : N ⥤ N) [L.LeftLinear C] :
    BifunctorBalance C (B ⋙ (Functor.whiskeringLeft N N P).obj L) where
  iso m c n := b.iso m c (L.obj n) ≪≫ (B.obj m).mapIso (Functor.LeftLinear.μₗIso L c n)
  naturality_first {m m'} f c n := by
    simp only [Iso.trans_hom, Category.assoc]
    change (B.map (f ⊵ᵣ c)).app (L.obj n) ≫ (b.iso m' c (L.obj n)).hom ≫
        (B.obj m').map (μₗ L c n) = (b.iso m c (L.obj n)).hom ≫
        (B.obj m).map (μₗ L c n) ≫ (B.map f).app (L.obj (c ⊙ₗ n))
    rw [b.naturality_first_assoc, ← (B.map f).naturality]
  naturality_middle m {c c'} f n := by
    simp only [Iso.trans_hom, Category.assoc]
    change (B.map (m ⊴ᵣ f)).app (L.obj n) ≫ (b.iso m c' (L.obj n)).hom ≫
        (B.obj m).map (μₗ L c' n) = (b.iso m c (L.obj n)).hom ≫
        (B.obj m).map (μₗ L c n) ≫ (B.obj m).map (L.map (f ⊵ₗ n))
    rw [b.naturality_middle_assoc]
    simp only [← Functor.map_comp, μₗ_naturality_left]
  naturality_last m c {n n'} f := by
    simp only [Iso.trans_hom, Category.assoc]
    change (B.obj (m ⊙ᵣ c)).map (L.map f) ≫ (b.iso m c (L.obj n')).hom ≫
        (B.obj m).map (μₗ L c n') = (b.iso m c (L.obj n)).hom ≫
        (B.obj m).map (μₗ L c n) ≫ (B.obj m).map (L.map (c ⊴ₗ f))
    rw [b.naturality_last_assoc]
    simp only [← Functor.map_comp, μₗ_naturality_right]
  tensor m c d n := by
    simp only [Iso.trans_hom, Category.assoc]
    change (B.map (αᵣ m c d).hom).app (L.obj n) ≫
        (b.iso (m ⊙ᵣ c) d (L.obj n)).hom ≫ (B.obj (m ⊙ᵣ c)).map (μₗ L d n) ≫
        (b.iso m c (L.obj (d ⊙ₗ n))).hom ≫ (B.obj m).map (μₗ L c (d ⊙ₗ n)) =
      (b.iso m (c ⊗ d) (L.obj n)).hom ≫ (B.obj m).map (μₗ L (c ⊗ d) n) ≫
        (B.obj m).map (L.map (αₗ c d n).hom)
    rw [b.naturality_last_assoc, b.tensor_assoc]
    simp only [← Functor.map_comp, ← μₗ_associativity]
  unit m n := by
    simp only [Iso.trans_hom, Category.assoc]
    change (b.iso m (𝟙_ C) (L.obj n)).hom ≫ (B.obj m).map (μₗ L (𝟙_ C) n) ≫
        (B.obj m).map (L.map (λₗ n).hom) = (B.map (ρᵣ m).hom).app (L.obj n)
    rw [← Functor.map_comp, ← μₗ_unitality, b.unit]

/-- Postcomposition preserves the full balance, its tensor law and its unit law. -/
@[expose] def postcompose {Q : Type*} [Category Q] (F : P ⥤ Q) :
    BifunctorBalance C (B ⋙ (Functor.whiskeringRight N P Q).obj F) where
  iso m c n := F.mapIso (b.iso m c n)
  naturality_first {m m'} f c n := by
    change F.map ((B.map (f ⊵ᵣ c)).app n) ≫ F.map (b.iso m' c n).hom =
      F.map (b.iso m c n).hom ≫ F.map ((B.map f).app (c ⊙ₗ n))
    simp only [← Functor.map_comp, b.naturality_first]
  naturality_middle m {c c'} f n := by
    change F.map ((B.map (m ⊴ᵣ f)).app n) ≫ F.map (b.iso m c' n).hom =
      F.map (b.iso m c n).hom ≫ F.map ((B.obj m).map (f ⊵ₗ n))
    simp only [← Functor.map_comp, b.naturality_middle]
  naturality_last m c {n n'} f := by
    change F.map ((B.obj (m ⊙ᵣ c)).map f) ≫ F.map (b.iso m c n').hom =
      F.map (b.iso m c n).hom ≫ F.map ((B.obj m).map (c ⊴ₗ f))
    simp only [← Functor.map_comp, b.naturality_last]
  tensor m c d n := by
    change F.map ((B.map (αᵣ m c d).hom).app n) ≫
      F.map (b.iso (m ⊙ᵣ c) d n).hom ≫ F.map (b.iso m c (d ⊙ₗ n)).hom =
        F.map (b.iso m (c ⊗ d) n).hom ≫ F.map ((B.obj m).map (αₗ c d n).hom)
    simp only [← Functor.map_comp, b.tensor]
  unit m n := by
    change F.map (b.iso m (𝟙_ C) n).hom ≫ F.map ((B.obj m).map (λₗ n).hom) =
      F.map ((B.map (ρᵣ m).hom).app n)
    simp only [← Functor.map_comp, b.unit]

/-- Right multiplication, natural in the actor and both bifunctor variables. -/
@[expose] def middleRight : C ⥤ M ⥤ N ⥤ P :=
  MonoidalRightAction.curriedAction C M ⋙ (Functor.whiskeringRight M M (N ⥤ P)).obj B

/-- Left multiplication, natural in the actor and both bifunctor variables. -/
@[expose] def middleLeft : C ⥤ M ⥤ N ⥤ P :=
  MonoidalLeftAction.curriedAction C N ⋙ Functor.whiskeringLeft N N P ⋙
    (Functor.whiskeringLeft M (N ⥤ P) (N ⥤ P)).obj B

/-- The given balance is a three-variable natural isomorphism of middle multiplications. -/
@[expose] def middleIso : middleRight (C := C) (B := B) ≅ middleLeft (C := C) (B := B) :=
  NatIso.ofComponents (fun z => NatIso.ofComponents
    (fun m => NatIso.ofComponents (fun n => b.iso m z n)
      (fun f => b.naturality_last _ _ f)) (fun f => by
        ext n
        exact b.naturality_first f z n)) (fun f => by
          ext m n
          exact b.naturality_middle m f n)

/-- Conjugate the natural middle-multiplication comparison by a bifunctor isomorphism. -/
@[expose] def transportMiddleIso {B' : M ⥤ N ⥤ P} (τ : B' ≅ B) :
    middleRight (C := C) (B := B') ≅ middleLeft (C := C) (B := B') :=
  ((Functor.whiskeringLeft C (M ⥤ M) (M ⥤ N ⥤ P)).obj
      (MonoidalRightAction.curriedAction C M)).mapIso
      ((Functor.whiskeringRight M M (N ⥤ P)).mapIso τ) ≪≫
    b.middleIso ≪≫
    (((Functor.whiskeringLeft C ((N ⥤ P) ⥤ N ⥤ P) (M ⥤ N ⥤ P)).obj
      (MonoidalLeftAction.curriedAction C N ⋙ Functor.whiskeringLeft N N P)).mapIso
      ((Functor.whiskeringLeft M (N ⥤ P) (N ⥤ P)).mapIso τ)).symm

/-- Transport the entire balance along a bifunctor isomorphism. -/
@[expose] def transport {B' : M ⥤ N ⥤ P} (τ : B' ≅ B) : BifunctorBalance C B' where
  iso m c n := ((τ.app (m ⊙ᵣ c)).app n) ≪≫ b.iso m c n ≪≫
    ((τ.app m).app (c ⊙ₗ n)).symm
  naturality_first {m m'} f c n := by
    exact congrArg (fun η => η.app n) (((b.transportMiddleIso τ).hom.app c).naturality f)
  naturality_middle m {c c'} f n := by
    exact congrArg (fun η => (η.app m).app n) ((b.transportMiddleIso τ).hom.naturality f)
  naturality_last m c {n n'} f := by
    exact (((b.transportMiddleIso τ).hom.app c).app m).naturality f
  tensor m c d n := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    change (B'.map (αᵣ m c d).hom).app n ≫
        (τ.hom.app ((m ⊙ᵣ c) ⊙ᵣ d)).app n ≫ (b.iso (m ⊙ᵣ c) d n).hom ≫
        (τ.inv.app (m ⊙ᵣ c)).app (d ⊙ₗ n) ≫ (τ.hom.app (m ⊙ᵣ c)).app (d ⊙ₗ n) ≫
        (b.iso m c (d ⊙ₗ n)).hom ≫ (τ.inv.app m).app (c ⊙ₗ (d ⊙ₗ n)) =
      (τ.hom.app (m ⊙ᵣ (c ⊗ d))).app n ≫ (b.iso m (c ⊗ d) n).hom ≫
        (τ.inv.app m).app ((c ⊗ d) ⊙ₗ n) ≫ (B'.obj m).map (αₗ c d n).hom
    have h := congrArg (fun η => η.app n) (τ.hom.naturality (αᵣ m c d).hom)
    simp only [NatTrans.comp_app] at h
    have hc : (τ.inv.app (m ⊙ᵣ c)).app (d ⊙ₗ n) ≫
        (τ.hom.app (m ⊙ᵣ c)).app (d ⊙ₗ n) = 𝟙 _ :=
      ((τ.app (m ⊙ᵣ c)).app (d ⊙ₗ n)).inv_hom_id
    rw [reassoc_of% h, reassoc_of% hc, b.tensor_assoc,
      ← (τ.inv.app m).naturality]
  unit m n := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    change (τ.hom.app (m ⊙ᵣ 𝟙_ C)).app n ≫ (b.iso m (𝟙_ C) n).hom ≫
        (τ.inv.app m).app (𝟙_ C ⊙ₗ n) ≫ (B'.obj m).map (λₗ n).hom =
      (B'.map (ρᵣ m).hom).app n
    have h := congrArg (fun η => η.app n) (τ.hom.naturality (ρᵣ[C] m).hom)
    simp only [NatTrans.comp_app] at h
    rw [← (τ.inv.app m).naturality]
    rw [← Category.assoc (b.iso m (𝟙_ C) n).hom (B.obj m |>.map (λₗ[C] n).hom)
      ((τ.inv.app m).app n), b.unit, ← Category.assoc, ← h]
    simp only [Category.assoc]
    have hc : (τ.hom.app m).app n ≫ (τ.inv.app m).app n = 𝟙 _ :=
      ((τ.app m).app n).hom_inv_id
    rw [hc, Category.comp_id]

/-- Transport has the original bifunctor isomorphism as a balanced comparison. -/
@[expose] def transportIso {B' : M ⥤ N ⥤ P} (τ : B' ≅ B) : BalancedIso C (b.transport τ) b where
  iso := τ
  balance m c n := by
    simp only [transport, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    change (τ.hom.app (m ⊙ᵣ c)).app n ≫ (b.iso m c n).hom ≫
      (τ.inv.app m).app (c ⊙ₗ n) ≫ (τ.hom.app m).app (c ⊙ₗ n) =
        (τ.hom.app (m ⊙ᵣ c)).app n ≫ (b.iso m c n).hom
    have hc : (τ.inv.app m).app (c ⊙ₗ n) ≫ (τ.hom.app m).app (c ⊙ₗ n) = 𝟙 _ :=
      ((τ.app m).app (c ⊙ₗ n)).inv_hom_id
    rw [hc, Category.comp_id]

/-- The middle balance square for any crossing isomorphism. For a central actor,
use its inverse half-braiding on both routes. -/
theorem crossing_square (m : M) (c z : C) (n : N) (crossing : z ⊗ c ≅ c ⊗ z) :
    (B.map (αᵣ m c z).inv).app n ≫ (B.map (m ⊴ᵣ crossing.inv)).app n ≫
        (B.map (αᵣ m z c).hom).app n ≫ (b.iso (m ⊙ᵣ z) c n).hom ≫
        (b.iso m z (c ⊙ₗ n)).hom =
      (b.iso (m ⊙ᵣ c) z n).hom ≫ (b.iso m c (z ⊙ₗ n)).hom ≫
        (B.obj m).map (αₗ c z n).inv ≫ (B.obj m).map (crossing.inv ⊵ₗ n) ≫
        (B.obj m).map (αₗ z c n).hom := by
  have ht : (B.map (αᵣ m c z).inv).app n ≫ (b.iso m (c ⊗ z) n).hom =
      ((b.iso (m ⊙ᵣ c) z n).hom ≫ (b.iso m c (z ⊙ₗ n)).hom) ≫
        (B.obj m).map (αₗ c z n).inv := by
    change ((B.mapIso (αᵣ m c z)).app n).inv ≫ (b.iso m (c ⊗ z) n).hom =
      ((b.iso (m ⊙ᵣ c) z n).hom ≫ (b.iso m c (z ⊙ₗ n)).hom) ≫
        ((B.obj m).mapIso (αₗ c z n)).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Eq.comm, Iso.comp_inv_eq]
    exact b.tensor m c z n
  calc
    _ = (B.map (αᵣ m c z).inv).app n ≫
        ((B.map (m ⊴ᵣ crossing.inv)).app n ≫ (b.iso m (z ⊗ c) n).hom) ≫
        (B.obj m).map (αₗ z c n).hom := by
      simp only [Category.assoc, b.tensor]
    _ = (B.map (αᵣ m c z).inv).app n ≫
        ((b.iso m (c ⊗ z) n).hom ≫ (B.obj m).map (crossing.inv ⊵ₗ n)) ≫
        (B.obj m).map (αₗ z c n).hom := by rw [b.naturality_middle]
    _ = ((B.map (αᵣ m c z).inv).app n ≫ (b.iso m (c ⊗ z) n).hom) ≫
        (B.obj m).map (crossing.inv ⊵ₗ n) ≫ (B.obj m).map (αₗ z c n).hom := by
      simp only [Category.assoc]
    _ = _ := by rw [ht]; simp only [Category.assoc]

end BifunctorBalance
end TauCeti
