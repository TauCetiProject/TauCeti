/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Hypercover.One

/-!
# Basic properties of `PreOneHypercover` and `OneHypercover`

This file complements `Mathlib.CategoryTheory.Sites.Hypercover.One` by providing a pointwise
extensionality lemma for pre-`1`-hypercovers sharing the same index types and injectivity of
`OneHypercover.toPreOneHypercover`. It also pushes a pre-`1`-hypercover forward along a morphism
of its apex, extending `PreZeroHypercover.pushforward`, and builds the Čech `1`-hypercover of a
covering family whose pairwise pullbacks exist.

## Main results

* `CategoryTheory.PreOneHypercover.ext_sameIndex`: pointwise extensionality for two
  `PreOneHypercover`s with equal index types `I₀` and `I₁`.
* `CategoryTheory.GrothendieckTopology.OneHypercover.toPreOneHypercover_injective`: two
  `J`-`1`-hypercovers with equal underlying pre-`1`-hypercovers are equal.
* `CategoryTheory.PreZeroHypercover.sieve₀_pushforward_hom`: along an isomorphism of apices, the
  degree-zero sieve of the pushforward is a pullback of the original one.
* `CategoryTheory.PreOneHypercover.pushforward`: compose the augmentation with a morphism
  `X ⟶ Y`, keeping the degree-one data.
* `CategoryTheory.PreOneHypercover.isLimitMultiforkPushforwardEquiv`: along an isomorphism of
  apices, the pushforward does not change whether the sheaf multifork is a limit.
* `CategoryTheory.GrothendieckTopology.OneHypercover.pushforwardOfIso`: the pushforward of a
  `1`-hypercover along an isomorphism of apices.
* `CategoryTheory.PreZeroHypercover.toOneHypercover`: the Čech `1`-hypercover of a covering
  pre-`0`-hypercover with pairwise pullbacks.
-/

public section

universe w v u

namespace CategoryTheory.PreOneHypercover

/-- Pointwise extensionality for two `PreOneHypercover`s sharing the same index types `I₀` and
`I₁`, discharging the commutativity field `w` by proof irrelevance. -/
lemma ext_sameIndex {C : Type u} [Category.{v} C] {S : C}
    {I₀ : Type w} {X X' : I₀ → C} {f : ∀ i, X i ⟶ S} {f' : ∀ i, X' i ⟶ S}
    {I₁ : I₀ → I₀ → Type w}
    {Y Y' : ∀ ⦃i₁ i₂⦄, I₁ i₁ i₂ → C}
    {p₁ : ∀ ⦃i₁ i₂⦄ (k : I₁ i₁ i₂), Y k ⟶ X i₁}
    {p₁' : ∀ ⦃i₁ i₂⦄ (k : I₁ i₁ i₂), Y' k ⟶ X' i₁}
    {p₂ : ∀ ⦃i₁ i₂⦄ (k : I₁ i₁ i₂), Y k ⟶ X i₂}
    {p₂' : ∀ ⦃i₁ i₂⦄ (k : I₁ i₁ i₂), Y' k ⟶ X' i₂}
    {w : ∀ ⦃i₁ i₂⦄ (k : I₁ i₁ i₂), p₁ k ≫ f i₁ = p₂ k ≫ f i₂}
    {w' : ∀ ⦃i₁ i₂⦄ (k : I₁ i₁ i₂), p₁' k ≫ f' i₁ = p₂' k ≫ f' i₂}
    (hX : ∀ i, X i = X' i) (hf : ∀ i, f i ≍ f' i)
    (hY : ∀ ⦃i₁ i₂⦄ (k : I₁ i₁ i₂), Y k = Y' k)
    (hp₁ : ∀ ⦃i₁ i₂⦄ (k : I₁ i₁ i₂), p₁ k ≍ p₁' k)
    (hp₂ : ∀ ⦃i₁ i₂⦄ (k : I₁ i₁ i₂), p₂ k ≍ p₂' k) :
    (⟨⟨I₀, X, f⟩, I₁, Y, p₁, p₂, w⟩ : PreOneHypercover S) =
      ⟨⟨I₀, X', f'⟩, I₁, Y', p₁', p₂', w'⟩ := by
  have hX' : X = X' := funext hX
  have hY' : Y = Y' := funext fun _ ↦ funext fun _ ↦ funext fun k ↦ hY k
  subst hX' hY'
  obtain rfl : f = f' := funext fun i ↦ eq_of_heq (hf i)
  obtain rfl : p₁ = p₁' := funext fun _ ↦ funext fun _ ↦ funext fun k ↦ eq_of_heq (hp₁ k)
  obtain rfl : p₂ = p₂' := funext fun _ ↦ funext fun _ ↦ funext fun k ↦ eq_of_heq (hp₂ k)
  rfl

end CategoryTheory.PreOneHypercover

namespace CategoryTheory.GrothendieckTopology.OneHypercover

/-- Two `J`-`1`-hypercovers of `S` with equal underlying pre-`1`-hypercovers are equal. -/
lemma toPreOneHypercover_injective {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {S : C} :
    Function.Injective (toPreOneHypercover : J.OneHypercover.{w} S → PreOneHypercover.{w} S) :=
  fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by cases h; rfl

end CategoryTheory.GrothendieckTopology.OneHypercover

open CategoryTheory Limits Opposite

namespace CategoryTheory.PreZeroHypercover

/-- Along an isomorphism `e : X ≅ Y`, the degree-zero sieve of the pushforward is the pullback
of the original degree-zero sieve along `e.inv`. -/
@[simp]
lemma sieve₀_pushforward_hom {C : Type u} [Category.{v} C] {X Y : C}
    (E : PreZeroHypercover.{w} X) (e : X ≅ Y) :
    (E.pushforward e.hom).sieve₀ = E.sieve₀.pullback e.inv :=
  (Sieve.pullback_ofArrows_of_iso E.X E.f e.symm).symm

end CategoryTheory.PreZeroHypercover

namespace CategoryTheory.PreOneHypercover

variable {C : Type u} [Category.{v} C] {X Y Z : C}

/-- Compose the augmentation of a pre-`1`-hypercover with a morphism `f : X ⟶ Y`, keeping the
degree-one data. This extends `PreZeroHypercover.pushforward`. -/
@[expose, simps toPreZeroHypercover I₁ Y p₁ p₂]
def pushforward (f : X ⟶ Y) (E : PreOneHypercover.{w} X) : PreOneHypercover.{w} Y where
  toPreZeroHypercover := E.toPreZeroHypercover.pushforward f
  I₁ := E.I₁
  Y := E.Y
  p₁ := E.p₁
  p₂ := E.p₂
  w _ _ k := (Category.assoc _ _ _).symm.trans ((E.w k =≫ f).trans (Category.assoc _ _ _))

variable (E : PreOneHypercover.{w} X)

/-- The augmentation of the pushforward is the original augmentation followed by `f`. -/
@[simp]
lemma pushforward_f (f : X ⟶ Y) (i : (E.pushforward f).I₀) :
    (E.pushforward f).f i = E.f i ≫ f :=
  rfl

/-- Pushing forward along the identity does nothing. -/
@[simp]
lemma pushforward_id : E.pushforward (𝟙 X) = E :=
  ext_sameIndex (fun _ ↦ rfl) (fun _ ↦ heq_of_eq (Category.comp_id _)) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ HEq.rfl) (fun _ _ _ ↦ HEq.rfl)

/-- Pushing forward along a composite is pushing forward along each morphism in turn. -/
lemma pushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    E.pushforward (f ≫ g) = (E.pushforward f).pushforward g :=
  ext_sameIndex (fun _ ↦ rfl) (fun _ ↦ heq_of_eq (Category.assoc _ _ _).symm)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl) (fun _ _ _ ↦ HEq.rfl)

/-- The degree-one sieves are unchanged by pushforward. -/
@[simp]
lemma sieve₁_pushforward (f : X ⟶ Y) {i₁ i₂ : (E.pushforward f).I₀} {W : C}
    (p₁ : W ⟶ (E.pushforward f).X i₁) (p₂ : W ⟶ (E.pushforward f).X i₂) :
    (E.pushforward f).sieve₁ p₁ p₂ = E.sieve₁ (i₁ := i₁) (i₂ := i₂) p₁ p₂ :=
  rfl

/-- Along an isomorphism `e : X ≅ Y`, the sheaf multifork of the pushforward is a limit exactly
when the sheaf multifork of `E` is one. -/
def isLimitMultiforkPushforwardEquiv {A : Type*} [Category* A] (e : X ≅ Y) (P : Cᵒᵖ ⥤ A) :
    IsLimit ((E.pushforward e.hom).multifork P) ≃ IsLimit (E.multifork P) :=
  -- The legs are `P.map (E.f i ≫ e.hom).op` and `P.map (E.f i).op`, and both multiforks share
  -- the degree-one data, so the cone points are related by `P.mapIso e.op`.
  IsLimit.equivIsoLimit (Multifork.ext (P.mapIso e.op) fun _ ↦ (P.map_comp _ _).symm)

end CategoryTheory.PreOneHypercover

namespace CategoryTheory.GrothendieckTopology.OneHypercover

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {X Y : C}

/-- The pushforward of a `1`-hypercover along an isomorphism `e : X ≅ Y` of its apex. -/
@[expose, simps toPreOneHypercover]
def pushforwardOfIso (E : J.OneHypercover.{w} X) (e : X ≅ Y) : J.OneHypercover.{w} Y where
  toPreOneHypercover := E.toPreOneHypercover.pushforward e.hom
  mem₀ := by
    simpa only [PreOneHypercover.pushforward_toPreZeroHypercover,
      PreZeroHypercover.sieve₀_pushforward_hom] using J.pullback_stable e.inv E.mem₀
  mem₁ i₁ i₂ W p₁ p₂ h := by
    rw [PreOneHypercover.sieve₁_pushforward]
    simp only [PreOneHypercover.pushforward_f] at h
    exact E.mem₁ i₁ i₂ p₁ p₂ ((cancel_mono e.hom).mp
      ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)))

end CategoryTheory.GrothendieckTopology.OneHypercover

namespace CategoryTheory.PreZeroHypercover

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {X : C}

/-- The Čech `1`-hypercover of a covering pre-`0`-hypercover whose pairwise pullbacks exist:
the degree-one objects are the pairwise pullbacks themselves. This is the
Grothendieck-topology form of `Precoverage.ZeroHypercover.toOneHypercover`. -/
@[expose, simps! toPreOneHypercover]
noncomputable def toOneHypercover (E : PreZeroHypercover.{w} X) [E.HasPullbacks]
    (hE : E.sieve₀ ∈ J X) : J.OneHypercover.{w} X :=
  .mk' E.toPreOneHypercover hE fun i₁ i₂ ↦ by
    rw [sieve₁'_toPreOneHypercover_eq_top E i₁ i₂]
    exact J.top_mem _

end CategoryTheory.PreZeroHypercover
