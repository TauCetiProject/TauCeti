/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

/-!
# Gluing morphisms in the Grothendieck construction

Let `F` be a contravariant pseudofunctor from a category `𝒮` to categories, and `∫ᶜ F` its
Grothendieck construction: an object is a pair of an object `x.base` of `𝒮` and an object `x.fiber`
of `F` over it, and a morphism `x ⟶ y` is a morphism `b : x.base ⟶ y.base` with a morphism
`x.fiber ⟶ b^* y.fiber`.

This file glues morphisms of `∫ᶜ F`. Let `R` be a sieve on `x.base` and `b : x.base ⟶ y.base`.
Suppose that morphisms `x.fiber ⟶ b^* y.fiber` satisfy the sheaf condition for `R`, that is,
Mathlib's presheaf `F.presheafHom` of morphisms between their pullbacks does. Then a family of
morphisms `z ⟶ y`, for the morphisms `q : z ⟶ x` of `∫ᶜ F` over the members of `R`, lying over
`q.base ≫ b` and compatible with precomposition, comes from a unique morphism `x ⟶ y` over `b`
(`CategoryTheory.Pseudofunctor.CoGrothendieck.existsUnique_hom_of_isSheafFor`). If `F` is a prestack
for a topology, this applies to every covering sieve.

In terms of the definition of `F.presheafHom`, the family is given by its values on the canonical
cartesian lifts `u^* x ⟶ x` for `u` in `R`, because every `q` factors through the lift of `q.base`.

## Main results

* `CategoryTheory.Pseudofunctor.CoGrothendieck.existsUnique_hom_of_isSheafFor`: morphisms of the
  Grothendieck construction glue along a sieve for which morphisms in the fibres do.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open Opposite Bicategory CategoryTheory.Functor Pseudofunctor.LocallyDiscreteOpToCat

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂}}

/-- For a morphism `ψ : a ⟶ y` of `∫ᶜ F` whose base is `u ≫ b`, the fibre component of `ψ` as a
morphism `a ⟶ u^* b^* y`. -/
private noncomputable def fiberOver {a y : ∫ᶜ F} {X : 𝒮} (u : a.base ⟶ X) (b : X ⟶ y.base)
    (ψ : a ⟶ y) (hψ : ψ.base = u ≫ b) :
    a.fiber ⟶ (F.map u.op.toLoc).toFunctor.obj ((F.map b.op.toLoc).toFunctor.obj y.fiber) :=
  ψ.fiber ≫ (F.mapComp' b.op.toLoc u.op.toLoc ψ.base.op.toLoc
    (by rw [hψ]; rfl)).hom.toNatTrans.app y.fiber

/-- A morphism with base `u ≫ b` is determined by its component `a ⟶ u^* b^* y`. -/
private lemma ext_fiberOver {a y : ∫ᶜ F} {X : 𝒮} (u : a.base ⟶ X) (b : X ⟶ y.base)
    {ψ ψ' : a ⟶ y} (hψ : ψ.base = u ≫ b) (hψ' : ψ'.base = u ≫ b)
    (h : fiberOver u b ψ hψ = fiberOver u b ψ' hψ') : ψ = ψ' := by
  obtain ⟨β, φ⟩ := ψ
  obtain ⟨β', φ'⟩ := ψ'
  dsimp only at hψ hψ'
  subst hψ hψ'
  unfold fiberOver at h
  congr 1
  exact (cancel_mono ((F.mapComp' b.op.toLoc u.op.toLoc (u ≫ b).op.toLoc
    rfl).hom.toNatTrans.app y.fiber)).1 h

/-- The component `a' ⟶ u'^* b^* y` of a composite `k ≫ ψ` is the pullback along `k` of the
component of `ψ`, preceded by the component of `k`. -/
private lemma fiberOver_comp {a' a y : ∫ᶜ F} {X : 𝒮} (u : a.base ⟶ X) (b : X ⟶ y.base)
    (k : a' ⟶ a) (ψ : a ⟶ y) (hψ : ψ.base = u ≫ b) (u' : a'.base ⟶ X) (hu' : k.base ≫ u = u') :
    fiberOver u' b (k ≫ ψ) (by simp [hψ, ← hu']) =
      k.fiber ≫ (F.map k.base.op.toLoc).toFunctor.map (fiberOver u b ψ hψ) ≫
        (F.mapComp' u.op.toLoc k.base.op.toLoc u'.op.toLoc (by rw [← hu']; rfl)).inv.toNatTrans.app
          _ := by
  obtain ⟨β, φ⟩ := ψ
  dsimp only at hψ
  subst hψ hu'
  have h := F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app b.op.toLoc u.op.toLoc k.base.op.toLoc
    (u ≫ b).op.toLoc (k.base ≫ u).op.toLoc (k.base ≫ u ≫ b).op.toLoc rfl rfl (by simp) y.fiber
  simp only [fiberOver, categoryStruct_comp_fiber, Functor.map_comp, Category.assoc]
  have hc : F.mapComp' (u ≫ b).op.toLoc k.base.op.toLoc (k.base ≫ u ≫ b).op.toLoc rfl =
      F.mapComp (u ≫ b).op.toLoc k.base.op.toLoc := F.mapComp'_eq_mapComp _ _
  rw [← h, hc]
  -- The base of `k ≫ ψ` is `k.base ≫ u ≫ b` by definition, but `rw` does not unfold it.
  exact (Category.assoc _ _ _).trans (congrArg (k.fiber ≫ ·) (Category.assoc _ _ _))

/-- The morphism `u'^* x ⟶ u^* x` over `f` between the sources of the canonical cartesian lifts of
`u' = f ≫ u` and `u`. -/
private noncomputable def liftComp {X Z Z' : 𝒮} (x : F.obj ⟨op X⟩) (u : Z ⟶ X) (f : Z' ⟶ Z)
    (u' : Z' ⟶ X) (h : f ≫ u = u') : domainCartesianLift x u' ⟶ domainCartesianLift x u where
  base := f
  fiber := (F.mapComp' u.op.toLoc f.op.toLoc u'.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app x

/-- The morphism `liftComp` is compatible with the canonical cartesian lifts. -/
private lemma liftComp_comp_cartesianLift {X Z Z' : 𝒮} (x : F.obj ⟨op X⟩) (u : Z ⟶ X)
    (f : Z' ⟶ Z) (u' : Z' ⟶ X) (h : f ≫ u = u') :
    liftComp x u f u' h ≫ cartesianLift x u = cartesianLift x u' := by
  subst h
  ext
  · simp [liftComp]
  · simp [liftComp, mapComp'_eq_mapComp, ← Cat.Hom₂.comp_app]

/-- Precomposition with `liftComp` is the restriction `pullHom` of components. -/
private lemma fiberOver_liftComp_comp {X Z Z' : 𝒮} {x : F.obj ⟨op X⟩} {y : ∫ᶜ F} (u : Z ⟶ X)
    (b : X ⟶ y.base) (f : Z' ⟶ Z) (u' : Z' ⟶ X) (h : f ≫ u = u')
    (ψ : domainCartesianLift x u ⟶ y) (hψ : ψ.base = u ≫ b)
    (hψ' : (liftComp x u f u' h ≫ ψ).base = u' ≫ b) :
    fiberOver (a := domainCartesianLift x u') u' b (liftComp x u f u' h ≫ ψ) hψ' =
      pullHom (F := F) (M₁ := x) (M₂ := (F.map b.op.toLoc).toFunctor.obj y.fiber) (f₁ := u)
        (f₂ := u) (fiberOver (a := domainCartesianLift x u) u b ψ hψ) f u' u' h h := by
  rw [pullHom]
  -- The components of `liftComp` are those of its definition.
  exact fiberOver_comp (a' := domainCartesianLift x u') (a := domainCartesianLift x u) u b
    (liftComp x u f u' h) ψ hψ u' h

/-- The component of the restriction of `φ` to the canonical cartesian lift of `u` is `u^* φ`. -/
private lemma fiberOver_cartesianLift_comp {x y : ∫ᶜ F} {Z : 𝒮} (u : Z ⟶ x.base) (φ : x ⟶ y) :
    fiberOver u φ.base ((cartesianLift x.fiber u : _ ⟶ x) ≫ φ) rfl =
      (F.map u.op.toLoc).toFunctor.map φ.fiber := by
  simp [fiberOver, mapComp'_eq_mapComp, ← Cat.Hom₂.comp_app]

/-- **Gluing morphisms of the Grothendieck construction.** Let `R` be a sieve on `x.base` for which
morphisms `x.fiber ⟶ b^* y.fiber` satisfy the sheaf condition. A family of morphisms `h q : z ⟶ y`
for the `q : z ⟶ x` over the members of `R`, lying over `q.base ≫ b` and compatible with
precomposition, comes from a unique morphism `φ : x ⟶ y` over `b`: `q ≫ φ = h q` for all `q`. -/
theorem existsUnique_hom_of_isSheafFor {x y : ∫ᶜ F} (b : x.base ⟶ y.base) {R : Sieve x.base}
    (hR : Presieve.IsSheafFor
      (F.presheafHom x.fiber ((F.map b.op.toLoc).toFunctor.obj y.fiber))
      ((Sieve.overEquiv (Over.mk (𝟙 x.base))).symm R).arrows)
    (h : ∀ ⦃z : ∫ᶜ F⦄ (q : z ⟶ x), R q.base → (z ⟶ y))
    (hb : ∀ ⦃z : ∫ᶜ F⦄ (q : z ⟶ x) (hq : R q.base), (h q hq).base = q.base ≫ b)
    (hcomp : ∀ ⦃z' z : ∫ᶜ F⦄ (k : z' ⟶ z) (q : z ⟶ x) (hq : R q.base),
      h (k ≫ q) (R.downward_closed hq k.base) = k ≫ h q hq) :
    ∃! φ : x ⟶ y, φ.base = b ∧ ∀ ⦃z : ∫ᶜ F⦄ (q : z ⟶ x) (hq : R q.base), q ≫ φ = h q hq := by
  -- The family on the canonical cartesian lifts gives morphisms `u^* x ⟶ u^* b^* y`, which glue.
  obtain ⟨φ, ht, ht'⟩ := existsUnique_map_eq_of_isSheafFor hR
    (fun _ u hu ↦ fiberOver u b (h (cartesianLift x.fiber u : _ ⟶ x) hu) (hb _ hu))
    fun Z' Z f u hu ↦ by
      have h₁ : h (cartesianLift x.fiber (f ≫ u) : _ ⟶ x) (R.downward_closed hu f) =
          liftComp x.fiber u f (f ≫ u) rfl ≫ h (cartesianLift x.fiber u : _ ⟶ x) hu := by
        rw [← hcomp]
        congr 1
        exact (liftComp_comp_cartesianLift x.fiber u f (f ≫ u) rfl).symm
      refine Eq.trans ?_ (fiberOver_liftComp_comp u b f (f ≫ u) rfl _ (hb _ hu)
        ((congrArg _ h₁).symm.trans (hb _ _)))
      simp only [h₁]
  refine ⟨⟨b, φ⟩, ⟨rfl, fun z q hq ↦ ?_⟩, ?_⟩
  · -- On the canonical cartesian lift of `q.base` this is the amalgamation property, and `q` is a
    -- morphism followed by that lift.
    have hc : (cartesianLift x.fiber q.base : _ ⟶ x) ≫ (⟨b, φ⟩ : x ⟶ y) =
        h (cartesianLift x.fiber q.base : _ ⟶ x) hq :=
      ext_fiberOver (a := domainCartesianLift x.fiber q.base) q.base b rfl
        (hb (cartesianLift x.fiber q.base : _ ⟶ x) hq)
        ((fiberOver_cartesianLift_comp q.base (⟨b, φ⟩ : x ⟶ y)).trans (ht q.base hq))
    have key {z' : ∫ᶜ F} (k : z ⟶ z') (c : z' ⟶ x) (hRc : R c.base) (hkc : q = k ≫ c)
        (hc' : c ≫ (⟨b, φ⟩ : x ⟶ y) = h c hRc) : q ≫ (⟨b, φ⟩ : x ⟶ y) = h q hq := by
      subst hkc
      rw [Category.assoc, hc', hcomp k c hRc]
    exact key ((ι F z.base).map q.fiber) _ hq (eq_ι_map_comp_cartesianLift q) hc
  · rintro χ ⟨rfl, hχ⟩
    have h₂ := ht' χ.fiber fun _ u hu ↦ by
      rw [← fiberOver_cartesianLift_comp]
      simp only [hχ (cartesianLift x.fiber u : _ ⟶ x) hu]
    exact Hom.ext _ _ rfl (by simpa using h₂)

end CategoryTheory.Pseudofunctor.CoGrothendieck
