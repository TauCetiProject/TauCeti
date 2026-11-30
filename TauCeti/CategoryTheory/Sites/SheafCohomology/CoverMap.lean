/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.CoverAction

/-!
# Morphisms of covers acting on sheaf cohomology

Let `p : Y → X` and `p' : Y' → X'` be two covers and `g : X' → X`, `h : Y' → Y` morphisms with
`p ∘ h = g ∘ p'`. On abelian sheaves, write `P = p⁻¹`, `P' = p'⁻¹`, `G = g⁻¹` and `H = h⁻¹`, and
let `e : P ⋙ H ≅ G ⋙ P'` be the composite `h⁻¹ p⁻¹ ≅ (p ∘ h)⁻¹ = (g ∘ p')⁻¹ ≅ p'⁻¹ g⁻¹`. The
map `h^♯ : Hⁿ(Y, p⁻¹ F) → Hⁿ(Y', p'⁻¹ g⁻¹ F)` of the GaloisActionOnEtaleCohomology roadmap, §1.1,
is the cohomology pullback along `H` followed by `e` on coefficients. This file builds it from the
functors alone, as `CategoryTheory.Sheaf.H.coverMap`, for exact functors `H` between categories
of abelian sheaves on arbitrary sites. Only the exactness of the inverse images and the
isomorphism `e` are used, so the statements apply to any commutative square of morphisms of
sites, from one setting to another; no fibre product is assumed.

As for `CategoryTheory.Sheaf.H.coverAction`, the comparison `ℤ_{Y'} ⟶ H ℤ_Y` is transported from
`e` through the given identifications of the constant sheaves, so that the laws follow from the
composition rules of `Sheaf.H.pullback`. For `G = 𝟭`, `P' = P` and `H = a⁻¹` an endomorphism of
the cover, `coverMap` is `coverAction` (`CategoryTheory.Sheaf.H.coverAction_eq_coverMap`).

## Main declarations

* `CategoryTheory.Sheaf.H.coverMap`: the map `Hⁿ(Y, P F) →+ Hⁿ(Y', P' (G F))` induced by a
  square `(G, H, e)`.
* `CategoryTheory.Sheaf.H.coverMap_comp_apply`: pasting two squares gives the composite map,
  `(h ∘ h')^♯ = h'^♯ ∘ h^♯`.
* `CategoryTheory.Sheaf.H.coverMap_congr`, `CategoryTheory.Sheaf.H.coverMap_id`: isomorphic
  squares act in the same way, and the identity square acts by the identity.
* `CategoryTheory.Sheaf.H.coverMap_naturality`, `CategoryTheory.Sheaf.H.coverMap_δ`: naturality
  in the coefficient sheaf and compatibility with connecting homomorphisms.
* `CategoryTheory.Sheaf.H.coverAction_eq_coverMap`: the action of an endomorphism of a cover is
  the map of the square with `G = 𝟭`.
* `CategoryTheory.Sheaf.H.coverMap_coverAction`: if `h ∘ a' = a ∘ h` compatibly with the
  coefficient isomorphisms, then `a'^♮ ∘ h^♯ = h^♯ ∘ a^♮`.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

open CategoryTheory Abelian Limits AddCommGrpCat

universe w w₂

namespace CategoryTheory.Sheaf.H

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  {C' : Type*} [Category* C'] {J' : GrothendieckTopology C'}
  {D' : Type*} [Category* D'] {K' : GrothendieckTopology D'}
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
  [HasSheafify J' AddCommGrpCat.{w}] [HasSheafify K' AddCommGrpCat.{w}]
  [HasExt.{w₂} (Sheaf K AddCommGrpCat.{w})] [HasExt.{w₂} (Sheaf K' AddCommGrpCat.{w})]
  (P : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w})
  (ε : (constantSheaf K AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    P.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  (P' : Sheaf J' AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w})
  (ε' : (constantSheaf K' AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    P'.obj ((constantSheaf J' AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  (G : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf J' AddCommGrpCat.{w})
  (εG : (constantSheaf J' AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    G.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))))

noncomputable section

/-- The map `h^♯ : Hⁿ(Y, P F) →+ Hⁿ(Y', P' (G F))` induced by an exact additive functor
`Hf : Sheaf K Ab ⥤ Sheaf K' Ab` and an isomorphism `e : P ⋙ Hf ≅ G ⋙ P'`: the cohomology
pullback along `Hf`, followed by `e` on coefficients. The comparison `ℤ_{K'} ⟶ Hf ℤ_K` of the
pullback is `ℤ_{K'} ≅ P' ℤ_{J'} ≅ P' (G ℤ_J) ≅ Hf (P ℤ_J) ≅ Hf ℤ_K`, built from `ε'`, `εG`, `e`
and `ε`. -/
def coverMap (Hf : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w}) [Hf.Additive]
    [PreservesFiniteLimits Hf] [PreservesFiniteColimits Hf] (e : P ⋙ Hf ≅ G ⋙ P')
    (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) : H (P.obj F) n →+ H (P'.obj (G.obj F)) n :=
  (H.map (e.hom.app F) n).comp
    (pullback Hf (ε'.hom ≫ P'.map εG.hom ≫ e.inv.app _ ≫ Hf.map ε.inv) (P.obj F) n)

variable (Hf : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w}) [Hf.Additive]
  [PreservesFiniteLimits Hf] [PreservesFiniteColimits Hf] (e : P ⋙ Hf ≅ G ⋙ P')

/-- `h^♯ x` is the image under `e` of the cohomology pullback of `x` along `Hf`. -/
lemma coverMap_apply (F : Sheaf J AddCommGrpCat.{w}) {n : ℕ} (x : H (P.obj F) n) :
    coverMap P ε P' ε' G εG Hf e F n x =
      H.map (e.hom.app F) n
        (pullback Hf (ε'.hom ≫ P'.map εG.hom ≫ e.inv.app _ ≫ Hf.map ε.inv) (P.obj F) n x) :=
  (rfl)

/-- **Isomorphic squares act in the same way**: transporting `e` along an isomorphism
`φ : Hf ≅ Hf₂` of exact functors does not change the map. -/
lemma coverMap_congr {Hf₂ : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w}}
    [Hf₂.Additive] [PreservesFiniteLimits Hf₂] [PreservesFiniteColimits Hf₂] (φ : Hf ≅ Hf₂)
    (e₂ : P ⋙ Hf₂ ≅ G ⋙ P') (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    coverMap P ε P' ε' G εG Hf (Functor.isoWhiskerLeft P φ ≪≫ e₂) F n =
      coverMap P ε P' ε' G εG Hf₂ e₂ F n := by
  ext x
  have hκ : (ε'.hom ≫ P'.map εG.hom ≫ (Functor.isoWhiskerLeft P φ ≪≫ e₂).inv.app _ ≫
      Hf.map ε.inv) ≫ φ.hom.app _ = ε'.hom ≫ P'.map εG.hom ≫ e₂.inv.app _ ≫ Hf₂.map ε.inv := by
    simp
  rw [coverMap_apply, coverMap_apply, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, H.map_comp_apply, map_app_pullback, hκ]

/-- The identity square acts by the identity. -/
@[simp]
lemma coverMap_id (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    coverMap P ε P ε (𝟭 _) (Iso.refl _) (𝟭 _)
      (Functor.rightUnitor P ≪≫ (Functor.leftUnitor P).symm) F n = AddMonoidHom.id _ := by
  ext x
  have hκ : ε.hom ≫ P.map (Iso.refl _).hom ≫
      (Functor.rightUnitor P ≪≫ (Functor.leftUnitor P).symm).inv.app _ ≫ (𝟭 _).map ε.inv =
        𝟙 _ := by
    simp
  rw [AddMonoidHom.id_apply, coverMap_apply, hκ, pullback_id_apply]
  exact H.map_id_apply x

/-- The map is natural in the coefficient sheaf. -/
lemma coverMap_naturality {F₁ F₂ : Sheaf J AddCommGrpCat.{w}} (f : F₁ ⟶ F₂) {n : ℕ}
    (x : H (P.obj F₁) n) :
    coverMap P ε P' ε' G εG Hf e F₂ n (H.map (P.map f) n x) =
      H.map (P'.map (G.map f)) n (coverMap P ε P' ε' G εG Hf e F₁ n x) := by
  rw [coverMap_apply, coverMap_apply, pullback_naturality, ← H.map_comp_apply,
    ← H.map_comp_apply]
  congr 2
  exact e.hom.naturality f

/-- The map commutes with the connecting homomorphisms of a short exact sequence of abelian
sheaves on `(C, J)` whose images under `P` and under `G ⋙ P'` are short exact. -/
lemma coverMap_δ [P.PreservesZeroMorphisms] [(G ⋙ P').PreservesZeroMorphisms]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : (S.map P).ShortExact)
    (hS' : (S.map (G ⋙ P')).ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (x : H (P.obj S.X₃) n₀) :
    coverMap P ε P' ε' G εG Hf e S.X₁ n₁ (H.δ hS n₀ n₁ h x) =
      H.δ hS' n₀ n₁ h (coverMap P ε P' ε' G εG Hf e S.X₃ n₀ x) :=
  map_pullback_δ Hf _ hS hS'
    { τ₁ := e.hom.app S.X₁
      τ₂ := e.hom.app S.X₂
      τ₃ := e.hom.app S.X₃
      comm₁₂ := (e.hom.naturality S.f).symm
      comm₂₃ := (e.hom.naturality S.g).symm } n₀ n₁ h x

section Comp

variable {C'' : Type*} [Category* C''] {J'' : GrothendieckTopology C''}
  {D'' : Type*} [Category* D''] {K'' : GrothendieckTopology D''}
  [HasSheafify J'' AddCommGrpCat.{w}] [HasSheafify K'' AddCommGrpCat.{w}]
  [HasExt.{w₂} (Sheaf K'' AddCommGrpCat.{w})]
  (P'' : Sheaf J'' AddCommGrpCat.{w} ⥤ Sheaf K'' AddCommGrpCat.{w})
  (ε'' : (constantSheaf K'' AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    P''.obj ((constantSheaf J'' AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  (G' : Sheaf J' AddCommGrpCat.{w} ⥤ Sheaf J'' AddCommGrpCat.{w})
  (εG' : (constantSheaf J'' AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    G'.obj ((constantSheaf J' AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  (Hf' : Sheaf K' AddCommGrpCat.{w} ⥤ Sheaf K'' AddCommGrpCat.{w}) [Hf'.Additive]
  [PreservesFiniteLimits Hf'] [PreservesFiniteColimits Hf'] (e' : P' ⋙ Hf' ≅ G' ⋙ P'')

/-- The pasted square `P ⋙ Hf ⋙ Hf' ≅ (G ⋙ G') ⋙ P''` of two squares `e` and `e'`. -/
def coverMapCompIso : P ⋙ (Hf ⋙ Hf') ≅ (G ⋙ G') ⋙ P'' :=
  (Functor.associator P Hf Hf').symm ≪≫ Functor.isoWhiskerRight e Hf' ≪≫
    Functor.associator G P' Hf' ≪≫ Functor.isoWhiskerLeft G e' ≪≫
      (Functor.associator G G' P'').symm

/-- **Pasting squares composes the maps**: `(h ∘ h')^♯ = h'^♯ ∘ h^♯`. -/
lemma coverMap_comp_apply (F : Sheaf J AddCommGrpCat.{w}) {n : ℕ} (x : H (P.obj F) n) :
    coverMap P ε P'' ε'' (G ⋙ G') (εG' ≪≫ G'.mapIso εG) (Hf ⋙ Hf')
        (coverMapCompIso P P' G Hf e P'' G' Hf' e') F n x =
      coverMap P' ε' P'' ε'' G' εG' Hf' e' (G.obj F) n (coverMap P ε P' ε' G εG Hf e F n x) := by
  have hκ : ε''.hom ≫ P''.map (εG' ≪≫ G'.mapIso εG).hom ≫
        (coverMapCompIso P P' G Hf e P'' G' Hf' e').inv.app _ ≫ (Hf ⋙ Hf').map ε.inv =
      (ε''.hom ≫ P''.map εG'.hom ≫ e'.inv.app _ ≫ Hf'.map ε'.inv) ≫
        Hf'.map (ε'.hom ≫ P'.map εG.hom ≫ e.inv.app _ ≫ Hf.map ε.inv) := by
    have hnat := e'.inv.naturality εG.hom
    simp only [Functor.comp_obj, Functor.comp_map] at hnat
    simp only [coverMapCompIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_inv,
      Functor.whiskerLeft_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
      Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Functor.comp_map, Category.id_comp,
      Category.assoc, Iso.inv_hom_id_map_assoc]
    rw [reassoc_of% hnat]
  rw [coverMap_apply, coverMap_apply, coverMap_apply, hκ, pullback_comp_apply,
    pullback_naturality, ← H.map_comp_apply]
  congr 2

end Comp

/-- The action of an endomorphism `(A, c)` of a cover is the map of the square with `G = 𝟭`
and `e = c`. -/
lemma coverAction_eq_coverMap (A : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w})
    [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A] (c : P ⋙ A ≅ P)
    (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    coverAction P ε A c F n =
      coverMap P ε P ε (𝟭 _) (Iso.refl _) A (c ≪≫ (Functor.leftUnitor P).symm) F n := by
  ext x
  rw [coverAction_apply, coverMap_apply]
  simp

/-- **Morphisms of covers intertwine the actions.** Let `(A, c)` act on the cover `P` and
`(A', c')` on `P'`, and let `φ : A ⋙ Hf ≅ Hf ⋙ A'` be compatible with the coefficient
isomorphisms, as for `h ∘ a' = a ∘ h`. Then `a'^♮ ∘ h^♯ = h^♯ ∘ a^♮`. -/
lemma coverMap_coverAction (A : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w})
    [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A] (c : P ⋙ A ≅ P)
    (A' : Sheaf K' AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w})
    [A'.Additive] [PreservesFiniteLimits A'] [PreservesFiniteColimits A'] (c' : P' ⋙ A' ≅ P')
    (φ : A ⋙ Hf ≅ Hf ⋙ A')
    (hφ : ∀ F, Hf.map (c.hom.app F) ≫ e.hom.app F =
      φ.hom.app (P.obj F) ≫ A'.map (e.hom.app F) ≫ c'.hom.app (G.obj F))
    (F : Sheaf J AddCommGrpCat.{w}) {n : ℕ} (x : H (P.obj F) n) :
    coverAction P' ε' A' c' (G.obj F) n (coverMap P ε P' ε' G εG Hf e F n x) =
      coverMap P ε P' ε' G εG Hf e F n (coverAction P ε A c F n x) := by
  have hκ : ((ε'.hom ≫ P'.map εG.hom ≫ e.inv.app _ ≫ Hf.map ε.inv) ≫
        Hf.map (ε.hom ≫ c.inv.app _ ≫ A.map ε.inv)) ≫ φ.hom.app _ =
      (ε'.hom ≫ c'.inv.app _ ≫ A'.map ε'.inv) ≫
        A'.map (ε'.hom ≫ P'.map εG.hom ≫ e.inv.app _ ≫ Hf.map ε.inv) := by
    have hinv : e.inv.app _ ≫ Hf.map (c.inv.app _) ≫ φ.hom.app _ =
        c'.inv.app (G.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ)))) ≫
          A'.map (e.inv.app _) := by
      rw [← cancel_epi (Hf.map (c.hom.app _) ≫ e.hom.app _)]
      conv_rhs => rw [hφ]
      simp
    have hnat := φ.hom.naturality ε.inv
    simp only [Functor.comp_obj, Functor.comp_map] at hnat
    have hnat' := c'.inv.naturality εG.hom
    simp only [Functor.comp_obj, Functor.comp_map] at hnat'
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
    rw [hnat, reassoc_of% hinv, reassoc_of% hnat']
  rw [coverAction_apply, coverMap_apply, coverMap_apply, coverAction_apply,
    pullback_naturality, ← H.map_comp_apply, pullback_naturality, ← H.map_comp_apply]
  erw [← pullback_comp_apply (pb := Hf) (pb₂ := A') (G := P.obj F),
    ← pullback_comp_apply (pb := A) (pb₂ := Hf) (G := P.obj F)]
  rw [hφ]
  conv_rhs => rw [H.map_comp_apply, map_app_pullback, hκ]

end

end CategoryTheory.Sheaf.H
