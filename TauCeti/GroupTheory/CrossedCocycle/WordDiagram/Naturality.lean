/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.WordDiagram

/-!
# Naturality of the word-diagram comparison

A morphism of coefficient objects induces an equivariant homomorphism on their groups of
points. If the representing equivalences on the groups over `Γ` commute with these maps,
then so does the comparison on the colimit. The forward and inverse equations express
naturality without choosing generators in the coefficient groups.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.CrossedCocycle

variable {P : ObjectProperty GrpCat.{u}} {I : Type*} {F Γ : GrpCat.{u}}
  {H K : Type*} [Group H] [Group K] {α : Γ →* MulAut H} {β : Γ →* MulAut K}
  [Nontrivial I] (hF : P F) (b : FreeGroup I ≃* F)
  {𝒜 : Type*} [Category* 𝒜] {A B : 𝒜} {T : CostructuredArrow P.ι Γ ⥤ 𝒜}
  (e : ∀ u, (T.obj u ⟶ A) ≃ CrossedCocycle (α.comp u.hom.hom))
  (he : ∀ {u v : CostructuredArrow P.ι Γ} (k : u ⟶ v) (f : T.obj v ⟶ A) (x : u.left.obj),
    e v f (k.left.hom.hom x) = e u (T.map k ≫ f) x)
  (e' : ∀ u, (T.obj u ⟶ B) ≃ CrossedCocycle (β.comp u.hom.hom))
  (he' : ∀ {u v : CostructuredArrow P.ι Γ} (k : u ⟶ v) (f : T.obj v ⟶ B) (x : u.left.obj),
    e' v f (k.left.hom.hom x) = e' u (T.map k ≫ f) x)
  {s : Cocone T} (hs : IsColimit s) (g : A ⟶ B) (φ : H →* K)
  (hφ : ∀ γ x, φ (α γ x) = β γ (φ x))
  (hg : ∀ u (f : T.obj u ⟶ A) (x : u.left.obj), e' u (f ≫ g) x = φ (e u f x))

include hg in
/-- Changing the coefficients of a cocycle postcomposes its classifying morphism. -/
theorem homEquivOfIsColimit_symm_map (d : CrossedCocycle α) :
    (homEquivOfIsColimit hF b e' he' hs).symm (d.map φ hφ) =
      (homEquivOfIsColimit hF b e he hs).symm d ≫ g := by
  refine hs.hom_ext fun u ↦ (e' u).injective (CrossedCocycle.ext fun x ↦ ?_)
  rw [← Category.assoc, ι_app_comp_homEquivOfIsColimit_symm,
    ι_app_comp_homEquivOfIsColimit_symm, hg, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, comap_apply, comap_apply, map_apply]

include hg in
/-- The comparison from colimit morphisms to cocycles is natural in the coefficient object. -/
theorem homEquivOfIsColimit_naturality (f : s.pt ⟶ A) :
    homEquivOfIsColimit hF b e' he' hs (f ≫ g) =
      (homEquivOfIsColimit hF b e he hs f).map φ hφ := by
  apply (homEquivOfIsColimit hF b e' he' hs).symm.injective
  rw [Equiv.symm_apply_apply,
    homEquivOfIsColimit_symm_map hF b e he e' he' hs g φ hφ hg, Equiv.symm_apply_apply]

end TauCeti.CrossedCocycle
