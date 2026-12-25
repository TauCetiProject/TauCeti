/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Basic facts about morphisms of schemes

Basic facts about the underlying spaces and global section maps of morphisms of schemes.

## Main results

* `AlgebraicGeometry.Scheme.Hom.image_comp`: the image under a composite is the image of the
  image.
* `AlgebraicGeometry.Scheme.Hom.base_eq_of_surjective_of_comp_eq`: morphisms which agree after
  composition with a morphism surjective on points agree on points.
* `AlgebraicGeometry.Scheme.Hom.appTop_hom_eq_comp`: a commuting triangle induces the opposite
  commuting triangle of global section rings.
* `AlgebraicGeometry.Scheme.Hom.appTop_surjective_of_comp_eq`: surjectivity on global sections
  passes to the first factor of a composite.
* `AlgebraicGeometry.Scheme.Hom.leftInverse_appTop_of_comp_eq_id` and
  `AlgebraicGeometry.Scheme.Hom.leftInverse_unitsMap_appTop_of_comp_eq_id`: pullback of global
  functions and of global units along a section of `p` is left inverse to pullback along `p`.
* `AlgebraicGeometry.Scheme.Hom.units_map_appTop_surjective_of_isIso_comp`: global units extend
  along a morphism with a retraction.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}}

/-- The image of a set under a composite of morphisms of schemes is the image of its image. -/
theorem image_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : Set X) : (f ≫ g) '' s = g '' (f '' s) := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.image_comp]

/-- Morphisms which agree after a morphism `σ` surjective on points agree on points. -/
theorem base_eq_of_surjective_of_comp_eq {σ : X ⟶ Y} {ψ₁ ψ₂ : Y ⟶ Z}
    (hσ : Function.Surjective σ) (h : σ ≫ ψ₁ = σ ≫ ψ₂) : ψ₁.base = ψ₂.base :=
  TopCat.ext (hσ.forall.2 fun x ↦ congr($h x))

/-- A commuting triangle of schemes induces the opposite triangle of global section rings. -/
lemma appTop_hom_eq_comp {p : Z ⟶ Y} {f : Y ⟶ X} {q : Z ⟶ X} (h : p ≫ f = q) :
    q.appTop.hom = p.appTop.hom.comp f.appTop.hom := by
  rw [← h, comp_appTop, CommRingCat.hom_comp]

/-- If `p ≫ f = q` and `q` is surjective on global sections, then so is `p`. -/
theorem appTop_surjective_of_comp_eq {p : Z ⟶ Y} {f : Y ⟶ X} {q : Z ⟶ X} (h : p ≫ f = q)
    (hq : Function.Surjective q.appTop) : Function.Surjective p.appTop := by
  rw [← h, comp_appTop] at hq
  exact .of_comp (g := f.appTop) (by simpa using hq)

/-- If `s` is a section of `p : Y ⟶ X`, then pulling a global function on `X` back along `p` and
then along `s` recovers it. -/
theorem leftInverse_appTop_of_comp_eq_id {s : X ⟶ Y} {p : Y ⟶ X} (h : s ≫ p = 𝟙 X) :
    Function.LeftInverse s.appTop p.appTop := fun a ↦ by
  rw [← CommRingCat.comp_apply, ← comp_appTop, h, id_appTop, CommRingCat.id_apply]

/-- If `s` is a section of `p : Y ⟶ X`, then pulling a global unit of `X` back along `p` and then
along `s` recovers it. -/
theorem leftInverse_unitsMap_appTop_of_comp_eq_id {s : X ⟶ Y} {p : Y ⟶ X} (h : s ≫ p = 𝟙 X) :
    Function.LeftInverse (Units.map (s.appTop.hom : Γ(Y, ⊤) →* Γ(X, ⊤)))
      (Units.map (p.appTop.hom : Γ(X, ⊤) →* Γ(Y, ⊤))) :=
  fun u ↦ Units.ext (leftInverse_appTop_of_comp_eq_id h u.val)

/-- If `i : Z ⟶ Y` admits a retraction up to isomorphism, that is `i ≫ r` is an isomorphism for
some `r`, then every global unit on `Z` extends to `Y`. -/
theorem units_map_appTop_surjective_of_isIso_comp (i : Z ⟶ Y) (r : Y ⟶ X) [IsIso (i ≫ r)] :
    Function.Surjective (Units.map i.appTop.hom.toMonoidHom) :=
  (leftInverse_unitsMap_appTop_of_comp_eq_id (p := r ≫ inv (i ≫ r))
    (by rw [← Category.assoc, IsIso.hom_inv_id])).surjective

end AlgebraicGeometry.Scheme.Hom
