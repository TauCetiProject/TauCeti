/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Equivariant
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient

/-!
# Equivariantly isogenous actions

Let a `ℚ`-algebra `E` act on abelian varieties `A` and `B` through their rational endomorphism
algebras, by `ιA : E →ₐ[ℚ] End0 A` and `ιB : E →ₐ[ℚ] End0 B`. The actions are equivariantly
isogenous when some homomorphism `f : A → B` with rational coefficients is invertible with
rational coefficients and intertwines them. This is the notion of an `E`-equivariant `ℚ`-isogeny
with rational coefficients: an isogeny becomes invertible with rational coefficients, so every
native isogeny whose rational image is equivariant makes the two actions equivariantly isogenous
(`AbelianVariety.IsIsogeny.equivariantlyIsogenous`).

Equivariant isogeny is an equivalence relation on actions. It is the relation up to which an
abelian variety of `GL₂`-type is compared with a power of an abelian variety of `GL₂`-type over a
subfield, in Ribet's definition of primitive abelian varieties of `GL₂`-type.

## Main declarations

* `AbelianVariety.EquivariantlyIsogenous ιA ιB`: some rational isomorphism intertwines `ιA`
  and `ιB`.
* `AbelianVariety.EquivariantlyIsogenous.refl`, `.symm` and `.trans`: it is an equivalence
  relation.
* `AbelianVariety.IsIsogeny.equivariantlyIsogenous`: an isogeny with equivariant rational image
  makes the two actions equivariantly isogenous.

## References

* K. A. Ribet, *Abelian varieties over `ℚ` and modular forms*, Algebra and Topology 1992
  (Taejon), §2.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u w

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

open CoefficientHom

variable {E : Type w} [Semiring E] [Algebra ℚ E]

/-- Actions `ιA` and `ιB` of a `ℚ`-algebra `E` on abelian varieties `A` and `B` through their
rational endomorphism algebras are equivariantly isogenous when some homomorphism `f : A → B` with
rational coefficients, with a two-sided rational inverse `g`, is equivariant for them. This is the
existence of an `E`-equivariant `ℚ`-isogeny from `A` to `B`. -/
def EquivariantlyIsogenous (ιA : E →ₐ[ℚ] End0 A) (ιB : E →ₐ[ℚ] End0 B) : Prop :=
  ∃ (f : CoefficientHom ℚ A B) (g : CoefficientHom ℚ B A),
    comp f g = id ℚ A ∧ comp g f = id ℚ B ∧ IsEquivariant f ιA ιB

/-- Unfold equivariant isogeny to an equivariant rational isomorphism. -/
lemma equivariantlyIsogenous_iff {ιA : E →ₐ[ℚ] End0 A} {ιB : E →ₐ[ℚ] End0 B} :
    EquivariantlyIsogenous ιA ιB ↔ ∃ (f : CoefficientHom ℚ A B) (g : CoefficientHom ℚ B A),
      comp f g = id ℚ A ∧ comp g f = id ℚ B ∧ IsEquivariant f ιA ιB :=
  Iff.rfl

namespace EquivariantlyIsogenous

/-- Every action is equivariantly isogenous to itself, through the identity. -/
@[refl]
lemma refl (ι : E →ₐ[ℚ] End0 A) : EquivariantlyIsogenous ι ι :=
  ⟨id ℚ A, id ℚ A, id_comp _, id_comp _, isEquivariant_id ι⟩

/-- Equivariant isogeny is symmetric: the rational inverse of an equivariant rational isomorphism
is equivariant. -/
@[symm]
lemma symm {ιA : E →ₐ[ℚ] End0 A} {ιB : E →ₐ[ℚ] End0 B} (h : EquivariantlyIsogenous ιA ιB) :
    EquivariantlyIsogenous ιB ιA :=
  let ⟨f, g, hfg, hgf, hf⟩ := h
  ⟨g, f, hgf, hfg, hf.inverse hfg hgf⟩

/-- Equivariant isogeny is transitive: equivariant rational isomorphisms compose. -/
@[trans]
lemma trans {ιA : E →ₐ[ℚ] End0 A} {ιB : E →ₐ[ℚ] End0 B} {ιC : E →ₐ[ℚ] End0 C}
    (h : EquivariantlyIsogenous ιA ιB) (h' : EquivariantlyIsogenous ιB ιC) :
    EquivariantlyIsogenous ιA ιC := by
  obtain ⟨f, g, hfg, hgf, hf⟩ := h
  obtain ⟨f', g', hfg', hgf', hf'⟩ := h'
  refine ⟨comp f f', comp g' g, ?_, ?_, hf.comp hf'⟩
  · rw [comp_assoc, ← comp_assoc f' g' g, hfg', id_comp, hfg]
  · rw [comp_assoc, ← comp_assoc g f f', hgf, id_comp, hgf']

end EquivariantlyIsogenous

/-- Equivariant isogeny to a fixed action is preserved by replacing the source with an
equivariantly isogenous action. -/
lemma equivariantlyIsogenous_congr_left {ιA : E →ₐ[ℚ] End0 A} {ιB : E →ₐ[ℚ] End0 B}
    (h : EquivariantlyIsogenous ιA ιB) {ιC : E →ₐ[ℚ] End0 C} :
    EquivariantlyIsogenous ιA ιC ↔ EquivariantlyIsogenous ιB ιC :=
  ⟨h.symm.trans, h.trans⟩

/-- An isogeny whose rational image is equivariant for two actions makes them equivariantly
isogenous: its rational image is invertible. -/
theorem IsIsogeny.equivariantlyIsogenous {f : A ⟶ B} (hf : IsIsogeny f) {ιA : E →ₐ[ℚ] End0 A}
    {ιB : E →ₐ[ℚ] End0 B} (h : IsEquivariant (ofHom ℚ f) ιA ιB) :
    EquivariantlyIsogenous ιA ιB := by
  have := hf.isIso_coefficientFunctor_map ℚ
  let F : AbelianVariety K ⥤ WithCoefficients ℚ K := coefficientFunctor ℚ
  refine ⟨ofHom ℚ f, coefficientFunctorHomLinearEquiv ℚ B A (inv (F.map f)), ?_, ?_, h⟩
  · rw [← coefficientFunctorHomLinearEquiv_map ℚ f, ← coefficientFunctorHomLinearEquiv_comp,
      IsIso.hom_inv_id, coefficientFunctorHomLinearEquiv_id]
  · rw [← coefficientFunctorHomLinearEquiv_map ℚ f, ← coefficientFunctorHomLinearEquiv_comp,
      IsIso.inv_hom_id, coefficientFunctorHomLinearEquiv_id]

end TauCeti.AlgebraicGeometry.AbelianVariety
