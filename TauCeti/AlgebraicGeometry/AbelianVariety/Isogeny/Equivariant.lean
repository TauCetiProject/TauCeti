/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Equivariant
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsion
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Criteria

/-!
# Equivariantly isogenous actions

Let a `ℚ`-algebra `E` act on abelian varieties `A` and `B` through their rational endomorphism
algebras, by `ιA : E →ₐ[ℚ] End0 A` and `ιB : E →ₐ[ℚ] End0 B`. The actions are equivariantly
isogenous when some homomorphism `f : A → B` with rational coefficients is invertible with
rational coefficients and intertwines them. This is the notion of an `E`-equivariant `ℚ`-isogeny
with rational coefficients: an isogeny becomes invertible with rational coefficients, so every
native isogeny whose rational image is equivariant makes the two actions equivariantly isogenous
(`AbelianVariety.IsIsogeny.equivariantlyIsogenous`). Conversely, clearing the denominators of an
equivariant rational isomorphism gives an equivariant native isogeny
(`AbelianVariety.equivariantlyIsogenous_iff_exists_isIsogeny`), so equivariantly isogenous abelian
varieties have the same dimension.

Equivariant isogeny is an equivalence relation on actions. It is the relation up to which an
abelian variety of `GL₂`-type is compared with a power of an abelian variety of `GL₂`-type over a
subfield, in Ribet's definition of primitive abelian varieties of `GL₂`-type.

An isogeny `f : A ⟶ B` intertwines a rational endomorphism `α` of `A` exactly with its image under
the algebra equivalence `End⁰(A) ≃ End⁰(B)` that `f` induces
(`AbelianVariety.IsIsogeny.intertwines_iff_end0AlgEquiv_eq`).

## Main declarations

* `AbelianVariety.IsIsogeny.intertwines_iff_end0AlgEquiv_eq`: an isogeny intertwines `α` and `β`
  exactly when `AbelianVariety.IsIsogeny.end0AlgEquiv` takes `α` to `β`.
* `AbelianVariety.EquivariantlyIsogenous ιA ιB`: some rational isomorphism intertwines `ιA`
  and `ιB`.
* `AbelianVariety.EquivariantlyIsogenous.refl`, `.symm` and `.trans`: it is an equivalence
  relation.
* `AbelianVariety.equivariantlyIsogenous_of_subsingleton_end0`: any two actions on abelian
  varieties with zero rational endomorphism algebras are equivariantly isogenous.
* `AbelianVariety.IsIsogeny.equivariantlyIsogenous`: an isogeny with equivariant rational image
  makes the two actions equivariantly isogenous.
* `AbelianVariety.equivariantlyIsogenous_iff_exists_isIsogeny`: the actions are equivariantly
  isogenous exactly when some native isogeny has equivariant rational image.
* `AbelianVariety.EquivariantlyIsogenous.dim_eq`: equivariantly isogenous abelian varieties have the
  same dimension.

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

/-- An isogeny `f` intertwines a rational endomorphism `α` of its source with `β` exactly when `β`
is the image of `α` under `AbelianVariety.IsIsogeny.end0AlgEquiv`: with rational coefficients,
`hf.end0AlgEquiv α` is the unique `β` with `α ≫ f = f ≫ β`. -/
theorem IsIsogeny.intertwines_iff_end0AlgEquiv_eq {f : A ⟶ B} (hf : IsIsogeny f) {α : End0 A}
    {β : End0 B} : Intertwines (ofHom ℚ f) α β ↔ hf.end0AlgEquiv α = β := by
  have := hf.isIso_coefficientFunctor_map ℚ
  rw [hf.end0AlgEquiv_def, ← homLinearEquiv_coefficientIso_hom ℚ f]
  exact intertwines_iff_coefficientEndAlgEquiv_eq _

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

/-- Any two actions on abelian varieties with zero rational endomorphism algebras are
equivariantly isogenous, through the zero homomorphisms. -/
lemma equivariantlyIsogenous_of_subsingleton_end0 [Subsingleton (End0 A)] [Subsingleton (End0 B)]
    (ιA : E →ₐ[ℚ] End0 A) (ιB : E →ₐ[ℚ] End0 B) : EquivariantlyIsogenous ιA ιB := by
  have (Z : AbelianVariety K) [Subsingleton (End0 Z)] : Subsingleton (CoefficientHom ℚ Z Z) :=
    (endEquiv ℚ Z).injective.subsingleton
  exact equivariantlyIsogenous_iff.mpr
    ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _, isEquivariant_zero _ _⟩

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

/-- **Equivariant isogenies.** Two actions are equivariantly isogenous exactly when some native
isogeny `f : A ⟶ B` has equivariant rational image. -/
theorem equivariantlyIsogenous_iff_exists_isIsogeny {ιA : E →ₐ[ℚ] End0 A}
    {ιB : E →ₐ[ℚ] End0 B} :
    EquivariantlyIsogenous ιA ιB ↔ ∃ f : A ⟶ B, IsIsogeny f ∧ IsEquivariant (ofHom ℚ f) ιA ιB := by
  refine ⟨fun ⟨f, g, hfg, hgf, hf⟩ ↦ ?_, fun ⟨f, hf, h⟩ ↦ hf.equivariantlyIsogenous h⟩
  -- Clear the denominators of `f` and of its rational inverse `g`.
  obtain ⟨m, f₀, hm, hf₀⟩ := exists_zsmul_eq_ofHom f
  obtain ⟨m', g₀, hm', hg₀⟩ := exists_zsmul_eq_ofHom g
  have hcomp {X Y : AbelianVariety K} {u : CoefficientHom ℚ X Y} {v : CoefficientHom ℚ Y X}
      {k l : ℤ} {u₀ : X ⟶ Y} {v₀ : Y ⟶ X} (huv : comp u v = id ℚ X) (hu : k • u = ofHom ℚ u₀)
      (hv : l • v = ofHom ℚ v₀) : u₀ ≫ v₀ = mulBy X (k * l) := by
    refine ofHom_injective ?_
    rw [← comp_ofHom, ← hu, ← hv, ofHom_mulBy, map_zsmul, map_zsmul, LinearMap.smul_apply, huv,
      smul_smul, mul_comm]
  -- `f₀` composes with `g₀` on both sides to multiplication by `m * m'`, which is an isogeny.
  have h₁ := isIsogeny_mulBy A (mul_ne_zero hm hm')
  have h₂ := isIsogeny_mulBy B (mul_ne_zero hm hm')
  rw [← hcomp hfg hf₀ hg₀] at h₁
  rw [mul_comm, ← hcomp hgf hg₀ hf₀] at h₂
  refine ⟨f₀, ?_, ?_⟩
  · rcases le_total B.dim A.dim with hle | hle
    · exact ((isIsogeny_comp_iff f₀ g₀ hle).mp h₁).1
    · exact ((isIsogeny_comp_iff g₀ f₀ hle).mp h₂).2
  · rw [← hf₀, ← Int.cast_smul_eq_zsmul ℚ]
    exact hf.smul _

/-- Equivariantly isogenous abelian varieties have the same dimension. -/
theorem EquivariantlyIsogenous.dim_eq {ιA : E →ₐ[ℚ] End0 A} {ιB : E →ₐ[ℚ] End0 B}
    (h : EquivariantlyIsogenous ιA ιB) : A.dim = B.dim :=
  let ⟨_, hf, _⟩ := equivariantlyIsogenous_iff_exists_isIsogeny.mp h
  hf.dim_eq

end TauCeti.AlgebraicGeometry.AbelianVariety
