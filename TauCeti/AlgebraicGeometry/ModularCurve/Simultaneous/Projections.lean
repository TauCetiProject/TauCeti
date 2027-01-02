/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Basic
import TauCeti.CategoryTheory.Yoneda

/-!
# Forgetful projections between simultaneous moduli schemes

If a moduli problem `𝒬` is relatively representable and `𝒫` and `(𝒬, 𝒫)` are represented by
elliptic families, the map forgetting the `𝒬`-structure is, up to isomorphism, the representing
morphism of `𝒬` over the universal `𝒫`-family. Thus every isomorphism-invariant property of that
representing morphism holds for the forgetful map. In particular, a finite étale rigidifying
problem gives finite étale projections from the scheme of two rigidifications to the scheme of
one rigidification. This conclusion does not require rigidity of `𝒫`; rigidity is used separately
to make the pair of projections a monomorphism.

Two representable, relatively representable problems `δ₁` and `δ₂`, represented by `U₁` and
`U₂`, admit a span `U₁ ⟵ V ⟶ U₂` in `Ell/B` whose morphisms of bases have the isomorphism-invariant
properties of the representing morphisms of `δ₂` and `δ₁` respectively
(`TauCeti.AlgebraicGeometry.ModuliProblem.exists_span_of_representableBy`). The proof takes for `V`
the object representing `(δ₂, δ₁)`, though the statement does not record this. This is how
properties of simultaneous moduli schemes are shown not to depend on the choice of rigidifier.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4,
  proof of Theorem 4.7.0.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

namespace RelRepData

variable {B : Scheme.{u}} {P Q : ModuliProblem B} (D : Q.RelRepData)
  {U V : EllObj B} (R : P.RepresentableBy U) (S : (Q ⊗ P).RepresentableBy V)

/-- Under the canonical comparison of representing families, forgetting the first structure is
exactly the projection from the relative representing scheme. -/
theorem eq_uniqueUpToIso_hom_comp_baseChangeFunctorHom (a : V ⟶ U)
    (ha : R.homEquiv a = (S.homEquiv (𝟙 V)).2) :
    a = (S.uniqueUpToIso (D.tensorRepresentableBy R)).hom ≫
      U.baseChangeFunctorHom (D.rep U) := by
  apply R.homEquiv.injective
  rw [ha]
  have h := congrArg Prod.snd (S.homEquiv_uniqueUpToIso_hom (D.tensorRepresentableBy R))
  simpa only [tensorRepresentableBy_homEquiv] using h.symm

/-- A forgetful projection from a simultaneous moduli scheme has every isomorphism-invariant
property of the relative representing morphism for the forgotten structure. No stability under
composition or base change is needed. -/
theorem mem_base_of_forget_fst {W : MorphismProperty Scheme.{u}} [W.RespectsIso]
    (a : V ⟶ U) (ha : R.homEquiv a = (S.homEquiv (𝟙 V)).2)
    (h : W (D.rep U).hom) : W a.base := by
  rw [D.eq_uniqueUpToIso_hom_comp_baseChangeFunctorHom R S a ha, EllObj.comp_base,
    EllObj.baseChangeFunctorHom_base]
  exact (W.cancel_left_of_respectsIso _ _).mpr h

section Swap

variable {U V : EllObj B} (R : P.RepresentableBy U) (S : (P ⊗ Q).RepresentableBy V)

/-- Forgetting the second structure has every isomorphism-invariant property of its relative
representing morphism. -/
theorem mem_base_of_forget_snd {W : MorphismProperty Scheme.{u}} [W.RespectsIso]
    (a : V ⟶ U) (ha : R.homEquiv a = (S.homEquiv (𝟙 V)).1)
    (h : W (D.rep U).hom) : W a.base := by
  apply D.mem_base_of_forget_fst R (S.ofIso (β_ P Q)) a _ h
  simpa only [Functor.RepresentableBy.ofIso_homEquiv_apply,
    Functor.Monoidal.braiding_hom_app_apply] using ha

end Swap

section Triple

variable {Q₁ Q₂ : ModuliProblem B} {V V₁ V₂ : EllObj B}
  (S : (P ⊗ (Q₁ ⊗ Q₂)).RepresentableBy V)
  (R₁ : (P ⊗ Q₁).RepresentableBy V₁) (R₂ : (P ⊗ Q₂).RepresentableBy V₂)

/-- Forgetting the last structure in a triple has the properties of the relative representing
morphism of that structure over the universal family with the first two structures. -/
theorem mem_base_of_forget_right (D₂ : Q₂.RelRepData)
    {W : MorphismProperty Scheme.{u}} [W.RespectsIso] (a₁ : V ⟶ V₁)
    (ha₁ : R₁.homEquiv a₁ = (P ◁ fst Q₁ Q₂).app (op V) (S.homEquiv (𝟙 V)))
    (h : W (D₂.rep V₁).hom) : W a₁.base := by
  apply D₂.mem_base_of_forget_snd R₁ (S.ofIso (α_ P Q₁ Q₂).symm) a₁ _ h
  simpa only [Functor.RepresentableBy.ofIso_homEquiv_apply, Iso.symm_hom,
    Functor.Monoidal.associator_inv_app_apply, Functor.Monoidal.whiskerLeft_app_apply,
    Functor.Monoidal.fst_app_apply] using ha₁

/-- Forgetting the middle structure in a triple has the properties of its relative representing
morphism over the universal family with the first and last structures. -/
theorem mem_base_of_forget_middle (D₁ : Q₁.RelRepData)
    {W : MorphismProperty Scheme.{u}} [W.RespectsIso] (a₂ : V ⟶ V₂)
    (ha₂ : R₂.homEquiv a₂ = (P ◁ snd Q₁ Q₂).app (op V) (S.homEquiv (𝟙 V)))
    (h : W (D₁.rep V₂).hom) : W a₂.base := by
  apply D₁.mem_base_of_forget_right
    (S.ofIso (whiskerLeftIso P (β_ Q₁ Q₂))) R₂ a₂ _ h
  -- `whiskerLeft_app_apply` and `fst_app_apply` no longer match once their argument is
  -- simplified to a literal tuple, so they rewrite top-down (`↓`)
  simpa only [↓Functor.Monoidal.whiskerLeft_app_apply, ↓Functor.Monoidal.fst_app_apply,
    Functor.RepresentableBy.ofIso_homEquiv_apply, whiskerLeftIso_hom,
    Functor.Monoidal.braiding_hom_app_apply, Functor.Monoidal.snd_app_apply] using ha₂

end Triple

end RelRepData

variable {B : Scheme.{u}}

/-- **Two representable problems are dominated by a common object.** Let `δ₁` and `δ₂` be
relatively representable moduli problems represented by `U₁` and `U₂`. There are an object `V` of
`Ell/B` and arrows `a₁ : V ⟶ U₁` and `a₂ : V ⟶ U₂` such that the morphism of bases of `a₁` has
every isomorphism-invariant property which the representing morphisms of `δ₂` have, and that of
`a₂` every one which those of `δ₁` have. The proof takes for `V` the object representing
`(δ₂, δ₁)`, with the arrows forgetting one of the two structures; the statement does not record
this. -/
theorem exists_span_of_representableBy {Q₁ Q₂ : ModuliProblem B} {U₁ U₂ : EllObj B}
    (R₁ : Q₁.RepresentableBy U₁) (R₂ : Q₂.RepresentableBy U₂) (D₁ : Q₁.RelRepData)
    (D₂ : Q₂.RelRepData) :
    ∃ (V : EllObj B) (a₁ : V ⟶ U₁) (a₂ : V ⟶ U₂),
      ∀ (W : MorphismProperty Scheme.{u}) [W.RespectsIso],
        (D₂.HasProperty W → W a₁.base) ∧ (D₁.HasProperty W → W a₂.base) := by
  -- `V = U₁` base changed to `δ₂_{U₁}` represents `(δ₂, δ₁)`
  let S := D₂.tensorRepresentableBy R₁
  refine ⟨_, U₁.baseChangeFunctorHom (D₂.rep U₁), R₂.homEquiv.symm (S.homEquiv (𝟙 _)).1,
    fun W _ ↦ ⟨fun h ↦ ?_, fun h ↦
      D₁.mem_base_of_forget_snd R₂ S _ (R₂.homEquiv.apply_symm_apply _)
        (D₁.hasProperty_iff.mp h U₂)⟩⟩
  rw [EllObj.baseChangeFunctorHom_base]
  exact D₂.hasProperty_iff.mp h U₁

end TauCeti.AlgebraicGeometry.ModuliProblem
