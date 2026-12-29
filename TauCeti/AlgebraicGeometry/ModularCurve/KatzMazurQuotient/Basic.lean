/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rep
public import TauCeti.CategoryTheory.Aut.CategoricalQuotient

/-!
# Katz–Mazur quotients of moduli problems by finite groups

Let `𝒫` be a relatively representable moduli problem over `Ell/B` with an action of a group `H`.
Following Katz and Mazur (7.1.2), a morphism `q : 𝒫 ⟶ 𝒫'` to a relatively representable moduli
problem exhibits `𝒫'` as the quotient `𝒫/H` when

* **Q1**: `q` is `H`-invariant, that is, `q` is equivariant for the trivial action on `𝒫'`;
* **Q2**: for every moduli problem `δ` which is represented by an object `U` of `Ell/B` and is étale
  and surjective over `Ell/B`, the morphism `𝕄(𝒫, δ) = 𝒫_U ⟶ 𝒫'_U = 𝕄(𝒫', δ)` induced by `q` is the
  categorical quotient of the scheme `𝒫_U` by `H`.

These are the conditions recorded by `ModuliProblem.KatzMazurQuotientData`. The universal property
of `𝒫/H` among moduli problems is not part of the definition.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData P P' H`: data exhibiting `𝒫'` as
  the quotient of `𝒫` by an action of `H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.descOfIsCategoricalQuotient`: the factorisation of an
  invariant morphism through a morphism which is the categorical quotient on every representing
  scheme.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isoOfIsCategoricalQuotient`: two such quotients of `𝒫` by
  the same action are isomorphic.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.existsUnique_comp_eq_of_isCategoricalQuotient_mapRep`: a
  morphism which is the categorical quotient by `H` on every representing scheme has the universal
  property of the quotient among relatively representable moduli problems.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 7.1.2 and 7.1.3.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u w

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {P P' : ModuliProblem B} {H : Type w}

section Monoid

variable [Monoid H]

variable (P P' H) in
/-- Data exhibiting the moduli problem `𝒫'` as the **quotient `𝒫/H`** of `𝒫` by an action of `H`, in
the sense of Katz and Mazur (7.1.2): an `H`-invariant morphism `q : 𝒫 ⟶ 𝒫'` of relatively
representable moduli problems such that, for every representable étale surjective moduli problem
`δ`, the induced morphism `𝕄(𝒫, δ) ⟶ 𝕄(𝒫', δ)` is the categorical quotient by `H` in schemes. -/
structure KatzMazurQuotientData where
  /-- The quotient morphism `𝒫 ⟶ 𝒫'`. -/
  q : P ⟶ P'
  /-- The action of `H` on `𝒫`. -/
  act : H →* Aut P
  /-- Relative-representability data for `𝒫`. -/
  relRep : P.RelRepData
  /-- Relative-representability data for `𝒫'`. -/
  relRep' : P'.RelRepData
  /-- Condition Q1: the quotient morphism is `H`-invariant. -/
  act_asIso_hom_comp_q (h : H) : (act h).asIso.hom ≫ q = q
  /-- Condition Q2: over every object `U` of `Ell/B` representing a moduli problem which is étale
  and surjective over `Ell/B`, the morphism `𝒫_U ⟶ 𝒫'_U` is the categorical quotient by `H`. -/
  isCategoricalQuotient_of_representableBy ⦃Q : ModuliProblem B⦄ ⦃U : EllObj B⦄
    (_ : Q.RepresentableBy U) (DQ : Q.RelRepData) (_ : DQ.HasProperty @Etale)
    (_ : DQ.HasProperty @Surjective) :
    CategoryTheory.IsCategoricalQuotient (relRep.schemeAction act U)
      (relRep.mapRep relRep' q U).left

attribute [reassoc (attr := simp)] KatzMazurQuotientData.act_asIso_hom_comp_q

section UniversalProperty

variable {P'' : ModuliProblem B} {ρ : H →* Aut P} {D : P.RelRepData} {D' : P'.RelRepData}
  {q : P ⟶ P'}
  (hq : ∀ X : EllObj B, CategoryTheory.IsCategoricalQuotient (D.schemeAction ρ X)
    (D.mapRep D' q X).left)

include hq

/-- A morphism of moduli problems which is a categorical quotient by `H` on every representing
scheme is `H`-invariant. -/
theorem asIso_hom_comp_eq_of_isCategoricalQuotient_mapRep (h : H) : (ρ h).asIso.hom ≫ q = q := by
  refine RelRepData.hom_ext_mapRep (D := D) (D' := D') fun X ↦ ?_
  rw [← RelRepData.mapRep_comp_mapRep (D' := D)]
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, ← RelRepData.schemeAction_asIso_hom]
  exact (hq X).asIso_hom_comp h

/-- Morphisms from a quotient computed on representing schemes to a relatively representable moduli
problem are equal when their composites with the quotient morphism are. -/
theorem hom_ext_of_isCategoricalQuotient_mapRep (D'' : P''.RelRepData) {a b : P' ⟶ P''}
    (hab : q ≫ a = q ≫ b) : a = b := by
  refine RelRepData.hom_ext_mapRep (D := D') (D' := D'') fun X ↦ Over.OverMorphism.ext ?_
  refine (hq X).hom_ext ?_
  rw [← Over.comp_left, ← Over.comp_left, RelRepData.mapRep_comp_mapRep,
    RelRepData.mapRep_comp_mapRep, hab]

/-- The factorisation, over an object `X` of `Ell/B`, of the morphism of representing schemes
induced by an invariant morphism. -/
private noncomputable def repDesc (D'' : P''.RelRepData) (φ : P ⟶ P'')
    (hφ : ∀ h : H, (ρ h).asIso.hom ≫ φ = φ) (X : EllObj B) : D'.rep X ⟶ D''.rep X :=
  Over.homMk ((hq X).desc _ fun h ↦ RelRepData.schemeAction_asIso_hom_comp_mapRep_left (hφ h) X)
    ((hq X).hom_ext (by rw [(hq X).comp_desc_assoc, Over.w, Over.w]))

private theorem mapRep_comp_repDesc (D'' : P''.RelRepData) (φ : P ⟶ P'')
    (hφ : ∀ h : H, (ρ h).asIso.hom ≫ φ = φ) (X : EllObj B) :
    D.mapRep D' q X ≫ repDesc hq D'' φ hφ X = D.mapRep D'' φ X :=
  Over.OverMorphism.ext ((hq X).comp_desc _ _)

/-- The **factorisation of an invariant morphism** `φ : 𝒫 ⟶ 𝒫''` to a relatively representable
moduli problem through a morphism `q : 𝒫 ⟶ 𝒫'` which is a categorical quotient by `H` on every
representing scheme (`comp_descOfIsCategoricalQuotient`). -/
noncomputable def descOfIsCategoricalQuotient (D'' : P''.RelRepData) (φ : P ⟶ P'')
    (hφ : ∀ h : H, (ρ h).asIso.hom ≫ φ = φ) : P' ⟶ P'' :=
  RelRepData.homOfRep D' D'' (repDesc hq D'' φ hφ) fun X Y f ↦ by
    refine (hq X).hom_ext ?_
    rw [← RelRepData.repBaseChange_mapRep_left_assoc, ← Over.comp_left, mapRep_comp_repDesc,
      RelRepData.repBaseChange_mapRep_left, ← Category.assoc, ← Over.comp_left,
      mapRep_comp_repDesc]

/-- The factorisation of an invariant morphism composes with the quotient to that morphism. -/
@[reassoc (attr := simp)]
theorem comp_descOfIsCategoricalQuotient (D'' : P''.RelRepData) (φ : P ⟶ P'')
    (hφ : ∀ h : H, (ρ h).asIso.hom ≫ φ = φ) :
    q ≫ descOfIsCategoricalQuotient hq D'' φ hφ = φ := by
  refine RelRepData.hom_ext_mapRep (D := D) (D' := D'') fun X ↦ ?_
  rw [← RelRepData.mapRep_comp_mapRep (D' := D'), descOfIsCategoricalQuotient,
    RelRepData.mapRep_homOfRep, mapRep_comp_repDesc]

/-- **The universal property of a quotient computed on representing schemes**: if `q : 𝒫 ⟶ 𝒫'` is a
categorical quotient by `H` on every representing scheme, every `H`-invariant morphism from `𝒫` to a
relatively representable moduli problem factors uniquely through `q`. -/
theorem existsUnique_comp_eq_of_isCategoricalQuotient_mapRep (D'' : P''.RelRepData) (φ : P ⟶ P'')
    (hφ : ∀ h : H, (ρ h).asIso.hom ≫ φ = φ) : ∃! ψ : P' ⟶ P'', q ≫ ψ = φ :=
  ⟨descOfIsCategoricalQuotient hq D'' φ hφ, comp_descOfIsCategoricalQuotient hq D'' φ hφ,
    fun _ hψ ↦ hom_ext_of_isCategoricalQuotient_mapRep hq D''
      (hψ.trans (comp_descOfIsCategoricalQuotient hq D'' φ hφ).symm)⟩

end UniversalProperty

section Uniqueness

variable {P'' : ModuliProblem B} {ρ : H →* Aut P} {D : P.RelRepData} {D' : P'.RelRepData}
  {D'' : P''.RelRepData} {q : P ⟶ P'} {q' : P ⟶ P''}
  (hq : ∀ X : EllObj B, CategoryTheory.IsCategoricalQuotient (D.schemeAction ρ X)
    (D.mapRep D' q X).left)
  (hq' : ∀ X : EllObj B, CategoryTheory.IsCategoricalQuotient (D.schemeAction ρ X)
    (D.mapRep D'' q' X).left)

/-- **Uniqueness of quotients computed on representing schemes**: two morphisms from `𝒫` which are
categorical quotients by the same action on every representing scheme have isomorphic targets, by
the unique isomorphism compatible with them (`comp_isoOfIsCategoricalQuotient_hom`). -/
noncomputable def isoOfIsCategoricalQuotient : P' ≅ P'' where
  hom := descOfIsCategoricalQuotient hq D'' q'
    (asIso_hom_comp_eq_of_isCategoricalQuotient_mapRep hq')
  inv := descOfIsCategoricalQuotient hq' D' q
    (asIso_hom_comp_eq_of_isCategoricalQuotient_mapRep hq)
  hom_inv_id := hom_ext_of_isCategoricalQuotient_mapRep hq D' (by simp)
  inv_hom_id := hom_ext_of_isCategoricalQuotient_mapRep hq' D'' (by simp)

/-- The first quotient morphism followed by the comparison isomorphism is the second. -/
@[reassoc (attr := simp)]
theorem comp_isoOfIsCategoricalQuotient_hom : q ≫ (isoOfIsCategoricalQuotient hq hq').hom = q' :=
  comp_descOfIsCategoricalQuotient hq D'' q' _

/-- The second quotient morphism followed by the inverse of the comparison isomorphism is the
first. -/
@[reassoc (attr := simp)]
theorem comp_isoOfIsCategoricalQuotient_inv : q' ≫ (isoOfIsCategoricalQuotient hq hq').inv = q :=
  comp_descOfIsCategoricalQuotient hq' D' q _

end Uniqueness

end Monoid

end TauCeti.AlgebraicGeometry.ModuliProblem
