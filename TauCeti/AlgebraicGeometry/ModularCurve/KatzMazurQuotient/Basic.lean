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
of `𝒫/H` among relatively representable moduli problems is not part of the definition; it is proved
in `TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.UniversalProperty`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData P P' H`: data exhibiting `𝒫'` as
  the quotient of `𝒫` by an action of `H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.restrict`: the restriction of a
  quotient along a morphism of base schemes over which condition Q2 persists.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.asIso_hom_comp_eq_of_isCategoricalQuotient_mapRep`: a
  morphism which is the categorical quotient by `H` on every representing scheme is `H`-invariant.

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

namespace KatzMazurQuotientData

variable {B' : Scheme.{u}} (K : KatzMazurQuotientData P P' H) (p : B' ⟶ B)
  (h : ∀ ⦃Q : ModuliProblem B'⦄ ⦃U : EllObj B'⦄ (_ : Q.RepresentableBy U) (DQ : Q.RelRepData),
    DQ.HasProperty @Etale → DQ.HasProperty @Surjective →
      CategoryTheory.IsCategoricalQuotient (K.relRep.schemeAction K.act ((EllObj.map p).obj U))
        (K.relRep.mapRep K.relRep' K.q ((EllObj.map p).obj U)).left)

/-- **Restriction of a Katz–Mazur quotient** along a morphism `p : B' ⟶ B`. Condition Q1 passes to
the restrictions of `𝒫` and `𝒫/H` to `Ell/B'`. Condition Q2 does not in general, and is the
hypothesis `h`: over every `U` representing a moduli problem étale and surjective over `Ell/B'`, the
morphism `𝒫_U ⟶ (𝒫/H)_U` is the categorical quotient by `H`. -/
noncomputable def restrict : KatzMazurQuotientData (P.restrict p) (P'.restrict p) H where
  q := Functor.whiskerLeft (EllObj.map p).op K.q
  act := restrictAction p K.act
  relRep := K.relRep.restrict p
  relRep' := K.relRep'.restrict p
  act_asIso_hom_comp_q x := by
    rw [restrictAction_asIso_hom, ← Functor.whiskerLeft_comp, act_asIso_hom_comp_q]
  isCategoricalQuotient_of_representableBy _ U R DQ he hs := by
    rw [RelRepData.schemeAction_restrict, RelRepData.mapRep_restrict]
    exact h R DQ he hs

/-- The quotient morphism of `K.restrict p h` is the restriction of that of `K`. -/
@[simp]
theorem restrict_q : (K.restrict p h).q = Functor.whiskerLeft (EllObj.map p).op K.q :=
  (rfl)

/-- The action of `K.restrict p h` is the restriction of that of `K`. -/
@[simp]
theorem restrict_act : (K.restrict p h).act = restrictAction p K.act :=
  (rfl)

/-- The representing schemes of the restriction of `𝒫` in `K.restrict p h` are those of `𝒫`. -/
@[simp]
theorem restrict_relRep : (K.restrict p h).relRep = K.relRep.restrict p :=
  (rfl)

/-- The representing schemes of the restriction of `𝒫/H` in `K.restrict p h` are those of `𝒫/H`. -/
@[simp]
theorem restrict_relRep' : (K.restrict p h).relRep' = K.relRep'.restrict p :=
  (rfl)

end KatzMazurQuotientData

variable {ρ : H →* Aut P} {D : P.RelRepData} {D' : P'.RelRepData} {q : P ⟶ P'}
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

end Monoid

end TauCeti.AlgebraicGeometry.ModuliProblem
