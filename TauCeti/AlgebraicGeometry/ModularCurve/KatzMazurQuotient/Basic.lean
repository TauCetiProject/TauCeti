/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Inertia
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

The action of `H` is **free** (`ModuliProblem.ActsFreely`) when a `𝒫`-structure on an elliptic curve
over a nonempty base is fixed only by the identity. The restriction to nonempty bases is necessary:
over the empty base a moduli problem such as `[Γ(N)]` has exactly one structure, which every element
fixes. Freeness in this sense says that `H` acts on every representing scheme `𝒫_{E/S}` with trivial
inertia groups (`ModuliProblem.ActsFreely.inertia_schemeAction_eq_bot`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.ActsFreely ρ`: the action `ρ` on a moduli problem is
  free.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData P P' H`: data exhibiting `𝒫'` as
  the quotient of `𝒫` by an action of `H`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.existsUnique_comp_eq_of_isCategoricalQuotient_mapRep`: a
  morphism which is the categorical quotient by `H` on every representing scheme has the universal
  property of the quotient among relatively representable moduli problems.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 7.1.2 and 7.1.3.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.SchemeInertia

universe u w

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {P P' : ModuliProblem B} {H : Type w}

section Monoid

variable [Monoid H]

/-- An action of a group `H` on a moduli problem `𝒫` is **free** when a `𝒫`-structure on an object
of `Ell/B` with nonempty base is fixed only by the identity of `H`. -/
def ActsFreely (ρ : H →* Aut P) : Prop :=
  ∀ ⦃X : EllObj B⦄, Nonempty X.base → ∀ (h : H) (α : P.obj (op X)),
    (ρ h).asIso.hom.app (op X) α = α → h = 1

/-- The defining condition of `ActsFreely`. -/
theorem actsFreely_iff {ρ : H →* Aut P} : ActsFreely ρ ↔ ∀ ⦃X : EllObj B⦄, Nonempty X.base →
    ∀ (h : H) (α : P.obj (op X)), (ρ h).asIso.hom.app (op X) α = α → h = 1 :=
  Iff.rfl

/-- The restriction of a free action along an injective homomorphism, for instance to a subgroup, is
free. -/
theorem ActsFreely.comp {ρ : H →* Aut P} (hρ : ActsFreely ρ) {K : Type*} [Monoid K]
    {f : K →* H} (hf : Function.Injective f) : ActsFreely (ρ.comp f) :=
  fun _ hX k α hk ↦ hf ((hρ hX (f k) α hk).trans (map_one f).symm)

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

/-- **The universal property of a quotient computed on representing schemes**: if `q : 𝒫 ⟶ 𝒫'` is a
categorical quotient by `H` on every representing scheme, every `H`-invariant morphism from `𝒫` to a
relatively representable moduli problem factors uniquely through `q`. -/
theorem existsUnique_comp_eq_of_isCategoricalQuotient_mapRep {P'' : ModuliProblem B}
    (D'' : P''.RelRepData) (φ : P ⟶ P'') (hφ : ∀ h : H, (ρ h).asIso.hom ≫ φ = φ) :
    ∃! ψ : P' ⟶ P'', q ≫ ψ = φ := by
  have hinv (X : EllObj B) (h : H) :
      (D.schemeAction ρ X h).asIso.hom ≫ (D.mapRep D'' φ X).left = (D.mapRep D'' φ X).left := by
    rw [RelRepData.schemeAction_asIso_hom, ← Over.comp_left, RelRepData.mapRep_comp_mapRep, hφ]
  let η (X : EllObj B) : D'.rep X ⟶ D''.rep X :=
    Over.homMk ((hq X).desc _ (hinv X))
      ((hq X).hom_ext (by rw [(hq X).comp_desc_assoc, Over.w, Over.w]))
  have hη (X : EllObj B) : D.mapRep D' q X ≫ η X = D.mapRep D'' φ X :=
    Over.OverMorphism.ext ((hq X).comp_desc _ (hinv X))
  refine ⟨RelRepData.homOfRep D' D'' η fun X Y f ↦ ?_, ?_, fun ψ hψ ↦ ?_⟩
  · refine (hq X).hom_ext ?_
    rw [← RelRepData.repBaseChange_mapRep_left_assoc, ← Over.comp_left, hη,
      RelRepData.repBaseChange_mapRep_left, ← Category.assoc, ← Over.comp_left, hη]
  · refine RelRepData.hom_ext_mapRep (D := D) (D' := D'') fun X ↦ ?_
    rw [← RelRepData.mapRep_comp_mapRep (D' := D'), RelRepData.mapRep_homOfRep, hη]
  · refine RelRepData.hom_ext_mapRep (D := D') (D' := D'') fun X ↦ Over.OverMorphism.ext ?_
    rw [RelRepData.mapRep_homOfRep]
    exact (hq X).eq_desc _ (by rw [← Over.comp_left, RelRepData.mapRep_comp_mapRep, hψ])

end UniversalProperty

end Monoid

/-- A free action on a moduli problem induces actions with **trivial inertia groups** on its
representing schemes: an element of the inertia group of a point `x` of `𝒫_{E/S}` fixes the
`𝒫`-structure over the residue field of `x` which `x` classifies. -/
theorem ActsFreely.inertia_schemeAction_eq_bot [Group H] {ρ : H →* Aut P}
    (hρ : ActsFreely ρ) (D : P.RelRepData) (X : EllObj B) (x : (D.rep X).left) :
    inertia (D.schemeAction ρ X) x = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun h hh ↦ ?_
  rw [mem_inertia, RelRepData.schemeAction_asIso_hom] at hh
  let t : Over.mk ((D.rep X).left.fromSpecResidueField x ≫ (D.rep X).hom) ⟶ D.rep X :=
    Over.homMk ((D.rep X).left.fromSpecResidueField x)
  have ht : t ≫ D.mapRep D (ρ h).asIso.hom X = t := Over.OverMorphism.ext hh
  refine hρ (X := X.baseChangeFunctor.obj (Over.mk _)) ?_ h ((D.representableBy X).homEquiv t) ?_
  · simp only [EllObj.baseChangeFunctor_obj_base, Over.mk_left]
    infer_instance
  · rw [← RelRepData.homEquiv_comp_mapRep, ht]

end TauCeti.AlgebraicGeometry.ModuliProblem
