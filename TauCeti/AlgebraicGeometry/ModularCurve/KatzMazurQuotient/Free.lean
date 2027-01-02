/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.FiniteEtale
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Sections
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.FreeLocus
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Lifts
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.OverBase
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Quotients of moduli problems by free actions of finite groups

Let `𝒫` be a relatively representable moduli problem, affine over `Ell/B`, and let a finite group
`H` act freely on `𝒫` (`ModuliProblem.ActsFreely`). This file constructs the quotient `𝒫/H`
(`ModuliProblem.freeQuotient`), which is the free case of Katz and Mazur 7.1.3.

For `X = (E/S)`, the group `H` acts on the scheme `𝒫_{E/S}`, affine over `S`, with trivial inertia
groups, so `𝒫_{E/S} ⟶ 𝒫_{E/S}/H` is a finite étale `H`-torsor and its formation commutes with base
change (`InvariantQuotient.isPullback_map_of_forall_inertia_eq_bot`). Hence the schemes `𝒫_{E/S}/H`
form a cartesian family over `Ell/B`, and `𝒫/H` is the moduli problem of its sections
(`ModuliProblem.ofCartesianFamily`). By construction it is represented over `X` by `𝒫_{E/S}/H`, for
every `X` and not only for those representing a rigidifying problem. No hypothesis on `B` or on the
order of `H` is needed, and no rigidifying moduli problem is used.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.freeQuotient hD hρ`: the quotient `𝒫/H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.freeQuotientRelRepData hD hρ`: its representing schemes
  `𝒫_{E/S}/H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.freeQuotientπ hD hρ`: the projection `𝒫 ⟶ 𝒫/H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.katzMazurQuotientDataOfFree hD hρ`: `𝒫/H` is a
  Katz–Mazur quotient. In particular it has the universal property of
  `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.existsUnique_desc`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.katzMazurQuotientDataOfFreeRestrict hD hρ p`: the
  restriction of `𝒫/H` along `p : B' ⟶ B` is the Katz–Mazur quotient of the restriction of `𝒫`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.isCategoricalQuotient_mapRep_freeQuotientπ`: for every
  `(E/S)`, the morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is the categorical quotient by `H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.etale_mapRep_freeQuotientπ_left`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.isFinite_mapRep_freeQuotientπ_left`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.isPullback_mapRep_freeQuotientπ_left`: the morphism
  `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is a finite étale `H`-torsor.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isFppfQuotient_freeQuotientπ`: the projection
  exhibits `𝒫/H` as the fppf quotient of `𝒫` by `H`.
* `𝒫/H` is affine over `Ell/B`, and inherits from `𝒫` the properties of being locally of finite
  type, locally of finite presentation, étale, finite, or surjective over `Ell/B`
  (`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_freeQuotientRelRepData`, and similarly
  for the others), or any property of affine morphisms which descends along étale surjections of the
  source
  (`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_freeQuotientRelRepData_of_descends`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 7.1.2 and 7.1.3.
* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé V, §§1–2.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.SchemeInertia

universe u w

namespace TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData

variable {B : Scheme.{u}} {P : ModuliProblem B} {H : Type w} [Group H]
  {D : P.RelRepData} (ρ : H →* Aut P) (hD : D.HasProperty @IsAffineHom)

include hD in
/-- If `𝒫` is affine over `Ell/B`, its representing schemes are covered by affine opens invariant
under an action on `𝒫`. -/
theorem HasProperty.hasInvariantAffineCover_of_isAffineHom (X : EllObj B) :
    InvariantQuotient.HasInvariantAffineCover (D.schemeAction ρ X) :=
  have := D.hasProperty_iff.mp hD X
  InvariantQuotient.hasInvariantAffineCover_of_isAffineHom (D.rep X).hom
    (D.schemeAction_asIso_hom_comp_hom ρ X)

variable [Finite H]

/-- The quotients `𝒫_{E/S}/H` of the representing schemes of a moduli problem `𝒫`, affine over
`Ell/B`, by an action of a finite group `H` on `𝒫`, as a functor on `Ell/B`. -/
-- Reducible, so that `(quotientFunctor ρ hD).obj X` and `(quotientFunctor ρ hD).map f` are
-- recognised as the quotient of `(D.rep X).left` and as `InvariantQuotient.map`, for instance by
-- the simp lemma `InvariantQuotient.projection_map`.
noncomputable abbrev quotientFunctor : EllObj B ⥤ Scheme.{u} where
  obj X := InvariantQuotient.quotient (D.schemeAction ρ X)
  map {X Y} f := InvariantQuotient.map (D.schemeAction ρ X)
    (hD.hasInvariantAffineCover_of_isAffineHom ρ Y) (D.repBaseChange f)
    (D.schemeAction_asIso_hom_comp_repBaseChange ρ · f)
  map_id X := by
    simp only [repBaseChange_id]
    exact InvariantQuotient.map_id _
  map_comp {X Y Z} f g := by
    simp only [InvariantQuotient.map_comp_map, repBaseChange_comp]

variable (D) in
/-- The structure morphism `𝒫_{E/S}/H ⟶ S`. -/
noncomputable def quotientToBase (X : EllObj B) :
    InvariantQuotient.quotient (D.schemeAction ρ X) ⟶ X.base :=
  InvariantQuotient.desc _ (D.rep X).hom (D.schemeAction_asIso_hom_comp_hom ρ X)

/-- The structure morphism `𝒫_{E/S}/H ⟶ S` is induced by the one of `𝒫_{E/S}`. -/
@[reassoc (attr := simp)]
theorem projection_quotientToBase (X : EllObj B)
    (h : InvariantQuotient.HasInvariantAffineCover (D.schemeAction ρ X)) :
    InvariantQuotient.projection _ h ≫ D.quotientToBase ρ X = (D.rep X).hom :=
  InvariantQuotient.projection_desc _ _ _

include hD in
/-- The structure morphism `𝒫_{E/S}/H ⟶ S` is affine. -/
theorem isAffineHom_quotientToBase (X : EllObj B) : IsAffineHom (D.quotientToBase ρ X) := by
  have := D.hasProperty_iff.mp hD X
  rw [quotientToBase]
  exact InvariantQuotient.isAffineHom_desc _ _

/-- If `𝒫` is finite over `Ell/B`, then `𝒫_{E/S}/H ⟶ S` is finite for every elliptic curve `E/S`
over a locally Noetherian scheme `S`. -/
theorem HasProperty.isFinite_quotientToBase (hfin : D.HasProperty @IsFinite) (X : EllObj B)
    [IsLocallyNoetherian X.base] : IsFinite (D.quotientToBase ρ X) := by
  have hA : D.HasProperty @IsAffineHom := hfin.mono fun _ _ f (_ : IsFinite f) ↦ inferInstance
  have hσ := hA.hasInvariantAffineCover_of_isAffineHom ρ X
  have := isAffineHom_quotientToBase ρ hA X
  have := D.hasProperty_iff.mp hfin X
  have : LocallyOfFiniteType (D.quotientToBase ρ X) := by
    rw [quotientToBase]
    exact InvariantQuotient.locallyOfFiniteType_desc _ _
  have : IsIntegralHom (InvariantQuotient.projection _ hσ ≫ D.quotientToBase ρ X) := by
    rw [projection_quotientToBase]
    infer_instance
  exact .of_surjective_of_isIntegralHom_comp (InvariantQuotient.projection _ hσ) _

/-- The morphisms of quotients induced by arrows of `Ell/B` are compatible with the structure
morphisms. -/
@[reassoc (attr := simp)]
theorem quotientFunctor_map_quotientToBase {X Y : EllObj B} (f : X ⟶ Y) :
    (quotientFunctor ρ hD).map f ≫ D.quotientToBase ρ Y = D.quotientToBase ρ X ≫ f.base := by
  refine InvariantQuotient.hom_ext (hD.hasInvariantAffineCover_of_isAffineHom ρ X) ?_
  rw [InvariantQuotient.projection_map_assoc, projection_quotientToBase,
    projection_quotientToBase_assoc, repBaseChange_comp_hom]

variable {ρ} (hρ : ActsFreely ρ)

include hρ in
/-- If `H` acts freely on `𝒫`, the quotients `𝒫_{E/S}/H` **commute with base change**. -/
theorem isPullback_quotientFunctor_map ⦃X Y : EllObj B⦄ (f : X ⟶ Y) :
    IsPullback ((quotientFunctor ρ hD).map f) (D.quotientToBase ρ X) (D.quotientToBase ρ Y)
      f.base :=
  InvariantQuotient.isPullback_map_of_forall_inertia_eq_bot
    (hD.hasInvariantAffineCover_of_isAffineHom ρ Y) (hρ.inertia_schemeAction_eq_bot D Y)
    (D.isPullback f) _ _ _

end TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData

namespace TauCeti.AlgebraicGeometry.ModuliProblem

open RelRepData

variable {B : Scheme.{u}} {P : ModuliProblem B} {H : Type w} [Group H] [Finite H]
  {D : P.RelRepData} {ρ : H →* Aut P} (hD : D.HasProperty @IsAffineHom) (hρ : ActsFreely ρ)

/-- The **quotient `𝒫/H`** of a relatively representable moduli problem `𝒫`, affine over `Ell/B`, by
a free action of a finite group `H`: the moduli problem of sections of the quotients `𝒫_{E/S}/H` of
the representing schemes of `𝒫`.

This is an abbreviation for `ofCartesianFamily`, as is `freeQuotientRelRepData` for
`ofCartesianFamilyRelRepData`, so that the results on moduli problems of sections apply to `𝒫/H`:
its elements over `(E/S)` are the sections of `𝒫_{E/S}/H ⟶ S` (`ofCartesianFamilyEquiv`), and the
morphisms of its representing schemes induced by arrows of `Ell/B` are those of `quotientFunctor`
(`ofCartesianFamilyRelRepData_repBaseChange`). -/
noncomputable abbrev freeQuotient : ModuliProblem B :=
  ofCartesianFamily (isPullback_quotientFunctor_map hD hρ)

/-- The quotient `𝒫/H` is **relatively representable**, by the quotients `𝒫_{E/S}/H`. -/
noncomputable abbrev freeQuotientRelRepData : (freeQuotient hD hρ).RelRepData :=
  ofCartesianFamilyRelRepData (isPullback_quotientFunctor_map hD hρ)

/-- The **projection** `𝒫 ⟶ 𝒫/H`, given on representing schemes by the quotient projections
`𝒫_{E/S} ⟶ 𝒫_{E/S}/H` (`mapRep_freeQuotientπ_left`). -/
noncomputable def freeQuotientπ : P ⟶ freeQuotient hD hρ :=
  homOfRep D (freeQuotientRelRepData hD hρ)
    (fun X ↦ Over.homMk
      (InvariantQuotient.projection _ (hD.hasInvariantAffineCover_of_isAffineHom ρ X))
      (projection_quotientToBase ρ X _))
    fun X Y f ↦ by
      rw [ofCartesianFamilyRelRepData_repBaseChange]
      -- `rw` fails here, as the scheme underlying `(freeQuotientRelRepData hD hρ).rep X` is the
      -- quotient only by definition
      exact (InvariantQuotient.projection_map _ _ _ _).symm

/-- The projection `𝒫 ⟶ 𝒫/H` induces the quotient projections of the representing schemes. -/
@[simp]
theorem mapRep_freeQuotientπ_left (X : EllObj B) :
    (D.mapRep (freeQuotientRelRepData hD hρ) (freeQuotientπ hD hρ) X).left =
      InvariantQuotient.projection (D.schemeAction ρ X)
        (hD.hasInvariantAffineCover_of_isAffineHom ρ X) := by
  rw [freeQuotientπ, mapRep_homOfRep]
  -- the scheme underlying `(freeQuotientRelRepData hD hρ).rep X` is the quotient by definition
  rfl

/-- **The quotient is computed on every representing scheme**: for every object `X = (E/S)` of
`Ell/B`, the morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is the categorical quotient by `H` in schemes. -/
theorem isCategoricalQuotient_mapRep_freeQuotientπ (X : EllObj B) :
    CategoryTheory.IsCategoricalQuotient (D.schemeAction ρ X)
      (D.mapRep (freeQuotientRelRepData hD hρ) (freeQuotientπ hD hρ) X).left := by
  rw [mapRep_freeQuotientπ_left]
  exact InvariantQuotient.isCategoricalQuotient_projection _

/-- The projection sends a `𝒫`-structure `α` on `X = (E/S)` to the point of `𝒫_{E/S}` over `S`
classifying `α`, followed by the quotient projection. -/
@[simp]
theorem ofCartesianFamilyEquiv_freeQuotientπ_app {X : EllObj B} (α : P.obj (op X)) :
    (ofCartesianFamilyEquiv _ X ((freeQuotientπ hD hρ).app (op X) α)).val =
      D.classifyingPoint (𝟙 X) α ≫
        InvariantQuotient.projection (D.schemeAction ρ X)
          (hD.hasInvariantAffineCover_of_isAffineHom ρ X) := by
  rw [← mapRep_freeQuotientπ_left hD hρ]
  exact ofCartesianFamilyEquiv_app (isPullback_quotientFunctor_map hD hρ) _ α

/-- The projection `𝒫 ⟶ 𝒫/H` is `H`-invariant. -/
@[reassoc (attr := simp)]
theorem asIso_hom_comp_freeQuotientπ (h : H) :
    (ρ h).asIso.hom ≫ freeQuotientπ hD hρ = freeQuotientπ hD hρ :=
  asIso_hom_comp_eq_of_isCategoricalQuotient_mapRep
    (isCategoricalQuotient_mapRep_freeQuotientπ hD hρ) h

/-- **Existence of Katz–Mazur quotients by free actions** (Katz–Mazur 7.1.3): `𝒫/H` is the quotient
of `𝒫` by `H` in the sense of `KatzMazurQuotientData`. -/
noncomputable def katzMazurQuotientDataOfFree : KatzMazurQuotientData P (freeQuotient hD hρ) H where
  q := freeQuotientπ hD hρ
  act := ρ
  relRep := D
  relRep' := freeQuotientRelRepData hD hρ
  act_asIso_hom_comp_q := asIso_hom_comp_freeQuotientπ hD hρ
  isCategoricalQuotient_of_representableBy _ U _ _ _ _ :=
    isCategoricalQuotient_mapRep_freeQuotientπ hD hρ U

-- The next four lemmas are not generated by `simps`, which needs an exposed definition.
/-- The quotient morphism of `katzMazurQuotientDataOfFree` is the projection. -/
@[simp]
theorem katzMazurQuotientDataOfFree_q :
    (katzMazurQuotientDataOfFree hD hρ).q = freeQuotientπ hD hρ :=
  (rfl)

/-- The action of `katzMazurQuotientDataOfFree` is the given one. -/
@[simp]
theorem katzMazurQuotientDataOfFree_act : (katzMazurQuotientDataOfFree hD hρ).act = ρ :=
  (rfl)

/-- The representing schemes of `𝒫` in `katzMazurQuotientDataOfFree` are the given ones. -/
@[simp]
theorem katzMazurQuotientDataOfFree_relRep : (katzMazurQuotientDataOfFree hD hρ).relRep = D :=
  (rfl)

/-- The representing schemes of `𝒫/H` in `katzMazurQuotientDataOfFree` are the quotients. -/
@[simp]
theorem katzMazurQuotientDataOfFree_relRep' : (katzMazurQuotientDataOfFree hD hρ).relRep' =
    freeQuotientRelRepData hD hρ :=
  (rfl)

section Restrict

variable {B' : Scheme.{u}} (p : B' ⟶ B)

/-- **The quotient by a free action commutes with restriction** along a morphism `p : B' ⟶ B`: the
restriction of `𝒫/H` to `Ell/B'` is the quotient by `H` of the restriction of `𝒫`. -/
noncomputable def katzMazurQuotientDataOfFreeRestrict :
    KatzMazurQuotientData (P.restrict p) ((freeQuotient hD hρ).restrict p) H :=
  (katzMazurQuotientDataOfFree hD hρ).restrict p fun _ _ _ _ _ _ ↦
    isCategoricalQuotient_mapRep_freeQuotientπ hD hρ _

/-- The quotient morphism of `katzMazurQuotientDataOfFreeRestrict` is the restriction of the
projection. -/
@[simp]
theorem katzMazurQuotientDataOfFreeRestrict_q :
    (katzMazurQuotientDataOfFreeRestrict hD hρ p).q =
      Functor.whiskerLeft (EllObj.map p).op (freeQuotientπ hD hρ) :=
  (katzMazurQuotientDataOfFree hD hρ).restrict_q p _

/-- The action of `katzMazurQuotientDataOfFreeRestrict` is the restriction of the given one. -/
@[simp]
theorem katzMazurQuotientDataOfFreeRestrict_act :
    (katzMazurQuotientDataOfFreeRestrict hD hρ p).act = restrictAction p ρ :=
  (katzMazurQuotientDataOfFree hD hρ).restrict_act p _

/-- The representing schemes of the restriction of `𝒫` in `katzMazurQuotientDataOfFreeRestrict` are
those of `𝒫`. -/
@[simp]
theorem katzMazurQuotientDataOfFreeRestrict_relRep :
    (katzMazurQuotientDataOfFreeRestrict hD hρ p).relRep = D.restrict p :=
  (katzMazurQuotientDataOfFree hD hρ).restrict_relRep p _

/-- The representing schemes of the restriction of `𝒫/H` in `katzMazurQuotientDataOfFreeRestrict`
are those of `𝒫/H`. -/
@[simp]
theorem katzMazurQuotientDataOfFreeRestrict_relRep' :
    (katzMazurQuotientDataOfFreeRestrict hD hρ p).relRep' =
      (freeQuotientRelRepData hD hρ).restrict p :=
  (katzMazurQuotientDataOfFree hD hρ).restrict_relRep' p _

end Restrict

/-! ### The projection is a torsor -/

/-- For a free action, the morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is étale. -/
theorem etale_mapRep_freeQuotientπ_left (X : EllObj B) :
    Etale (D.mapRep (freeQuotientRelRepData hD hρ) (freeQuotientπ hD hρ) X).left := by
  rw [mapRep_freeQuotientπ_left]
  exact InvariantQuotient.etale_projection_of_forall_inertia_eq_bot _
    (hρ.inertia_schemeAction_eq_bot D X)

/-- For a free action, the morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is finite. -/
theorem isFinite_mapRep_freeQuotientπ_left (X : EllObj B) :
    IsFinite (D.mapRep (freeQuotientRelRepData hD hρ) (freeQuotientπ hD hρ) X).left := by
  rw [mapRep_freeQuotientπ_left]
  exact InvariantQuotient.isFinite_projection_of_forall_inertia_eq_bot _
    (hρ.inertia_schemeAction_eq_bot D X)

/-- The morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is surjective. -/
theorem surjective_mapRep_freeQuotientπ_left (X : EllObj B) :
    Surjective (D.mapRep (freeQuotientRelRepData hD hρ) (freeQuotientπ hD hρ) X).left := by
  rw [mapRep_freeQuotientπ_left]
  -- the target of the projection is the quotient by definition of `freeQuotientRelRepData`
  exact inferInstanceAs (Surjective
    (InvariantQuotient.projection (D.schemeAction ρ X)
      (hD.hasInvariantAffineCover_of_isAffineHom ρ X)))

/-- **The projection to `𝒫/H` is an `H`-torsor**: for a free action, the identity and the action of
`h` on the component of `h` exhibit `∐_h 𝒫_{E/S}` as the kernel pair of `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}`. -/
theorem isPullback_mapRep_freeQuotientπ_left (X : EllObj B) :
    IsPullback (Sigma.desc fun _ : H ↦ 𝟙 (D.rep X).left)
      (Sigma.desc fun h : H ↦ (D.schemeAction ρ X h).asIso.hom)
      (D.mapRep (freeQuotientRelRepData hD hρ) (freeQuotientπ hD hρ) X).left
      (D.mapRep (freeQuotientRelRepData hD hρ) (freeQuotientπ hD hρ) X).left := by
  rw [mapRep_freeQuotientπ_left]
  exact InvariantQuotient.isPullback_projection_of_forall_inertia_eq_bot _
    (hρ.inertia_schemeAction_eq_bot D X)

/-- **The projection exhibits `𝒫/H` as the fppf quotient of `𝒫` by `H`**: for a free action, two
`𝒫`-structures with the same image in `𝒫/H` are locally on the base translates of each other, and
every `𝒫/H`-structure lifts to `𝒫` locally on the base. -/
theorem isFppfQuotient_freeQuotientπ : IsFppfQuotient ρ (freeQuotientπ hD hρ) := by
  let D' := freeQuotientRelRepData hD hρ
  refine .of_relRepData D' (asIso_hom_comp_freeQuotientπ hD hρ) (fun X p p' h ↦ ?_) fun X q ↦ ?_
  · -- the classifying points of `p` and `p'` give a point of `∐_h 𝒫_{E/S}`
    obtain ⟨t, ht, ht'⟩ := (isPullback_mapRep_freeQuotientπ_left hD hρ X).exists_lift
      (D.classifyingPoint (𝟙 X) p) (D.classifyingPoint (𝟙 X) p') (by
        rw [D.classifyingPoint_comp_mapRep_left, D.classifyingPoint_comp_mapRep_left, h])
    refine ⟨_, Scheme.fppfTopology.pullback_stable t (Scheme.zariskiTopology_le_fppfTopology _
      (sigmaOpenCover fun _ : H ↦ (D.rep X).left).mem_grothendieckTopology), fun Y f hf ↦ ?_⟩
    obtain ⟨g, k, hk⟩ : ∃ (g : H) (k : Y.base ⟶ (D.rep X).left),
        f.base ≫ t = k ≫ Sigma.ι (fun _ : H ↦ (D.rep X).left) g :=
      Sieve.ofArrows.exists hf
    refine ⟨g, (D.classifyingPoint_inj (f ≫ 𝟙 X)).mp ?_⟩
    rw [D.classifyingPoint_comp, D.classifyingPoint_comp, ← D.classifyingPoint_comp_mapRep_left D,
      ← D.schemeAction_asIso_hom, ← ht, ← ht', Category.assoc, reassoc_of% hk, reassoc_of% hk,
      Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.id_comp]
  · -- the scheme of lifts of `q` is an étale covering of the base, and carries a universal lift
    let u := X.baseChangeFunctorHom (D.lifts D' (freeQuotientπ hD hρ) q)
    have : Etale u.base := by
      rw [EllObj.baseChangeFunctorHom_base]
      exact D.lifts_hom_mem_of_mapRep_left D' _ q (etale_mapRep_freeQuotientπ_left hD hρ X)
    have : Surjective u.base := by
      rw [EllObj.baseChangeFunctorHom_base]
      exact D.lifts_hom_mem_of_mapRep_left D' _ q (surjective_mapRep_freeQuotientπ_left hD hρ X)
    refine ⟨_, Precoverage.generate_mem_toGrothendieck u.base.singleton_mem_fppfPrecoverage,
      fun Y f hf ↦ ?_⟩
    obtain ⟨_, k, _, ⟨⟩, hk⟩ := hf
    refine ⟨P.map (EllObj.Hom.lift u f k hk).op (D.universalLift D' _ q), ?_⟩
    rw [NatTrans.naturality_apply, D.app_universalLift, ← Functor.map_comp_apply, ← op_comp,
      EllObj.Hom.lift_comp]

/-! ### Properties of the quotient over `Ell/B` -/

/-- The quotient `𝒫/H` is affine over `Ell/B`. -/
theorem hasProperty_isAffineHom_freeQuotientRelRepData :
    (freeQuotientRelRepData hD hρ).HasProperty @IsAffineHom :=
  (hasProperty_iff _).mpr fun X ↦ by
    rw [ofCartesianFamilyRelRepData_rep]
    exact isAffineHom_quotientToBase ρ hD X

/-- **Properties of `𝒫` pass to `𝒫/H`** if they descend along étale surjections of the source: if an
affine morphism `g` has the property `W` whenever `e ≫ g` has it for some étale surjective `e`, and
`𝒫` has the property `W` over `Ell/B`, then so does `𝒫/H`. -/
theorem hasProperty_freeQuotientRelRepData_of_descends {W : MorphismProperty Scheme.{u}}
    (hW : ∀ ⦃T Z S : Scheme.{u}⦄ (e : T ⟶ Z) (g : Z ⟶ S) [Etale e] [Surjective e] [IsAffineHom g],
      W (e ≫ g) → W g) (h : D.HasProperty W) :
    (freeQuotientRelRepData hD hρ).HasProperty W :=
  (hasProperty_iff _).mpr fun X ↦ by
    have := etale_mapRep_freeQuotientπ_left hD hρ X
    have := surjective_mapRep_freeQuotientπ_left hD hρ X
    have := (hasProperty_iff _).mp (hasProperty_isAffineHom_freeQuotientRelRepData hD hρ) X
    refine hW (D.mapRep (freeQuotientRelRepData hD hρ) (freeQuotientπ hD hρ) X).left _ ?_
    rw [Over.w]
    exact D.hasProperty_iff.mp h X

/-- If `𝒫` is locally of finite type over `Ell/B`, so is `𝒫/H`. -/
theorem hasProperty_locallyOfFiniteType_freeQuotientRelRepData
    (h : D.HasProperty @LocallyOfFiniteType) :
    (freeQuotientRelRepData hD hρ).HasProperty @LocallyOfFiniteType :=
  hasProperty_freeQuotientRelRepData_of_descends hD hρ
    (fun _ _ _ e g _ _ _ _ ↦ .of_comp_surjective e g) h

/-- If `𝒫` is locally of finite presentation over `Ell/B`, so is `𝒫/H`. -/
theorem hasProperty_locallyOfFinitePresentation_freeQuotientRelRepData
    (h : D.HasProperty @LocallyOfFinitePresentation) :
    (freeQuotientRelRepData hD hρ).HasProperty @LocallyOfFinitePresentation :=
  hasProperty_freeQuotientRelRepData_of_descends hD hρ
    (fun _ _ _ e g _ _ _ _ ↦ .of_comp_surjective e g) h

/-- If `𝒫` is étale over `Ell/B`, so is `𝒫/H`. -/
theorem hasProperty_etale_freeQuotientRelRepData (h : D.HasProperty @Etale) :
    (freeQuotientRelRepData hD hρ).HasProperty @Etale :=
  hasProperty_freeQuotientRelRepData_of_descends hD hρ (fun _ _ _ e g _ _ _ _ ↦
    have : LocallyOfFinitePresentation g := .of_comp_surjective e g
    .of_comp_surjective e g) h

/-- If `𝒫` is finite over `Ell/B`, so is `𝒫/H`. -/
theorem hasProperty_isFinite_freeQuotientRelRepData (h : D.HasProperty @IsFinite) :
    (freeQuotientRelRepData hD hρ).HasProperty @IsFinite :=
  hasProperty_freeQuotientRelRepData_of_descends hD hρ (fun _ _ _ e g _ _ _ _ ↦
    have : LocallyOfFiniteType g := .of_comp_surjective e g
    .of_surjective_of_isIntegralHom_comp e g) h

/-- If `𝒫` is surjective over `Ell/B`, so is `𝒫/H`. -/
theorem hasProperty_surjective_freeQuotientRelRepData (h : D.HasProperty @Surjective) :
    (freeQuotientRelRepData hD hρ).HasProperty @Surjective :=
  hasProperty_freeQuotientRelRepData_of_descends hD hρ (fun _ _ _ e g _ _ _ _ ↦ .of_comp e g) h

end TauCeti.AlgebraicGeometry.ModuliProblem
