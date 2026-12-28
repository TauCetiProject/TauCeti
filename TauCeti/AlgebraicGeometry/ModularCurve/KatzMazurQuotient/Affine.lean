/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Free
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.FamilyOverFlat
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Existence
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.FlatBaseChange

/-!
# Quotients of affine moduli problems by finite groups

Let `𝒫` be a relatively representable moduli problem, affine over `Ell/B`, with an action of a
finite group `H`. This file constructs the quotient `𝒫/H` (`ModuliProblem.affineQuotient`) and shows
that it is a Katz–Mazur quotient, relatively representable and affine over `Ell/B`
(Katz and Mazur, 7.1.3). The action need not be free, and nothing is assumed on `B` or on the order
of `H`.

For `X = (E/S)`, the group `H` acts on the scheme `𝒫_{E/S}`, affine over `S`, with quotient
`𝒫_{E/S}/H`. For an action which is not free, these quotients commute with flat base change
(`RelRepData.isPullback_quotientFunctor_map_of_flat`) but in general not with arbitrary base change,
so they need not represent a moduli problem as they do in the free case. They do so after
restriction to the objects which are flat over `Ell/B`, among them those representing étale
surjective moduli problems, and `𝒫/H` is the moduli problem which they determine by descent
(`ModuliProblem.ofFamilyOverFlat`).
Thus `(𝒫/H)_{E/S} = 𝒫_{E/S}/H` if `X` is flat over `Ell/B` (`affineQuotientRepIso`), while in
general there is only a morphism `𝒫_{E/S}/H ⟶ (𝒫/H)_{E/S}`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.affineQuotient ρ hD`: the quotient `𝒫/H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.affineQuotientRelRepData ρ hD`: its representing schemes.
* `TauCeti.AlgebraicGeometry.ModuliProblem.affineQuotientπ ρ hD`: the projection `𝒫 ⟶ 𝒫/H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.katzMazurQuotientDataOfAffine ρ hD`: `𝒫/H` is a
  Katz–Mazur quotient.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isPullback_quotientFunctor_map_of_flat`: the
  quotients `𝒫_{E/S}/H` commute with flat base change.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isAffineHom_affineQuotientRelRepData`: the
  quotient is affine over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isCategoricalQuotient_mapRep_affineQuotientπ`: over an
  object `V` flat over `Ell/B`, the morphism `𝒫_V ⟶ (𝒫/H)_V` is the categorical quotient by `H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.exists_of_hasProperty_affine`:
  existence of Katz–Mazur quotients.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 7.1.2 and 7.1.3.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u w

namespace TauCeti.AlgebraicGeometry.ModuliProblem

open RelRepData

variable {B : Scheme.{u}} {P : ModuliProblem B} {H : Type w} [Group H] [Finite H]
  {D : P.RelRepData} (ρ : H →* Aut P) (hD : D.HasProperty @IsAffineHom)

/-- The quotients `𝒫_{E/S}/H` commute with **flat base change**: the square given by an arrow of
`Ell/B` whose morphism of bases is flat is cartesian. -/
theorem RelRepData.isPullback_quotientFunctor_map_of_flat ⦃X Y : EllObj B⦄ (f : X ⟶ Y)
    [Flat f.base] :
    IsPullback ((quotientFunctor ρ hD).map f) (D.quotientToBase ρ X) (D.quotientToBase ρ Y)
      f.base := by
  have h (X : EllObj B) : D.quotientToBase ρ X = InvariantQuotient.desc _ (D.rep X).hom
      (D.schemeAction_asIso_hom_comp_hom ρ X) :=
    InvariantQuotient.hom_ext (hD.hasInvariantAffineCover_of_isAffineHom ρ X) (by simp)
  rw [h, h]
  exact InvariantQuotient.isPullback_map_of_flat (hD.hasInvariantAffineCover_of_isAffineHom ρ Y)
    (D.isPullback f) _ _ _

/-- The **quotient `𝒫/H`** of a relatively representable moduli problem `𝒫`, affine over `Ell/B`, by
an action of a finite group `H`: the moduli problem determined by the quotients `𝒫_V/H` of the
representing schemes over the objects `V` which are flat over `Ell/B`.

This is an abbreviation for `ofFamilyOverFlat`, so that the results on moduli problems of families
apply to `𝒫/H`. -/
noncomputable abbrev affineQuotient : ModuliProblem B :=
  ofFamilyOverFlat (quotientFunctor ρ hD) (D.quotientToBase ρ)

private theorem exists_relRepData_affineQuotient :
    ∃ D' : (affineQuotient ρ hD).RelRepData, D'.HasProperty @IsAffineHom := by
  have h (X : EllObj B) : ∃ Z : Over X.base, IsAffineHom Z.hom ∧
      Nonempty (((affineQuotient ρ hD).fibre X).RepresentableBy Z) := by
    obtain ⟨X', V, f, a, hV, _, _, _⟩ := exists_hom_isFlat X
    have := isAffineHom_quotientToBase ρ hD V
    exact exists_representableBy_fibre_ofFamilyOverFlat
      (isPullback_quotientFunctor_map_of_flat ρ hD)
      (fun _ _ ↦ quotientFunctor_map_quotientToBase ρ hD) f a hV
  choose Z hZ e using h
  exact ⟨⟨Z, fun X ↦ (e X).some⟩, (RelRepData.hasProperty_iff _).mpr hZ⟩

/-- The quotient `𝒫/H` is **relatively representable**. Its representing schemes are obtained by
descent; over an object flat over `Ell/B` they are the quotients of those of `𝒫`
(`affineQuotientRepIso`). -/
noncomputable def affineQuotientRelRepData : (affineQuotient ρ hD).RelRepData :=
  (exists_relRepData_affineQuotient ρ hD).choose

/-- The quotient `𝒫/H` is affine over `Ell/B`. -/
theorem hasProperty_isAffineHom_affineQuotientRelRepData :
    (affineQuotientRelRepData ρ hD).HasProperty @IsAffineHom :=
  (exists_relRepData_affineQuotient ρ hD).choose_spec

/-- The section of the family of quotients given by a `𝒫`-structure `α` on `X`: its value at
`f : Y ⟶ X` and `a : Y ⟶ V` is the image in `𝒫_V/H` of the point of `𝒫_V` classifying the pull-back
of `α` along `f`. -/
private noncomputable def affineQuotientSection {X : EllObj B} (α : P.obj (op X)) :
    FamilyOverFlatSection (quotientFunctor ρ hD) (D.quotientToBase ρ) X where
  app {_ V} f a _ := D.classifyingPoint a (P.map f.op α) ≫
    InvariantQuotient.projection _ (hD.hasInvariantAffineCover_of_isAffineHom ρ V)
  app_over f a _ := by
    rw [Category.assoc, projection_quotientToBase, classifyingPoint_comp_hom]
  app_comp g f a _ := by
    rw [op_comp, Functor.map_comp_apply, classifyingPoint_comp, Category.assoc]
  app_map f a v _ _ := by
    rw [Category.assoc, InvariantQuotient.projection_map, classifyingPoint_comp_repBaseChange_assoc]

/-- The **projection** `𝒫 ⟶ 𝒫/H`. Over an object `V` flat over `Ell/B` it induces the quotient
projection `𝒫_V ⟶ 𝒫_V/H` (`mapRep_affineQuotientπ_left_comp_affineQuotientRepIso_hom`). -/
noncomputable def affineQuotientπ : P ⟶ affineQuotient ρ hD :=
  ofFamilyOverFlatLift (fun _ ↦ affineQuotientSection ρ hD) fun _ _ _ _ ↦
    FamilyOverFlatSection.ext fun _ _ _ ↦ by
      simp only [affineQuotientSection, FamilyOverFlatSection.pullback_app, op_comp,
        Functor.map_comp_apply]

/-- The value of the projection at a `𝒫`-structure `α` on `X`: it assigns to `f : Y ⟶ X` and
`a : Y ⟶ V` the image in `𝒫_V/H` of the point of `𝒫_V` classifying the pull-back of `α`. -/
@[simp]
theorem ofFamilyOverFlatEquiv_affineQuotientπ_app {X Y V : EllObj B} (α : P.obj (op X)) (f : Y ⟶ X)
    (a : Y ⟶ V) (hV : V.IsFlat) :
    (ofFamilyOverFlatEquiv _ _ X ((affineQuotientπ ρ hD).app (op X) α)).app f a hV =
      D.classifyingPoint a (P.map f.op α) ≫
        InvariantQuotient.projection _ (hD.hasInvariantAffineCover_of_isAffineHom ρ V) := by
  rw [affineQuotientπ, ofFamilyOverFlatEquiv_ofFamilyOverFlatLift_app, affineQuotientSection]

/-- The projection `𝒫 ⟶ 𝒫/H` is `H`-invariant. -/
@[reassoc (attr := simp)]
theorem asIso_hom_comp_affineQuotientπ (h : H) :
    (ρ h).asIso.hom ≫ affineQuotientπ ρ hD = affineQuotientπ ρ hD := by
  ext X α
  obtain ⟨X⟩ := X
  refine (ofFamilyOverFlatEquiv _ _ X).injective (FamilyOverFlatSection.ext fun f a hV ↦ ?_)
  have key := ofFamilyOverFlatEquiv_affineQuotientπ_app ρ hD ((ρ h).asIso.hom.app (op X) α) f a hV
  rw [← NatTrans.naturality_apply, ← classifyingPoint_comp_mapRep_left D D,
    ← schemeAction_asIso_hom, Category.assoc, InvariantQuotient.asIso_hom_projection] at key
  exact key.trans (ofFamilyOverFlatEquiv_affineQuotientπ_app ρ hD α f a hV).symm

section Flat

variable {V : EllObj B} (hV : V.IsFlat)

/-- **Over an object `V` flat over `Ell/B`, the quotient is computed on representing schemes**: the
scheme representing `𝒫/H` over `V` is the quotient `𝒫_V/H`. -/
noncomputable def affineQuotientRepIso :
    (affineQuotientRelRepData ρ hD).rep V ≅ Over.mk (D.quotientToBase ρ V) :=
  ofFamilyOverFlatRepIso (isPullback_quotientFunctor_map_of_flat ρ hD)
    (fun _ _ ↦ quotientFunctor_map_quotientToBase ρ hD) _ hV

/-- Over an object flat over `Ell/B`, the projection `𝒫 ⟶ 𝒫/H` induces the quotient projection of
the representing scheme. -/
@[reassoc (attr := simp)]
theorem mapRep_affineQuotientπ_left_comp_affineQuotientRepIso_hom :
    (D.mapRep (affineQuotientRelRepData ρ hD) (affineQuotientπ ρ hD) V).left ≫
        (affineQuotientRepIso ρ hD hV).hom.left =
      InvariantQuotient.projection _ (hD.hasInvariantAffineCover_of_isAffineHom ρ V) := by
  refine (comp_ofFamilyOverFlatRepIso_hom_left _ _ _ hV _).trans ?_
  rw [homEquiv_mapRep]
  refine (ofFamilyOverFlatEquiv_affineQuotientπ_app ρ hD _ _ _ hV).trans ?_
  rw [op_id, Functor.map_id_apply, classifyingPoint_universal]
  -- the base of `V.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  exact Category.id_comp _

/-- The identifications of the schemes representing `𝒫/H` with the quotients `𝒫_V/H` are compatible
with arrows between objects flat over `Ell/B`. -/
@[reassoc]
theorem repBaseChange_comp_affineQuotientRepIso_hom_left {V' : EllObj B} (hV' : V'.IsFlat)
    (v : V ⟶ V') :
    (affineQuotientRelRepData ρ hD).repBaseChange v ≫ (affineQuotientRepIso ρ hD hV').hom.left =
      (affineQuotientRepIso ρ hD hV).hom.left ≫ (quotientFunctor ρ hD).map v :=
  repBaseChange_comp_ofFamilyOverFlatRepIso_hom_left _ _ _ hV hV' v

include hV in
/-- **The projection is a categorical quotient over flat objects**: for an object `V` flat over
`Ell/B`, the morphism `𝒫_V ⟶ (𝒫/H)_V` is the categorical quotient by `H` in schemes. -/
theorem isCategoricalQuotient_mapRep_affineQuotientπ :
    CategoryTheory.IsCategoricalQuotient (D.schemeAction ρ V)
      (D.mapRep (affineQuotientRelRepData ρ hD) (affineQuotientπ ρ hD) V).left := by
  have hq := InvariantQuotient.isCategoricalQuotient_projection
    (hD.hasInvariantAffineCover_of_isAffineHom ρ V)
  let e := (Over.forget _).mapIso (affineQuotientRepIso ρ hD hV)
  have h : (D.mapRep (affineQuotientRelRepData ρ hD) (affineQuotientπ ρ hD) V).left =
      InvariantQuotient.projection _ (hD.hasInvariantAffineCover_of_isAffineHom ρ V) ≫ e.inv :=
    (Iso.eq_comp_inv e).mpr
      (mapRep_affineQuotientπ_left_comp_affineQuotientRepIso_hom ρ hD hV)
  rw [h]
  exact .of_existsUnique_comp_eq (fun g ↦ by rw [InvariantQuotient.asIso_hom_projection_assoc])
    fun _ f hf ↦ ⟨e.hom ≫ hq.desc f hf, by simp, fun f' hf' ↦ by
      rw [← Iso.inv_comp_eq]
      exact hq.eq_desc hf ((Category.assoc _ _ _).symm.trans hf')⟩

end Flat

/-- **Katz–Mazur quotients of affine moduli problems by finite groups** (Katz–Mazur 7.1.3): `𝒫/H` is
the quotient of `𝒫` by `H` in the sense of `KatzMazurQuotientData`. -/
noncomputable def katzMazurQuotientDataOfAffine :
    KatzMazurQuotientData P (affineQuotient ρ hD) H where
  q := affineQuotientπ ρ hD
  act := ρ
  relRep := D
  relRep' := affineQuotientRelRepData ρ hD
  act_asIso_hom_comp_q := asIso_hom_comp_affineQuotientπ ρ hD
  isCategoricalQuotient_of_representableBy _ _ R DQ he _ :=
    isCategoricalQuotient_mapRep_affineQuotientπ ρ hD <| HasProperty.isFlat (D := DQ)
      (DQ.hasProperty_iff.mpr fun X ↦ have := DQ.hasProperty_iff.mp he X; inferInstance) R

-- The next four lemmas are not generated by `simps`, which needs an exposed definition.
/-- The quotient morphism of `katzMazurQuotientDataOfAffine` is the projection. -/
@[simp]
theorem katzMazurQuotientDataOfAffine_q :
    (katzMazurQuotientDataOfAffine ρ hD).q = affineQuotientπ ρ hD :=
  (rfl)

/-- The action of `katzMazurQuotientDataOfAffine` is the given one. -/
@[simp]
theorem katzMazurQuotientDataOfAffine_act : (katzMazurQuotientDataOfAffine ρ hD).act = ρ :=
  (rfl)

/-- The representing schemes of `𝒫` in `katzMazurQuotientDataOfAffine` are the given ones. -/
@[simp]
theorem katzMazurQuotientDataOfAffine_relRep : (katzMazurQuotientDataOfAffine ρ hD).relRep = D :=
  (rfl)

/-- The representing schemes of `𝒫/H` in `katzMazurQuotientDataOfAffine` are those of
`affineQuotientRelRepData`. -/
@[simp]
theorem katzMazurQuotientDataOfAffine_relRep' :
    (katzMazurQuotientDataOfAffine ρ hD).relRep' = affineQuotientRelRepData ρ hD :=
  (rfl)

include hD in
/-- **Existence of Katz–Mazur quotients** (Katz–Mazur 7.1.3): every action of a finite group `H` on
a relatively representable moduli problem `𝒫`, affine over `Ell/B`, has a quotient `𝒫/H` in the
sense of `KatzMazurQuotientData`, which is affine over `Ell/B`. -/
theorem KatzMazurQuotientData.exists_of_hasProperty_affine :
    ∃ (P' : ModuliProblem B) (K : KatzMazurQuotientData P P' H), K.act = ρ ∧ K.relRep = D ∧
      K.relRep'.HasProperty @IsAffineHom :=
  ⟨_, katzMazurQuotientDataOfAffine ρ hD, rfl, rfl,
    hasProperty_isAffineHom_affineQuotientRelRepData ρ hD⟩

end TauCeti.AlgebraicGeometry.ModuliProblem
