/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.MulOpposite
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Free
public import TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel
import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.UniversalProperty

/-!
# Quotients of the naive moduli problem `[Γ(N)]`

Let `N ≠ 0`. The group `GL₂(ℤ/Nℤ)` acts on the naive moduli problem `[Γ(N)]` over `Ell/B` by change
of basis, on the right, and the action is free
(`TauCeti.AlgebraicGeometry.ModuliProblem.actsFreely_gammaNaiveAction`): a basis of the
`N`-torsion over a nonempty base is fixed only by the identity matrix. Since `[Γ(N)]` is affine
over `Ell/B`, every subgroup `H` of `GL₂(ℤ/Nℤ)` has a Katz–Mazur quotient `[Γ(N)]/H`. It is affine
and étale over `Ell/B`, and finite and surjective over `Ell/B` when `N` is invertible on `B`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveQuotient B H`: the moduli problem
  `[Γ(N)]/H` over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveQuotientRelRepData H`: its representing
  schemes, the quotients of those of `[Γ(N)]` by `H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveQuotientπ B H`: the projection
  `[Γ(N)] ⟶ [Γ(N)]/H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveKatzMazurQuotientData H`: it is the
  Katz–Mazur quotient of `[Γ(N)]` by `H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveQuotientRestrictIso H p`: the restriction of
  `[Γ(N)]/H` along `p : B' ⟶ B` is the problem `[Γ(N)]/H` over `Ell/B'`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaNaiveQuotientRelRepData`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaNaiveQuotientRelRepData`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_gammaNaiveQuotientRelRepData`:
  `[Γ(N)]/H` is étale over `Ell/B`, and finite and surjective when `N` is invertible on `B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Theorem 3.7.1 and §7.1.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {N : ℕ}

variable [NeZero N] (H : Subgroup (GL (Fin 2) (ZMod N)))

variable (B) in
/-- The moduli problem `[Γ(N)]/H` over `Ell/B`, for a subgroup `H` of `GL₂(ℤ/Nℤ)` acting on naive
full level-`N` structures by change of basis. As the action of `GL₂(ℤ/Nℤ)` is on the right, `H`
enters through its opposite group `H.op`.

This is an abbreviation for `freeQuotient`, as are the next three definitions for the corresponding
constructions, so that all results on `freeQuotient` apply to `[Γ(N)]/H`: its elements
(`ofCartesianFamilyEquiv`), and the fact that the projection is a finite étale `H`-torsor on
representing schemes (`isPullback_mapRep_freeQuotientπ_left`). Its universal property is that of
every Katz–Mazur quotient (`KatzMazurQuotientData.existsUnique_desc`), applied to
`gammaNaiveKatzMazurQuotientData`. -/
noncomputable abbrev gammaNaiveQuotient : ModuliProblem B :=
  freeQuotient (B := B) hasProperty_isAffineHom_gammaNaiveRelRepData
    (actsFreely_gammaNaiveAction.comp H.op.subtype_injective)

variable (B) in
/-- The **projection** `[Γ(N)] ⟶ [Γ(N)]/H`. -/
noncomputable abbrev gammaNaiveQuotientπ : gammaNaive B N ⟶ gammaNaiveQuotient B H :=
  freeQuotientπ _ _

/-- The moduli problem `[Γ(N)]/H` is relatively representable, by the quotients by `H` of the
schemes representing `[Γ(N)]`. -/
noncomputable abbrev gammaNaiveQuotientRelRepData : (gammaNaiveQuotient B H).RelRepData :=
  freeQuotientRelRepData _ _

/-- The moduli problem `[Γ(N)]/H` is the Katz–Mazur quotient of `[Γ(N)]` by `H`. -/
noncomputable abbrev gammaNaiveKatzMazurQuotientData :
    KatzMazurQuotientData (gammaNaive B N) (gammaNaiveQuotient B H) H.op :=
  katzMazurQuotientDataOfFree _ _

/-- The moduli problem `[Γ(N)]/H` is finite over `Ell/B` when `N` is invertible on `B`. -/
theorem hasProperty_isFinite_gammaNaiveQuotientRelRepData
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaNaiveQuotientRelRepData (B := B) H).HasProperty @IsFinite :=
  hasProperty_isFinite_freeQuotientRelRepData _ _ (hasProperty_isFinite_gammaNaiveRelRepData hN)

/-- The moduli problem `[Γ(N)]/H` is étale over `Ell/B`, over every base `B`. -/
theorem hasProperty_etale_gammaNaiveQuotientRelRepData :
    (gammaNaiveQuotientRelRepData (B := B) H).HasProperty @Etale :=
  hasProperty_etale_freeQuotientRelRepData _ _ hasProperty_etale_gammaNaiveRelRepData

/-- The moduli problem `[Γ(N)]/H` is surjective over `Ell/B` when `N` is invertible on `B`. -/
theorem hasProperty_surjective_gammaNaiveQuotientRelRepData
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaNaiveQuotientRelRepData (B := B) H).HasProperty @Surjective :=
  hasProperty_surjective_freeQuotientRelRepData _ _
    (hasProperty_surjective_gammaNaiveRelRepData hN)

variable {B' : Scheme.{u}} (p : B' ⟶ B)

/-- The action of `H` on `[Γ(N)]` over `Ell/B'` is the restriction of the action over `Ell/B`. -/
private theorem act_comp_naiveLevelRestrictIso_hom (h : H.op) :
    ((katzMazurQuotientDataOfFreeRestrict (B := B) hasProperty_isAffineHom_gammaNaiveRelRepData
      (actsFreely_gammaNaiveAction.comp H.op.subtype_injective) p).act h).asIso.hom ≫
        (naiveLevelRestrictIso p).hom =
      (naiveLevelRestrictIso p).hom ≫ ((gammaNaiveKatzMazurQuotientData H).act h).asIso.hom := by
  refine naiveLevel_hom_ext fun X α ↦ ?_
  simp only [katzMazurQuotientDataOfFreeRestrict_act, katzMazurQuotientDataOfFree_act,
    restrictAction_asIso_hom, NatTrans.comp_app_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
    Functor.whiskerLeft_app, naiveLevelEquiv_gammaNaiveAction_hom_app]
  -- `α` is a structure on the image of `X` in `Ell/B` by definition of `restrict`
  rw [naiveLevelEquiv_naiveLevelRestrictIso_hom_app, naiveLevelEquiv_naiveLevelRestrictIso_hom_app]
  exact naiveLevelEquiv_gammaNaiveAction_hom_app _ _ α

/-- **The problem `[Γ(N)]/H` does not depend on the base**: over `Ell/B'` it is the restriction of
the problem `[Γ(N)]/H` over `Ell/B` along `p : B' ⟶ B`. -/
noncomputable def gammaNaiveQuotientRestrictIso :
    (gammaNaiveQuotient B H).restrict p ≅ gammaNaiveQuotient B' H :=
  (katzMazurQuotientDataOfFreeRestrict _ _ p).isoOfIso (gammaNaiveKatzMazurQuotientData H)
    (naiveLevelRestrictIso p) (act_comp_naiveLevelRestrictIso_hom H p)

/-- The comparison `gammaNaiveQuotientRestrictIso` is compatible with the projections from
`[Γ(N)]`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_gammaNaiveQuotientπ_comp_gammaNaiveQuotientRestrictIso_hom :
    Functor.whiskerLeft (EllObj.map p).op (gammaNaiveQuotientπ B H) ≫
        (gammaNaiveQuotientRestrictIso H p).hom =
      (naiveLevelRestrictIso p).hom ≫ gammaNaiveQuotientπ B' H := by
  simpa [gammaNaiveQuotientRestrictIso] using KatzMazurQuotientData.q_comp_isoOfIso_hom _ _ _
    (act_comp_naiveLevelRestrictIso_hom H p)

/-- The inverse of `gammaNaiveQuotientRestrictIso` is compatible with the projections from
`[Γ(N)]`. -/
@[reassoc (attr := simp)]
theorem gammaNaiveQuotientπ_comp_gammaNaiveQuotientRestrictIso_inv :
    gammaNaiveQuotientπ B' H ≫ (gammaNaiveQuotientRestrictIso H p).inv =
      (naiveLevelRestrictIso p).inv ≫
        Functor.whiskerLeft (EllObj.map p).op (gammaNaiveQuotientπ B H) := by
  simpa [gammaNaiveQuotientRestrictIso] using KatzMazurQuotientData.q_comp_isoOfIso_inv _ _ _
    (act_comp_naiveLevelRestrictIso_hom H p)

end TauCeti.AlgebraicGeometry.ModuliProblem
