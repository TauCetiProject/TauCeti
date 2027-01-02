/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Free
import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.UniversalProperty

/-!
# Quotients of the moduli problem `[Γ₁(N)]` by diamond operators

Let `N` be invertible on a scheme `B`. The group `(ℤ/Nℤ)ˣ` acts on the moduli problem `[Γ₁(N)]` over
`Ell/B` by the diamond operators `⟨a⟩(E, P) = (E, aP)`, and the action is free
(`TauCeti.AlgebraicGeometry.ModuliProblem.actsFreely_gammaOneDiamond`). Since `[Γ₁(N)]` is finite
étale over `Ell/B`, every subgroup `H` of `(ℤ/Nℤ)ˣ` has a Katz–Mazur quotient `[Γ₁(N)]/H`, which is
again finite étale over `Ell/B`. For `H = (ℤ/Nℤ)ˣ` the moduli problem `[Γ₀(N)]` is such a quotient
(`TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroKatzMazurQuotientData`).

Note that `⟨-1⟩` acts nontrivially on `[Γ₁(N)]` for `N ≥ 3`, although `(E, P)` and `(E, -P)` are
isomorphic: moduli problems record level structures on a fixed elliptic curve.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneQuotient hN H`: the moduli problem `[Γ₁(N)]/H`
  over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneQuotientRelRepData hN H`: its representing
  schemes, the quotients of those of `[Γ₁(N)]` by `H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneQuotientπ hN H`: the projection
  `[Γ₁(N)] ⟶ [Γ₁(N)]/H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneKatzMazurQuotientData hN H`: it is the
  Katz–Mazur quotient of `[Γ₁(N)]` by `H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneQuotientRestrictIso hN H hN' p`: the restriction
  of `[Γ₁(N)]/H` along `p : B' ⟶ B` is the problem `[Γ₁(N)]/H` over `Ell/B'`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaOneQuotientRelRepData`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaOneQuotientRelRepData`:
  `[Γ₁(N)]/H` is finite étale over `Ell/B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 7.1.3 and 7.4.2.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {N : ℕ} [NeZero N] (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
  (H : Subgroup (ZMod N)ˣ)

/-- The moduli problem `[Γ₁(N)]/H` over `Ell/B`, for `N` invertible on `B` and a subgroup `H` of
`(ℤ/Nℤ)ˣ` acting on points of exact order `N` by the diamond operators.

This is an abbreviation for `freeQuotient`, as are the next three definitions for the corresponding
constructions, so that all results on `freeQuotient` apply to `[Γ₁(N)]/H`: its elements
(`ofCartesianFamilyEquiv`), and the fact that the projection is a finite étale `H`-torsor on
representing schemes (`isPullback_mapRep_freeQuotientπ_left`). Its universal property is
`KatzMazurQuotientData.existsUnique_desc`, applied to `gammaOneKatzMazurQuotientData`. -/
noncomputable abbrev gammaOneQuotient : ModuliProblem B :=
  freeQuotient (hasProperty_isAffineHom_gammaOneRelRepData B N)
    ((actsFreely_gammaOneDiamond hN).comp H.subtype_injective)

/-- The **projection** `[Γ₁(N)] ⟶ [Γ₁(N)]/H`. -/
noncomputable abbrev gammaOneQuotientπ : gammaOne B N ⟶ gammaOneQuotient hN H :=
  freeQuotientπ _ _

/-- The moduli problem `[Γ₁(N)]/H` is relatively representable, by the quotients by `H` of the
schemes representing `[Γ₁(N)]`. -/
noncomputable abbrev gammaOneQuotientRelRepData : (gammaOneQuotient hN H).RelRepData :=
  freeQuotientRelRepData _ _

/-- The moduli problem `[Γ₁(N)]/H` is the Katz–Mazur quotient of `[Γ₁(N)]` by `H`. -/
noncomputable abbrev gammaOneKatzMazurQuotientData :
    KatzMazurQuotientData (gammaOne B N) (gammaOneQuotient hN H) H :=
  katzMazurQuotientDataOfFree _ _

/-- The moduli problem `[Γ₁(N)]/H` is finite over `Ell/B`. -/
theorem hasProperty_isFinite_gammaOneQuotientRelRepData :
    (gammaOneQuotientRelRepData hN H).HasProperty @IsFinite :=
  hasProperty_isFinite_freeQuotientRelRepData _ _ (hasProperty_isFinite_gammaOneRelRepData B N)

/-- The moduli problem `[Γ₁(N)]/H` is étale over `Ell/B`. -/
theorem hasProperty_etale_gammaOneQuotientRelRepData :
    (gammaOneQuotientRelRepData hN H).HasProperty @Etale :=
  hasProperty_etale_freeQuotientRelRepData _ _ (hasProperty_etale_gammaOneRelRepData B N hN)

variable {B' : Scheme.{u}} (hN' : ∀ b : B', (N : B'.residueField b) ≠ 0) (p : B' ⟶ B)

/-- The action of `H` on `[Γ₁(N)]` over `Ell/B'` is the restriction of the action over `Ell/B`. -/
private theorem act_comp_gammaOneRestrictIso_hom (h : H) :
    ((katzMazurQuotientDataOfFreeRestrict (B := B) (hasProperty_isAffineHom_gammaOneRelRepData B N)
      ((actsFreely_gammaOneDiamond hN).comp H.subtype_injective) p).act h).asIso.hom ≫
        (gammaOneRestrictIso p).hom =
      (gammaOneRestrictIso p).hom ≫ ((gammaOneKatzMazurQuotientData hN' H).act h).asIso.hom := by
  refine gammaOne_hom_ext fun X α ↦ ?_
  simp only [katzMazurQuotientDataOfFreeRestrict_act, katzMazurQuotientDataOfFree_act,
    restrictAction_asIso_hom, NatTrans.comp_app_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
    Functor.whiskerLeft_app, gammaOneDiamond_asIso_hom, gammaOneEquiv_gammaOneDiamondHom_app]
  -- `α` is a structure on the image of `X` in `Ell/B` by definition of `restrict`
  rw [gammaOneEquiv_gammaOneRestrictIso_hom_app, gammaOneEquiv_gammaOneRestrictIso_hom_app]
  exact gammaOneEquiv_gammaOneDiamondHom_app _ _ α

/-- **The problem `[Γ₁(N)]/H` does not depend on the base**: over `Ell/B'` it is the restriction of
the problem `[Γ₁(N)]/H` over `Ell/B` along `p : B' ⟶ B`. -/
noncomputable def gammaOneQuotientRestrictIso :
    (gammaOneQuotient hN H).restrict p ≅ gammaOneQuotient hN' H :=
  (katzMazurQuotientDataOfFreeRestrict _ _ p).isoOfIso (gammaOneKatzMazurQuotientData hN' H)
    (gammaOneRestrictIso p) (act_comp_gammaOneRestrictIso_hom hN H hN' p)

/-- The comparison `gammaOneQuotientRestrictIso` is compatible with the projections from
`[Γ₁(N)]`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_gammaOneQuotientπ_comp_gammaOneQuotientRestrictIso_hom :
    Functor.whiskerLeft (EllObj.map p).op (gammaOneQuotientπ hN H) ≫
        (gammaOneQuotientRestrictIso hN H hN' p).hom =
      (gammaOneRestrictIso p).hom ≫ gammaOneQuotientπ hN' H := by
  simpa [gammaOneQuotientRestrictIso] using KatzMazurQuotientData.q_comp_isoOfIso_hom _ _ _
    (act_comp_gammaOneRestrictIso_hom hN H hN' p)

/-- The inverse of `gammaOneQuotientRestrictIso` is compatible with the projections from
`[Γ₁(N)]`. -/
@[reassoc (attr := simp)]
theorem gammaOneQuotientπ_comp_gammaOneQuotientRestrictIso_inv :
    gammaOneQuotientπ hN' H ≫ (gammaOneQuotientRestrictIso hN H hN' p).inv =
      (gammaOneRestrictIso p).inv ≫
        Functor.whiskerLeft (EllObj.map p).op (gammaOneQuotientπ hN H) := by
  simpa [gammaOneQuotientRestrictIso] using KatzMazurQuotientData.q_comp_isoOfIso_inv _ _ _
    (act_comp_gammaOneRestrictIso_hom hN H hN' p)

end TauCeti.AlgebraicGeometry.ModuliProblem
