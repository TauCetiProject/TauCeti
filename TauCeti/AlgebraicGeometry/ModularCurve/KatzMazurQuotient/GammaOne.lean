/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Free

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

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaOneQuotientRelRepData`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaOneQuotientRelRepData`:
  `[Γ₁(N)]/H` is finite étale over `Ell/B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 7.1.3 and 7.4.2.
-/

public section

open AlgebraicGeometry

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

end TauCeti.AlgebraicGeometry.ModuliProblem
