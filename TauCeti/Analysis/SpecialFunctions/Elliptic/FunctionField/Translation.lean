/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Place
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.ScalarMap
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.AlgHom

/-!
# Translation under complex uniformization

Under `PeriodPair.functionFieldEquiv`, pullback by translation by the Weierstrass point of
`s` corresponds to pullback by addition of the class of `s` on the torus. In particular, a
translation multiplier computed on an elliptic function computes the multiplier of the
corresponding rational function. This permits the evaluation of the divisor definition of
the Weil pairing using analytic functions.

The sign follows from `WeierstrassCurve.Affine.translation_smul_pointEquivDegreeOnePlace`:
the automorphism moves the place at `P(z + s)` to the place at `P(z)`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8 and VI.3.
-/

public section

open TauCeti TauCeti.RiemannSurface WeierstrassCurve.Affine

namespace PeriodPair

variable (L : PeriodPair)

local notation "mk" => Quotient.mk (AddAction.orbitRel L.lattice ℂ)

/-- The function field comparison intertwines algebraic translation by `P(s)` with analytic
translation by the class of `s`, including at poles. -/
@[simp]
theorem functionFieldEquiv_translation (s : ℂ) (f : L.weierstrassCurve.toAffine.FunctionField) :
    L.functionFieldEquiv (translation L.weierstrassCurve.toAffine
      (Point.equivBaseChangeSelf _ (L.weierstrassPoint s)) f) =
        translateAlgEquiv (mk s) (L.functionFieldEquiv f) := by
  apply MeromorphicFunction.ext
  intro x
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  rw [translateAlgEquiv_apply, ← L.lattice.orbitRelQuotient_mk_add]
  let σ := translation L.weierstrassCurve.toAffine
    (Point.equivBaseChangeSelf _ (L.weierstrassPoint s))
  have hv (g : L.weierstrassCurve.toAffine.FunctionField) :
      (pointEquivDegreeOnePlace _ (L.weierstrassPoint z)).val.valuation (σ g) =
        (pointEquivDegreeOnePlace _ (L.weierstrassPoint (z + s))).val.valuation g := by
    rw [← Place.valuation_smul_apply σ _ g, L.weierstrassPoint_add,
      translation_smul_pointEquivDegreeOnePlace, add_sub_cancel_right]
  refine Eq.trans ?_ (MeromorphicFunction.apply_eq_of_integers_place_eq
    (AlgEquiv.autCongr L.functionFieldEquiv σ).toAlgHom (x := mk z) ?_
    (L.functionFieldEquiv f)).symm
  · simp [AlgEquiv.autCongr_apply, σ]
  ext g
  obtain ⟨g, rfl⟩ := L.functionFieldEquiv.surjective g
  rw [ValuationSubring.mem_comap, Place.mem_integers_iff, Place.mem_integers_iff]
  change _ ↔ (MeromorphicFunction.place (mk z)).valuation
    (L.functionFieldEquiv (σ (L.functionFieldEquiv.symm (L.functionFieldEquiv g)))) ≤ 1
  rw [AlgEquiv.symm_apply_apply, ← valuation_pointEquivDegreeOnePlace_weierstrassPoint,
    ← valuation_pointEquivDegreeOnePlace_weierstrassPoint, hv]

end PeriodPair
