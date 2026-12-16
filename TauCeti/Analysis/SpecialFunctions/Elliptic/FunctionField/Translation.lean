/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Place
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.ScalarMap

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

open OnePoint TauCeti TauCeti.RiemannSurface WeierstrassCurve.Affine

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
  rcases eq_or_ne (L.functionFieldEquiv f (mk (z + s))) ∞ with hp | hp
  · rw [hp, ← not_ne_iff, ← valuation_pointEquivDegreeOnePlace_weierstrassPoint_le_one_iff,
      hv, valuation_pointEquivDegreeOnePlace_weierstrassPoint_le_one_iff, hp]
    exact fun h ↦ h rfl
  obtain ⟨c, hc⟩ := ne_infty_iff_exists.mp hp
  -- A finite value c is characterized by the vanishing of the difference with c.
  have hzero : L.functionFieldEquiv (σ (f - algebraMap ℂ _ c)) (mk z) =
      ((0 : ℂ) : OnePoint ℂ) := by
    rw [← valuation_pointEquivDegreeOnePlace_weierstrassPoint_lt_one_iff,
      hv, valuation_pointEquivDegreeOnePlace_weierstrassPoint_lt_one_iff,
      map_sub, AlgEquiv.commutes]
    exact MeromorphicFunction.sub_algebraMap_apply_eq_zero hc.symm
  simp only [map_sub, AlgEquiv.commutes] at hzero
  rw [← hc]
  simpa using MeromorphicFunction.add_apply_of_eq_coe hzero
    (congrFun (MeromorphicFunction.coe_algebraMap c) (mk z))

variable {L} in
/-- Translation of a descended elliptic function is descent of its translate. -/
theorem IsEllipticFunction.translateAlgEquiv_toMeromorphicFunction {f : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) (s : ℂ) :
    translateAlgEquiv (mk s) hf.toMeromorphicFunction =
      (hf.comp_add_const s).toMeromorphicFunction := by
  have h : ∀ z ∈ L.lattice, ((1 : ℂˣ) : ℂ) * z ∈ L.lattice := by simp
  refine Eq.trans ?_ ((affineComap_toMeromorphicFunction 1 s h hf).trans ?_)
  · apply MeromorphicFunction.ext
    intro x
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    simp [L.lattice.orbitRelQuotient_mk_add]
  · exact IsEllipticFunction.toMeromorphicFunction_congr _ _
      (Filter.Eventually.of_forall fun z ↦ by simp)

end PeriodPair
