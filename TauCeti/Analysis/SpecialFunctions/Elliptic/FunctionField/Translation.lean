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
  refine Eq.trans ?_ ((AlgEquiv.autCongr L.functionFieldEquiv σ).toAlgHom
    |>.apply_eq_of_integers_place_eq (x := mk z) ?_ (L.functionFieldEquiv f)).symm
  · simp [AlgEquiv.autCongr_apply, σ]
  ext g
  obtain ⟨g, rfl⟩ := L.functionFieldEquiv.surjective g
  rw [ValuationSubring.mem_comap, Place.mem_integers_iff, Place.mem_integers_iff]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgEquiv.toAlgHom_apply,
    AlgEquiv.autCongr_apply, AlgEquiv.trans_apply]
  rw [AlgEquiv.symm_apply_apply, ← valuation_pointEquivDegreeOnePlace_weierstrassPoint,
    ← valuation_pointEquivDegreeOnePlace_weierstrassPoint, hv]

open Filter Topology in
/-- Under uniformization, summing the translates of `g` by the points of `r i` for `i ∈ s`
and subtracting `c` corresponds to summing the translates of `f` by `r i` and subtracting `c`.
The translation parameters may repeat, and the identity for `F` need only hold outside a
closed discrete set. -/
theorem functionFieldEquiv_sum_translation_sub {L : PeriodPair} {ι : Type*}
    (s : Finset ι) (r : ι → ℂ) {f F : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) (hF : L.IsEllipticFunction F)
    {g : L.weierstrassCurve.toAffine.FunctionField}
    (hg : L.functionFieldEquiv g = hf.toMeromorphicFunction) (c : ℂ)
    (h : ∀ᶠ z in codiscrete ℂ, F z = ∑ i ∈ s, f (z + r i) - c) :
    L.functionFieldEquiv ((∑ i ∈ s, translation L.weierstrassCurve.toAffine
      (Point.equivBaseChangeSelf _ (L.weierstrassPoint (r i))) g) -
      algebraMap ℂ _ c) = hF.toMeromorphicFunction := by
  have ht (i : ι) : L.functionFieldEquiv (translation L.weierstrassCurve.toAffine
      (Point.equivBaseChangeSelf _ (L.weierstrassPoint (r i))) g) =
      L.toMeromorphicFunctionAlgHom ⟨_, mem_ellipticSubalgebra.mpr (hf.comp_add_const (r i))⟩ := by
    rw [functionFieldEquiv_translation, hg, hf.translateAlgEquiv_toMeromorphicFunction,
      toMeromorphicFunctionAlgHom_apply]
  rw [map_sub, map_sum, AlgEquiv.commutes, Finset.sum_congr rfl fun i _ ↦ ht i, ← map_sum,
    ← AlgHom.commutes L.toMeromorphicFunctionAlgHom c, ← map_sub,
    toMeromorphicFunctionAlgHom_apply]
  apply IsEllipticFunction.toMeromorphicFunction_congr
  filter_upwards [h] with z hz
  simp [hz]

open Filter Topology in
/-- An analytic translation multiplier is the quotient of the translated rational
function by the original one in the function field. -/
theorem translation_div_eq_of_add {f : ℂ → ℂ} (hf : L.IsEllipticFunction f)
    {g : L.weierstrassCurve.toAffine.FunctionFieldˣ}
    (hg : L.functionFieldEquiv g = hf.toMeromorphicFunction) {s u : ℂ}
    (hu : ∀ᶠ z in codiscrete ℂ, f (z + s) = u * f z) :
    translation L.weierstrassCurve.toAffine
      (Point.equivBaseChangeSelf _ (L.weierstrassPoint s)) g / g =
        algebraMap ℂ L.weierstrassCurve.toAffine.FunctionField u := by
  rw [div_eq_iff g.ne_zero]
  apply L.functionFieldEquiv.injective
  rw [functionFieldEquiv_translation, map_mul, AlgEquiv.commutes, hg,
    IsEllipticFunction.translateAlgEquiv_toMeromorphicFunction,
    ← IsEllipticFunction.toMeromorphicFunction_const,
    ← IsEllipticFunction.toMeromorphicFunction_mul]
  exact IsEllipticFunction.toMeromorphicFunction_congr _ _ hu

end PeriodPair
