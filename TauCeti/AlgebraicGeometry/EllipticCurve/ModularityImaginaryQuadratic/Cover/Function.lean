/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Divisor
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Place
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Negation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Divisor.Normalization
import TauCeti.RingTheory.Valuation.Basic

/-!
# The normalized function for an elliptic cyclic cover

For a point `R` on an elliptic curve over a field and an integer `n`, put `S = n • R`.
The divisor `(S) - (-S) - n(R) + n(-R)` is principal by the elliptic-curve group law.
Its coefficient at the origin is zero, so there is a unique function with this divisor and
value one at the origin. This is the function used as the right-hand side of the Kummer equation
for the cyclic cover. Pullback by negation takes the function to its reciprocal. The normalization
is preserved by isomorphisms of curves, that is, by isogenies of degree one
(`TauCeti.Isogeny.fieldPullback_coverFunction_pointMap`), and by extension of the
coefficient field.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  proof of Lemma 3.1.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : Affine F) [W.IsElliptic]

private theorem coeff_pushforward_pointEquivDegreeOnePlace (D : WeilDivisor W.Point)
    (P : W.Point) :
    (WeilDivisor.pushforward (fun Q ↦ (W.pointEquivDegreeOnePlace Q).val) D).coeff
      (W.pointEquivDegreeOnePlace P).val = D.coeff P :=
  WeilDivisor.coeff_pushforward_of_injective
    (Subtype.val_injective.comp W.pointEquivDegreeOnePlace.injective) D P

variable [DecidableEq F]

private theorem existsUnique_coverFunction (n : ℤ) (R : W.Point) :
    ∃! f : W.FunctionFieldˣ, Divisor.principal W.isFunctionField f =
      WeilDivisor.pushforward (fun P ↦ (W.pointEquivDegreeOnePlace P).val)
        (WeilDivisor.coverDivisor n R (n • R)) ∧
      (Place.infinity W).valuation ((f : W.FunctionField) - 1) < 1 := by
  classical
  let place (P : W.Point) := (W.pointEquivDegreeOnePlace P).val
  refine Divisor.existsUnique_principal_eq_and_valuation_sub_one_lt W.isFunctionField
    (Place.infinity W) Place.degree_infinity ?_ ?_
  · have hdiff (P : W.Point) : (WeilDivisor.pointDifference P (-P)).coeff 0 = 0 := by
      rcases eq_or_ne P 0 with rfl | hP
      · simp [WeilDivisor.pointDifference]
      · simp [WeilDivisor.pointDifference, hP.symm, Ne.symm (neg_ne_zero.mpr hP)]
    rw [← W.coe_pointEquivDegreeOnePlace_zero, W.coeff_pushforward_pointEquivDegreeOnePlace,
      ← Point.zero_def]
    simp only [WeilDivisor.coverDivisor_eq_sub, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
      hdiff, mul_zero, sub_zero]
  · let d (P Q : W.Point) : (Divisor.degree (k := F) (F := W.FunctionField)).ker :=
      ⟨WeilDivisor.ofPoint (place P) - WeilDivisor.ofPoint (place Q),
        W.ofPoint_sub_ofPoint_mem_ker_degree P Q⟩
    have hd (P Q : W.Point) : W.divisorSum (d P Q) = P - Q :=
      W.divisorSum_ofPoint_sub_ofPoint P Q
    have hab := WeilDivisor.linearCombination_coverDivisor_eq_zero_of_smul_eq n R rfl
    obtain ⟨f, hf⟩ := W.divisorSum_eq_zero_iff
      (D := d (n • R) (-(n • R)) - n • d R (-R)) |>.mp (by
        rw [map_sub, map_zsmul, hd, hd]
        simpa only [WeilDivisor.coverDivisor_eq_sub, map_sub, map_zsmul,
          WeilDivisor.linearCombination_pointDifference] using hab)
    exact ⟨f, by simpa only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, d, place,
      WeilDivisor.coverDivisor_eq_sub, map_sub, map_zsmul, WeilDivisor.pushforward_ofPoint,
      WeilDivisor.pointDifference] using hf⟩

/-- The function with divisor `(S) - (-S) - n(R) + n(-R)` for `S = n • R`, normalized to have
value one at the origin. The divisor formula includes cancellation when marked points coincide. -/
noncomputable def coverFunction (n : ℤ) (R : W.Point) : W.FunctionFieldˣ :=
  (W.existsUnique_coverFunction n R).exists.choose

/-- The principal divisor of the normalized cover function is the formal cover divisor transported
to the places of the curve. -/
theorem principal_coverFunction (n : ℤ) (R : W.Point) :
    Divisor.principal W.isFunctionField (W.coverFunction n R) =
      WeilDivisor.pushforward (fun P ↦ (W.pointEquivDegreeOnePlace P).val)
        (WeilDivisor.coverDivisor n R (n • R)) :=
  (W.existsUnique_coverFunction n R).exists.choose_spec.1

/-- The normalized cover function has value one at the origin. -/
theorem valuation_coverFunction_sub_one_lt (n : ℤ) (R : W.Point) :
    (Place.infinity W).valuation ((W.coverFunction n R : W.FunctionField) - 1) < 1 :=
  (W.existsUnique_coverFunction n R).exists.choose_spec.2

/-- The divisor and the value at the origin determine the cover function. -/
theorem eq_coverFunction_of_principal_eq_of_valuation_sub_one_lt {n : ℤ} {R : W.Point}
    {f : W.FunctionFieldˣ}
    (hdiv : Divisor.principal W.isFunctionField f =
      WeilDivisor.pushforward (fun P ↦ (W.pointEquivDegreeOnePlace P).val)
        (WeilDivisor.coverDivisor n R (n • R)))
    (hvalue : (Place.infinity W).valuation ((f : W.FunctionField) - 1) < 1) :
    f = W.coverFunction n R :=
  Divisor.eq_of_principal_eq_of_valuation_sub_one_lt W.isFunctionField (Place.infinity W)
    (hdiv.trans (W.principal_coverFunction n R).symm) hvalue
    (W.valuation_coverFunction_sub_one_lt n R)

/-- The order at any rational point is its coefficient in the formal cover divisor. -/
theorem ord_coverFunction (n : ℤ) (R P : W.Point) :
    (W.pointEquivDegreeOnePlace P).val.ord (W.coverFunction n R : W.FunctionField) =
      (WeilDivisor.coverDivisor n R (n • R)).coeff P := by
  rw [← Divisor.coeff_principal W.isFunctionField, W.principal_coverFunction,
    W.coeff_pushforward_pointEquivDegreeOnePlace]

/-- If the marked point `n • R` is distinct from its negative and from both `R` and `-R`, then
the cover function has a simple zero there. -/
theorem ord_coverFunction_zsmul_eq_one (n : ℤ) (R : W.Point)
    (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R) :
    (W.pointEquivDegreeOnePlace (n • R)).val.ord (W.coverFunction n R : W.FunctionField) = 1 := by
  rw [W.ord_coverFunction, WeilDivisor.coverDivisor_eq_sub]
  simp [WeilDivisor.pointDifference, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, hS, hR, hnegR]

/-- If the marked point `n • R` is distinct from its negative and from both `R` and `-R`, then
the cover function is not the constant `-1`, since it has a zero there. -/
theorem coverFunction_ne_neg_one (n : ℤ) (R : W.Point)
    (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R) :
    (W.coverFunction n R : W.FunctionField) ≠ -1 := fun h ↦ by
  have h1 := W.ord_coverFunction_zsmul_eq_one n R hS hR hnegR
  rw [h, Place.ord_neg, Place.ord_one] at h1
  exact zero_ne_one h1

/-- If the marked point `n • R` is distinct from its negative and from both `R` and `-R`, then
the cover function has a simple pole at `-(n • R)`. -/
theorem ord_coverFunction_neg_zsmul_eq_neg_one (n : ℤ) (R : W.Point)
    (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R) :
    (W.pointEquivDegreeOnePlace (-(n • R))).val.ord (W.coverFunction n R : W.FunctionField) =
      -1 := by
  have hnegR' : -(n • R) ≠ R := fun h ↦ hnegR (neg_eq_iff_eq_neg.mp h)
  rw [W.ord_coverFunction, WeilDivisor.coverDivisor_eq_sub]
  simp [WeilDivisor.pointDifference, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, hS.symm, hR,
    hnegR']

/-- Away from the places of `n • R` and `-(n • R)`, the order of the cover function is a multiple
of `n`: the remaining zeros and poles are those of order `n` at `-R` and `R`. -/
theorem dvd_ord_coverFunction (n : ℤ) (R : W.Point) {P : Place F W.FunctionField}
    (hP : P ≠ (W.pointEquivDegreeOnePlace (n • R)).val)
    (hnegP : P ≠ (W.pointEquivDegreeOnePlace (-(n • R))).val) :
    n ∣ P.ord (W.coverFunction n R : W.FunctionField) := by
  classical
  by_cases h : ∃ Q, (W.pointEquivDegreeOnePlace Q).val = P
  · obtain ⟨Q, rfl⟩ := h
    have hQ : Q ≠ n • R := fun h ↦ hP (h ▸ rfl)
    have hnegQ : Q ≠ -(n • R) := fun h ↦ hnegP (h ▸ rfl)
    rw [W.ord_coverFunction, WeilDivisor.coverDivisor_eq_sub, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_zsmul, WeilDivisor.coeff_pointDifference]
    simp [hQ, hnegQ]
  · -- A place that is not rational lies outside the support of the principal divisor.
    rw [← Divisor.coeff_principal W.isFunctionField, W.principal_coverFunction,
      WeilDivisor.coeff_pushforward, Finset.sum_eq_zero fun Q hQ ↦
        absurd ⟨Q, (Finset.mem_filter.mp hQ).2⟩ h]
    exact dvd_zero n

end WeierstrassCurve.Affine

namespace TauCeti.Isogeny

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Isomorphisms carry cover functions to cover functions.** Pulling the normalized cover
function of `φ R` back along an isogeny `φ` of degree one gives the normalized cover function of
`R`: the pullback of functions is then an isomorphism of function fields, which carries the places
of `φ P` to those of `P` and the origin to the origin. -/
theorem fieldPullback_coverFunction_pointMap {W₁ W₂ : Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁ W₂) (hφ : φ.degree = 1) (n : ℤ) (R : W₁.Point) :
    φ.fieldPullback (W₂.coverFunction n ((Isogeny.Hom.ofIsogeny φ).pointMap R) : W₂.FunctionField) =
      W₁.coverFunction n R := by
  have hb := φ.degree_eq_one_iff_bijective.1 hφ
  let τ := AlgEquiv.ofBijective φ.fieldPullback hb
  let e := Place.equivOfRingEquiv (RingEquiv.refl F) τ.toRingEquiv fun c ↦ by simp
  let g := W₂.coverFunction n ((Isogeny.Hom.ofIsogeny φ).pointMap R)
  let f := Units.map (τ.toRingEquiv : W₂.FunctionField →* W₁.FunctionField) g
  have hf : (f : W₁.FunctionField) = τ g := by simp [f]
  have hplace (P : W₁.Point) := Isogeny.Hom.map_pointEquivDegreeOnePlace_pointMap_ofIsogeny φ hb P
  suffices f = W₁.coverFunction n R by rw [← this, hf, AlgEquiv.ofBijective_apply]
  apply W₁.eq_coverFunction_of_principal_eq_of_valuation_sub_one_lt
  · have hcomp :
        e ∘ (fun P ↦ (W₂.pointEquivDegreeOnePlace P).val) ∘ (Isogeny.Hom.ofIsogeny φ).pointMap =
          fun P ↦ (W₁.pointEquivDegreeOnePlace P).val := by
      funext P
      simpa [e, Place.map_eq_equivOfRingEquiv] using hplace P
    -- transport the divisor of the cover function of `φ R` along `τ`, and push the formal cover
    -- divisor of `R` forward along the point map
    rw [← Divisor.domCongr_equivOfRingEquiv_principal (RingEquiv.refl F) τ.toRingEquiv
      (fun c ↦ by simp) W₂.isFunctionField W₁.isFunctionField, W₂.principal_coverFunction,
      ← Isogeny.Hom.pointMap_zsmul,
      ← WeilDivisor.pushforward_coverDivisor _ n (Isogeny.Hom.pointMap_neg _ R)
        (Isogeny.Hom.pointMap_neg _ (n • R)), ← hcomp]
    simp only [e, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
      WeilDivisor.pushforward_apply, Finsupp.mapDomain_comp]
  · rw [← W₁.coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def, ← hplace 0,
      Isogeny.Hom.pointMap_zero, Point.zero_def, W₂.coe_pointEquivDegreeOnePlace_zero,
      Place.valuation_map, map_sub, map_one, hf, AlgEquiv.symm_apply_apply]
    exact W₂.valuation_coverFunction_sub_one_lt n _

end TauCeti.Isogeny

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : Affine F) [W.IsElliptic] [DecidableEq F]

/-- The normalized cover function of `-R` is the reciprocal of that of `R`. -/
@[simp]
theorem coverFunction_neg (n : ℤ) (R : W.Point) :
    W.coverFunction n (-R) = (W.coverFunction n R)⁻¹ := by
  refine (W.eq_coverFunction_of_principal_eq_of_valuation_sub_one_lt ?_ ?_).symm
  · rw [Divisor.principal_inv, W.principal_coverFunction, ← map_neg]
    congr 1
    simp only [WeilDivisor.coverDivisor_eq_sub, WeilDivisor.pointDifference, smul_neg, neg_neg]
    module
  · rw [Units.val_inv_eq_inv_val]
    exact (Place.infinity W).valuation.map_inv_sub_one_lt_one
      (W.valuation_coverFunction_sub_one_lt n R)

/-- Pulling the cover function back along negation of the curve gives its reciprocal. -/
@[simp]
theorem fieldPullback_negIsogeny_coverFunction (n : ℤ) (R : W.Point) :
    (TauCeti.Isogeny.negIsogeny W).fieldPullback (W.coverFunction n R : W.FunctionField) =
      (W.coverFunction n R : W.FunctionField)⁻¹ := by
  have h := (Isogeny.negIsogeny W).fieldPullback_coverFunction_pointMap
    (Isogeny.degree_negIsogeny W) n (-R)
  rwa [Isogeny.Hom.ofIsogeny_negIsogeny, Isogeny.Hom.neg_pointMap, Isogeny.Hom.one_def,
    Isogeny.Hom.id_pointMap, neg_neg, coverFunction_neg, Units.val_inv_eq_inv_val] at h

/-- **Negation inverts the cover function**: the automorphism of `F(W)` induced by negation of the
curve sends the normalized cover function to its reciprocal. -/
@[simp]
theorem negFunctionFieldEquiv_coverFunction (n : ℤ) (R : W.Point) :
    W.negFunctionFieldEquiv (W.coverFunction n R : W.FunctionField) =
      (W.coverFunction n R : W.FunctionField)⁻¹ := by
  rw [negFunctionFieldEquiv_apply, fieldPullback_negIsogeny_coverFunction]

/-- The normalized cover function is carried to the normalized cover function on the new curve
by any change of the coefficient field. -/
theorem map_coverFunction {K : Type*} [Field K] [DecidableEq K] (σ : F →+* K) (n : ℤ)
    (R : W.Point) :
    Units.map (FunctionField.map W σ).toMonoidHom (W.coverFunction n R) =
      (W.map σ).coverFunction n (R.mapAlong σ σ.injective) := by
  apply (W.map σ).eq_coverFunction_of_principal_eq_of_valuation_sub_one_lt
  · rw [← Point.mapAlong_zsmul, ← WeilDivisor.pushforward_coverDivisor _ n
      (Point.mapAlong_neg _ _ R) (Point.mapAlong_neg _ _ (n • R))]
    simpa only [WeilDivisor.pushforward_apply, ← Finsupp.mapDomain_comp, Function.comp_def]
      using FunctionField.principal_map_eq_pushforward W σ (W.principal_coverFunction n R)
  · rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      ← map_one (FunctionField.map W σ), ← map_sub, ← Valuation.comap_apply,
      FunctionField.comap_valuation_infinity_map]
    exact W.valuation_coverFunction_sub_one_lt n R

/-- `map_coverFunction` for the underlying elements of the function fields. -/
theorem map_coe_coverFunction {K : Type*} [Field K] [DecidableEq K] (σ : F →+* K) (n : ℤ)
    (R : W.Point) :
    FunctionField.map W σ (W.coverFunction n R : W.FunctionField) =
      ((W.map σ).coverFunction n (R.mapAlong σ σ.injective) : (W.map σ).FunctionField) := by
  rw [← W.map_coverFunction, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

end WeierstrassCurve.Affine
