/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport

/-!
# The local polynomial depends only on the curve and on the local ring up to isomorphism

Mathlib's `WeierstrassCurve.localPolynomial` is defined through the minimal equation
`WeierstrassCurve.minimal`, which is picked by choice. For an elliptic curve this choice does not
matter: two minimal equations are related by a change of variables defined over the discrete
valuation ring, so they have the same reduction type and isomorphic reductions. This file proves
that the local polynomial can be computed from any minimal equation, and is therefore unchanged by
a change of variables.

It then transports the local polynomial along isomorphisms. Let `e : R ≃+* R'` be an isomorphism
of discrete valuation rings and `σ : K ≃+* K'` an isomorphism of their fraction fields extending
it. Then `σ` carries integral, minimal, good, multiplicative and split multiplicative equations to
equations of the same kind, the reduction of `W.map σ` is the reduction of `W` read through the
induced isomorphism of residue fields, and the local polynomial of `W.map σ` over `R'` is the local
polynomial of `W` over `R`. This is what lets one compare local factors computed over two models of
the same local field, such as the completion of `ℚ` at a prime and the `p`-adic numbers.

## Main results

* `WeierstrassCurve.localPolynomial_eq_of_isMinimal`: the local polynomial of an elliptic curve
  given by a minimal equation is computed from that equation.
* `WeierstrassCurve.localPolynomial_smul` and `WeierstrassCurve.localEulerFactor_smul`: the local
  polynomial and the local Euler factor of an elliptic curve are invariant under changes of
  variables.
* `WeierstrassCurve.isMinimal_map_ringEquiv_iff`,
  `WeierstrassCurve.hasGoodReduction_map_ringEquiv_iff`,
  `WeierstrassCurve.hasMultiplicativeReduction_map_ringEquiv_iff` and
  `WeierstrassCurve.hasSplitMultiplicativeReduction_map_ringEquiv_iff`: minimality and the
  reduction types transport along `σ`.
* `WeierstrassCurve.reduction_map_ringEquiv`: so does the reduction.
* `WeierstrassCurve.localPolynomial_map_ringEquiv` and
  `WeierstrassCurve.localEulerFactor_map_ringEquiv`: the local polynomial and the local Euler factor
  of an elliptic curve transport along `σ`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VII.1 and Appendix C.16.
-/

public section

namespace WeierstrassCurve

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial

section MinimalModel

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Two minimal models of an elliptic curve have reductions with equally many points**: the
reductions are related by a change of variables over the residue field. -/
theorem natCard_point_reduction_eq_of_isMinimal_smul {W₁ W₂ : WeierstrassCurve K}
    [IsMinimal R W₁] [IsMinimal R W₂] [W₁.IsElliptic] (D : VariableChange K) (hD : D • W₁ = W₂) :
    Nat.card (W₂.reduction R).toAffine.Point = Nat.card (W₁.reduction R).toAffine.Point := by
  obtain ⟨C, hC⟩ := exists_smul_reduction_eq_of_isMinimal_smul R D hD
  rw [← hC]
  exact Nat.card_congr (Affine.Point.equivVariableChange _ C)

open Classical in
/-- **The local polynomial can be read off any minimal equation.** For an elliptic curve given by
an equation `W` that is minimal over `R`, the local polynomial is `1 - a T + q T²` with
`a = q + 1 - #V(k)` if `W` has good reduction, `1 - T` at split multiplicative reduction, `1 + T`
at nonsplit multiplicative reduction, and `1` at additive reduction, where `V` is the reduction of
`W` and `q` the cardinality of the residue field `k`. This is the definition of
`WeierstrassCurve.localPolynomial` with `W` in place of the chosen minimal equation. -/
theorem localPolynomial_eq_of_isMinimal (W : WeierstrassCurve K) [IsMinimal R W] [W.IsElliptic] :
    W.localPolynomial R =
      if W.HasGoodReduction R then
        1 - C ((Nat.card (ResidueField R) : ℤ) + 1 - Nat.card (W.reduction R).toAffine.Point) * X +
          C (Nat.card (ResidueField R) : ℤ) * X ^ 2
      else if W.HasSplitMultiplicativeReduction R then 1 - X
      else if W.HasMultiplicativeReduction R then 1 + X
      else 1 := by
  obtain ⟨D, hD⟩ := W.exists_smul_eq_minimal R
  rw [localPolynomial, hasGoodReduction_iff_of_isMinimal_smul R D hD,
    hasSplitMultiplicativeReduction_iff_of_isMinimal_smul R D hD,
    hasMultiplicativeReduction_iff_of_isMinimal_smul R D hD,
    natCard_point_reduction_eq_of_isMinimal_smul R D hD]

/-- **The local polynomial of an elliptic curve is invariant under changes of variables.** It is an
invariant of the curve, not of the equation presenting it. -/
@[simp]
theorem localPolynomial_smul (D : VariableChange K) (W : WeierstrassCurve K) [W.IsElliptic] :
    (D • W).localPolynomial R = W.localPolynomial R := by
  obtain ⟨C, hC⟩ := exists_smul_minimal_eq_minimal R D W
  rw [localPolynomial, localPolynomial, hasGoodReduction_iff_of_isMinimal_smul R C hC,
    hasSplitMultiplicativeReduction_iff_of_isMinimal_smul R C hC,
    hasMultiplicativeReduction_iff_of_isMinimal_smul R C hC,
    natCard_point_reduction_eq_of_isMinimal_smul R C hC]

/-- **The local Euler factor of an elliptic curve is invariant under changes of variables.** -/
@[simp]
theorem localEulerFactor_smul (D : VariableChange K) (W : WeierstrassCurve K) [W.IsElliptic] :
    (D • W).localEulerFactor R = W.localEulerFactor R := by
  rw [localEulerFactor, localEulerFactor, localPowerSeries, localPowerSeries,
    localPolynomial_smul]

end MinimalModel

section RingEquiv

variable {R R' : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing R']
  [IsDomain R'] [IsDiscreteValuationRing R'] {K K' : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] [Field K'] [Algebra R' K'] [IsFractionRing R' K']
  (e : R ≃+* R') {σ : K ≃+* K'} (hσ : ∀ r, σ (algebraMap R K r) = algebraMap R' K' (e r))

include hσ

omit [IsDomain R] [IsDiscreteValuationRing R] [IsDomain R'] [IsDiscreteValuationRing R']
  [IsFractionRing R K] [IsFractionRing R' K'] in
/-- The inverse isomorphisms are compatible as well. -/
private theorem symm_algebraMap (r : R') :
    σ.symm (algebraMap R' K' r) = algebraMap R K (e.symm r) := by
  rw [RingEquiv.symm_apply_eq, hσ, RingEquiv.apply_symm_apply]

/-- `σ` is an isometry for the valuations of the two discrete valuation rings. -/
private theorem valuation_map (x : K) :
    valuation K' (maximalIdeal R') (σ x) = valuation K (maximalIdeal R) x :=
  valuation_ringEquiv e hσ (map_ringEquiv_maximalIdeal e).symm x

omit hσ in
/-- Mapping along `σ` and then along `σ.symm` gives back the original equation. -/
private theorem map_map_symm (σ : K ≃+* K') (W : WeierstrassCurve K) :
    (W.map (σ : K →+* K')).map (σ.symm : K' →+* K) = W := by
  rw [map_map, RingEquiv.symm_comp, map_id]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsDomain R'] [IsDiscreteValuationRing R']
  [IsFractionRing R K] [IsFractionRing R' K'] in
/-- The base change to `K'` of the image under `e` of an equation over `R` is the image under `σ`
of its base change to `K`. -/
private theorem baseChange_map (W₀ : WeierstrassCurve R) :
    (W₀.map (e : R →+* R')).baseChange K' = (W₀.baseChange K).map (σ : K →+* K') := by
  rw [baseChange, baseChange, map_map, map_map]
  congr 1
  ext r
  exact (hσ r).symm

omit [IsDomain R] [IsDiscreteValuationRing R] [IsDomain R'] [IsDiscreteValuationRing R']
  [IsFractionRing R K] [IsFractionRing R' K'] in
/-- **Integrality transports along `σ`.** -/
theorem IsIntegral.map_ringEquiv (W : WeierstrassCurve K) [IsIntegral R W] :
    IsIntegral R' (W.map (σ : K →+* K')) :=
  ⟨(W.integralModel R).map (e : R →+* R'), by
    rw [baseChange_map e hσ, baseChange_integralModel_eq]⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [IsDomain R'] [IsDiscreteValuationRing R']
  [IsFractionRing R K] in
/-- **The integral model of the image under `σ` is the image under `e` of the integral model.** -/
theorem integralModel_map_ringEquiv (W : WeierstrassCurve K) [IsIntegral R W]
    [IsIntegral R' (W.map (σ : K →+* K'))] :
    (W.map (σ : K →+* K')).integralModel R' = (W.integralModel R).map (e : R →+* R') :=
  integralModel_eq_of_baseChange_eq (by rw [baseChange_map e hσ, baseChange_integralModel_eq])

/-- **Minimality transports along `σ`.** -/
theorem IsMinimal.map_ringEquiv (W : WeierstrassCurve K) [IsMinimal R W] :
    IsMinimal R' (W.map (σ : K →+* K')) := by
  have := IsIntegral.map_ringEquiv e hσ W
  obtain ⟨D, hD⟩ := (W.map (σ : K →+* K')).exists_smul_eq_minimal R'
  set M := (W.map (σ : K →+* K')).minimal R'
  -- pulled back along `σ`, the minimal equation `M` is an integral model of `W`, so its
  -- discriminant is no closer to a unit than that of `W`
  have := IsIntegral.map_ringEquiv e.symm (symm_algebraMap e hσ) M
  have hM : D.map (σ.symm : K' →+* K) • W = M.map (σ.symm : K' →+* K) := by
    conv_lhs => rw [← map_map_symm σ W]
    rw [map_variableChange, hD]
  have hle := valuation_Δ_le_of_isMinimal_smul R _ hM
  have hD' : D⁻¹ • M = W.map (σ : K →+* K') := by rw [← hD, inv_smul_smul]
  refine isMinimal_of_valuation_Δ_eq_of_isMinimal_smul R' D⁻¹ hD'
    (le_antisymm (valuation_Δ_le_of_isMinimal_smul R' D⁻¹ hD') ?_)
  rw [map_Δ, RingHom.coe_coe, ← valuation_map e hσ, ← valuation_map e hσ W.Δ,
    RingEquiv.apply_symm_apply] at hle
  rwa [map_Δ, RingHom.coe_coe]

/-- **Minimality is unchanged by `σ`.** -/
theorem isMinimal_map_ringEquiv_iff (W : WeierstrassCurve K) :
    IsMinimal R' (W.map (σ : K →+* K')) ↔ IsMinimal R W := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsMinimal.map_ringEquiv e hσ W⟩
  rw [← map_map_symm σ W]
  exact IsMinimal.map_ringEquiv e.symm (symm_algebraMap e hσ) _

/-- **Good reduction is unchanged by `σ`.** -/
theorem hasGoodReduction_map_ringEquiv_iff (W : WeierstrassCurve K) :
    (W.map (σ : K →+* K')).HasGoodReduction R' ↔ W.HasGoodReduction R := by
  rw [hasGoodReduction_iff, hasGoodReduction_iff, isMinimal_map_ringEquiv_iff e hσ, map_Δ,
    RingHom.coe_coe, valuation_map e hσ]

/-- **Multiplicative reduction is unchanged by `σ`.** -/
theorem hasMultiplicativeReduction_map_ringEquiv_iff (W : WeierstrassCurve K) :
    (W.map (σ : K →+* K')).HasMultiplicativeReduction R' ↔ W.HasMultiplicativeReduction R := by
  rw [hasMultiplicativeReduction_iff, hasMultiplicativeReduction_iff,
    isMinimal_map_ringEquiv_iff e hσ, map_Δ, map_c₄, RingHom.coe_coe, valuation_map e hσ,
    valuation_map e hσ]

/-- **Reduction commutes with `σ`**: the reduction of the image under `σ` of a minimal equation is
the image of its reduction under the isomorphism of residue fields induced by `e`. -/
theorem reduction_map_ringEquiv (W : WeierstrassCurve K) [IsMinimal R W]
    [IsMinimal R' (W.map (σ : K →+* K'))] :
    (W.map (σ : K →+* K')).reduction R' =
      (W.reduction R).map (ResidueField.mapEquiv e : ResidueField R →+* ResidueField R') := by
  rw [reduction, reduction, integralModel_map_ringEquiv e hσ, map_map, map_map]
  exact congrArg _ (RingHom.ext fun r ↦ by simp)

/-- **Split multiplicative reduction is unchanged by `σ`.** -/
theorem hasSplitMultiplicativeReduction_map_ringEquiv_iff (W : WeierstrassCurve K) :
    (W.map (σ : K →+* K')).HasSplitMultiplicativeReduction R' ↔
      W.HasSplitMultiplicativeReduction R := by
  by_cases hm : W.HasMultiplicativeReduction R
  · have hm' := (hasMultiplicativeReduction_map_ringEquiv_iff e hσ W).mpr hm
    have := hm.toIsMinimal
    have := hm'.toIsMinimal
    rw [← hm.splits_nodePolynomial_reduction_iff, ← hm'.splits_nodePolynomial_reduction_iff,
      reduction_map_ringEquiv e hσ, map_nodePolynomial]
    set φ := ResidueField.mapEquiv e
    refine ⟨fun hs ↦ ?_, fun hs ↦ hs.map _⟩
    simpa [Polynomial.map_map] using hs.map (φ.symm : ResidueField R' →+* ResidueField R)
  · exact iff_of_false (fun hs ↦ hm ((hasMultiplicativeReduction_map_ringEquiv_iff e hσ W).mp
      hs.toHasMultiplicativeReduction)) fun hs ↦ hm hs.toHasMultiplicativeReduction

/-- **The local polynomial of an elliptic curve transports along `σ`**: the local polynomial over
`R'` of the image of `W` under `σ` is the local polynomial of `W` over `R`. -/
theorem localPolynomial_map_ringEquiv (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.map (σ : K →+* K')).localPolynomial R' = W.localPolynomial R := by
  obtain ⟨D, hD⟩ := W.exists_smul_eq_minimal R
  have := IsMinimal.map_ringEquiv e hσ (W.minimal R)
  -- the reductions are identified along the isomorphism `φ` of residue fields
  have hcard (V : WeierstrassCurve (ResidueField R)) (φ : ResidueField R ≃+* ResidueField R') :
      Nat.card (V.map (φ : ResidueField R →+* ResidueField R')).toAffine.Point =
        Nat.card V.toAffine.Point :=
    (Nat.card_congr (Equiv.ofBijective _
      ⟨Affine.Point.mapAlong_injective _ φ.injective,
        Affine.Point.mapAlong_surjective _ φ.injective φ.surjective⟩)).symm
  rw [← localPolynomial_smul R' (D.map (σ : K →+* K')), map_variableChange, hD,
    ← localPolynomial_smul R D, hD, localPolynomial_eq_of_isMinimal R',
    localPolynomial_eq_of_isMinimal R, hasGoodReduction_map_ringEquiv_iff e hσ,
    hasSplitMultiplicativeReduction_map_ringEquiv_iff e hσ,
    hasMultiplicativeReduction_map_ringEquiv_iff e hσ, reduction_map_ringEquiv e hσ, hcard,
    Nat.card_congr (ResidueField.mapEquiv e).toEquiv]

/-- **The local Euler factor of an elliptic curve transports along `σ`.** -/
theorem localEulerFactor_map_ringEquiv (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.map (σ : K →+* K')).localEulerFactor R' = W.localEulerFactor R := by
  rw [localEulerFactor, localEulerFactor, localPowerSeries, localPowerSeries,
    localPolynomial_map_ringEquiv e hσ, Nat.card_congr (ResidueField.mapEquiv e).toEquiv]

end RingEquiv

end WeierstrassCurve

end
