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
import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RingEquiv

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
it. The file `TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RingEquiv` shows that `σ`
carries minimal, good and multiplicative equations to equations of the same kind, and that the
reduction of `W.map σ` is the reduction of `W` read through the induced isomorphism of residue
fields. This file adds split multiplicative reduction, and concludes that the local polynomial of
`W.map σ` over `R'` is the local polynomial of `W` over `R`. This is what lets one compare local
factors computed over two models of the same local field, such as the completion of `ℚ` at a prime
and the `p`-adic numbers.

## Main results

* `WeierstrassCurve.localPolynomial_eq_of_isMinimal`: the local polynomial of an elliptic curve
  given by a minimal equation is computed from that equation.
* `WeierstrassCurve.localPolynomial_smul` and `WeierstrassCurve.localEulerFactor_smul`: the local
  polynomial and the local Euler factor of an elliptic curve are invariant under changes of
  variables.
* `WeierstrassCurve.hasSplitMultiplicativeReduction_map_ringEquiv_iff`: split multiplicative
  reduction transports along `σ`.
* `WeierstrassCurve.localPolynomial_map_ringEquiv` and
  `WeierstrassCurve.localEulerFactor_map_ringEquiv`: the local polynomial and the local Euler factor
  of an elliptic curve transport along `σ`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VII.1 and Appendix C.16.
-/

public section

namespace WeierstrassCurve

open IsDiscreteValuationRing IsLocalRing Polynomial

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
  -- reduce both sides to the chosen minimal equation `M` of `W` and to its image under `σ`
  obtain ⟨D, hD⟩ := W.exists_smul_eq_minimal R
  set M := W.minimal R
  have := IsMinimal.map_ringEquiv e hσ M
  have hW : W.localPolynomial R = M.localPolynomial R := by rw [← hD, localPolynomial_smul]
  have hW' : (W.map (σ : K →+* K')).localPolynomial R' =
      (M.map (σ : K →+* K')).localPolynomial R' := by
    rw [← hD, ← map_variableChange, localPolynomial_smul]
  -- the reductions of `M` and of its image are identified along the isomorphism of residue fields
  have hcard : Nat.card ((M.map (σ : K →+* K')).reduction R').toAffine.Point =
      Nat.card (M.reduction R).toAffine.Point := by
    classical
    rw [reduction_map_ringEquiv e hσ]
    exact Nat.card_congr
      (Affine.Point.mapAlongAddEquiv _ (ResidueField.mapEquiv e).bijective).toEquiv.symm
  -- so both local polynomials are computed from the same reduction type and point count
  rw [hW, hW', localPolynomial_eq_of_isMinimal R', localPolynomial_eq_of_isMinimal R,
    hasGoodReduction_map_ringEquiv_iff e hσ, hasSplitMultiplicativeReduction_map_ringEquiv_iff e hσ,
    hasMultiplicativeReduction_map_ringEquiv_iff e hσ, hcard,
    Nat.card_congr (ResidueField.mapEquiv e).toEquiv]

/-- **The local Euler factor of an elliptic curve transports along `σ`.** -/
theorem localEulerFactor_map_ringEquiv (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.map (σ : K →+* K')).localEulerFactor R' = W.localEulerFactor R := by
  rw [localEulerFactor, localEulerFactor, localPowerSeries, localPowerSeries,
    localPolynomial_map_ringEquiv e hσ, Nat.card_congr (ResidueField.mapEquiv e).toEquiv]

end RingEquiv

end WeierstrassCurve

end
