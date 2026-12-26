/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport

/-!
# Minimal models and reduction types transport along isomorphisms

Let `e : R ≃+* R'` be an isomorphism of discrete valuation rings and `σ : K ≃+* K'` an isomorphism
of their fraction fields extending it. Then `σ` is an isometry for the two valuations, so it
carries minimal equations, and equations with good, multiplicative or additive reduction, to
equations of the same kind, and the reduction of `W.map σ` is the reduction of `W` read through
the induced isomorphism of residue fields. This is what lets one compare local invariants computed
over two models of the same local field, such as the completion of `ℚ` at a prime and the `p`-adic
numbers.

## Main results

* `WeierstrassCurve.IsMinimal.map_ringEquiv` and `WeierstrassCurve.isMinimal_map_ringEquiv_iff`:
  minimality transports along `σ`.
* `WeierstrassCurve.hasGoodReduction_map_ringEquiv_iff`,
  `WeierstrassCurve.hasMultiplicativeReduction_map_ringEquiv_iff` and
  `WeierstrassCurve.hasAdditiveReduction_map_ringEquiv_iff`: so do good, multiplicative and
  additive reduction.
* `WeierstrassCurve.hasMultiplicativeReduction_minimal_congr`: two presentations of the same
  valuation ring, such as `ℤ_[p]` and `𝒪[ℚ_[p]]`, give the same notion of multiplicative reduction
  for an elliptic curve.
* `WeierstrassCurve.reduction_map_ringEquiv`: so does the reduction.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VII.1.
-/

public section

namespace WeierstrassCurve

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum IsLocalRing

variable {R R' : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing R']
  [IsDomain R'] [IsDiscreteValuationRing R'] {K K' : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] [Field K'] [Algebra R' K'] [IsFractionRing R' K']
  (e : R ≃+* R') {σ : K ≃+* K'} (hσ : ∀ r, σ (algebraMap R K r) = algebraMap R' K' (e r))

include hσ

/-- **Minimality transports along `σ`.** -/
theorem IsMinimal.map_ringEquiv (W : WeierstrassCurve K) [IsMinimal R W] :
    IsMinimal R' (W.map (σ : K →+* K')) := by
  have := IsIntegral.map_ringEquiv e hσ W
  obtain ⟨D, hD⟩ := (W.map (σ : K →+* K')).exists_smul_eq_minimal R'
  set M := (W.map (σ : K →+* K')).minimal R'
  -- pulled back along `σ`, the minimal equation `M` is an integral model of `W`, so its
  -- discriminant is no closer to a unit than that of `W`
  have := IsIntegral.map_ringEquiv e.symm (RingEquiv.symm_apply_algebraMap_of_compat hσ) M
  have hM : D.map (σ.symm : K' →+* K) • W = M.map (σ.symm : K' →+* K) := by
    conv_lhs => rw [← map_map_symm σ W]
    rw [map_variableChange, hD]
  have hle := valuation_Δ_le_of_isMinimal_smul R _ hM
  have hD' : D⁻¹ • M = W.map (σ : K →+* K') := by rw [← hD, inv_smul_smul]
  refine isMinimal_of_valuation_Δ_eq_of_isMinimal_smul R' D⁻¹ hD'
    (le_antisymm (valuation_Δ_le_of_isMinimal_smul R' D⁻¹ hD') ?_)
  rw [map_Δ, RingHom.coe_coe, ← valuation_maximalIdeal_ringEquiv e hσ,
    ← valuation_maximalIdeal_ringEquiv e hσ W.Δ, RingEquiv.apply_symm_apply] at hle
  rwa [map_Δ, RingHom.coe_coe]

/-- **Minimality is unchanged by `σ`.** -/
theorem isMinimal_map_ringEquiv_iff (W : WeierstrassCurve K) :
    IsMinimal R' (W.map (σ : K →+* K')) ↔ IsMinimal R W := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsMinimal.map_ringEquiv e hσ W⟩
  rw [← map_map_symm σ W]
  exact IsMinimal.map_ringEquiv e.symm (RingEquiv.symm_apply_algebraMap_of_compat hσ) _

/-- **Good reduction is unchanged by `σ`.** -/
theorem hasGoodReduction_map_ringEquiv_iff (W : WeierstrassCurve K) :
    (W.map (σ : K →+* K')).HasGoodReduction R' ↔ W.HasGoodReduction R := by
  rw [hasGoodReduction_iff, hasGoodReduction_iff, isMinimal_map_ringEquiv_iff e hσ, map_Δ,
    RingHom.coe_coe, valuation_maximalIdeal_ringEquiv e hσ]

/-- **Multiplicative reduction is unchanged by `σ`.** -/
theorem hasMultiplicativeReduction_map_ringEquiv_iff (W : WeierstrassCurve K) :
    (W.map (σ : K →+* K')).HasMultiplicativeReduction R' ↔ W.HasMultiplicativeReduction R := by
  rw [hasMultiplicativeReduction_iff, hasMultiplicativeReduction_iff,
    isMinimal_map_ringEquiv_iff e hσ, map_Δ, map_c₄, RingHom.coe_coe,
    valuation_maximalIdeal_ringEquiv e hσ, valuation_maximalIdeal_ringEquiv e hσ]

/-- **Additive reduction is unchanged by `σ`.** -/
theorem hasAdditiveReduction_map_ringEquiv_iff (W : WeierstrassCurve K) :
    (W.map (σ : K →+* K')).HasAdditiveReduction R' ↔ W.HasAdditiveReduction R := by
  rw [hasAdditiveReduction_iff, hasAdditiveReduction_iff,
    isMinimal_map_ringEquiv_iff e hσ, map_Δ, map_c₄, RingHom.coe_coe,
    valuation_maximalIdeal_ringEquiv e hσ, valuation_maximalIdeal_ringEquiv e hσ]

/-- **Reduction commutes with `σ`**: the reduction of the image under `σ` of a minimal equation is
the image of its reduction under the isomorphism of residue fields induced by `e`. This is
`WeierstrassCurve.reduction_baseChange` for the algebra structures given by `e` and `σ`. -/
theorem reduction_map_ringEquiv (W : WeierstrassCurve K) [IsMinimal R W]
    [IsMinimal R' (W.map (σ : K →+* K'))] :
    (W.map (σ : K →+* K')).reduction R' =
      (W.reduction R).map (ResidueField.mapEquiv e : ResidueField R →+* ResidueField R') := by
  let := e.toRingHom.toAlgebra
  let := σ.toRingHom.toAlgebra
  -- with these algebra structures, `W.baseChange K'` is `W.map σ`
  have : IsMinimal R' (W.baseChange K') := ‹IsMinimal R' (W.map (σ : K →+* K'))›
  have : IsLocalHom (algebraMap R R') := inferInstanceAs (IsLocalHom (e : R →+* R'))
  refine (reduction_baseChange R R' (RingHom.ext fun r ↦ (hσ r).symm) W).trans ?_
  rw [baseChange]
  refine congrArg _ (RingHom.ext fun x ↦ ?_)
  obtain ⟨r, rfl⟩ := residue_surjective x
  simp [RingHom.algebraMap_toAlgebra]

omit hσ in
/-- **The chosen minimal equations over two presentations of the same valuation ring have
multiplicative reduction together.** If `R` and `R'` are discrete valuation rings with the same
fraction field `K` and `e : R ≃+* R'` is compatible with their maps to `K`, then the minimal
equations over `R` and over `R'` of an elliptic curve over `K` have multiplicative reduction
together. For instance `R` and `R'` can be `ℤ_[p]` and the valuation ring `𝒪[ℚ_[p]]`. The analogue
for good reduction is `WeierstrassCurve.hasGoodReduction_minimal_congr`. -/
theorem hasMultiplicativeReduction_minimal_congr [Algebra R' K] [IsFractionRing R' K]
    (he : ∀ r, algebraMap R' K (e r) = algebraMap R K r) (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.minimal R).HasMultiplicativeReduction R ↔ (W.minimal R').HasMultiplicativeReduction R' := by
  have hσ (r : R) : RingEquiv.refl K (algebraMap R K r) = algebraMap R' K (e r) := (he r).symm
  have hmap : (W.minimal R).map (RingEquiv.refl K : K →+* K) = W.minimal R := map_id _
  obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal R
  obtain ⟨C', hC'⟩ := W.exists_smul_eq_minimal R'
  have : IsMinimal R' (W.minimal R) := hmap ▸ IsMinimal.map_ringEquiv e hσ (W.minimal R)
  rw [← hasMultiplicativeReduction_map_ringEquiv_iff e hσ, hmap]
  exact (hasMultiplicativeReduction_iff_of_isMinimal_smul R' (C' * C⁻¹)
    (by rw [mul_smul, ← hC, inv_smul_smul, hC'])).symm

end WeierstrassCurve

end
