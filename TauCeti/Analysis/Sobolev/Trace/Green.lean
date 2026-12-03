/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.MeasureTheory.Function.Holder

/-!
# Gauss–Green for conjugate Sobolev exponents on a half-space

The directional product-rule integrand `⟪v, ∇w⟫ u + w ⟪v, ∇u⟫` of two Sobolev factors on any
open set, `TauCeti.W1p.directionalProductIntegrand`, is integrable at Hölder-conjugate exponents
and its integral is the sum of two `Lᵖ`-`L^q` pairings. On a half-space at finite exponents,
`TauCeti.W1p.setIntegral_directionalProductIntegrand_normalHalfSpace` computes this integral as
the boundary flux: the product of the two traces times the outward normal component.
The proof extends the test-function formula
`TauCeti.W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient` (in
`TauCeti.Analysis.Sobolev.Trace.IntegrationByParts`) by continuity of the bulk and boundary
pairings.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5 (traces) and Appendix C.2 (the
  Gauss–Green theorem).
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Distributions InnerProductSpace Gradient

namespace TauCeti.W1p

section General

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
  {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The directional product-rule integrand `⟪v, ∇w⟫ u + w ⟪v, ∇u⟫` for two Sobolev functions,
the bulk term of the Gauss–Green formula. -/
def directionalProductIntegrand (v : F) (u : W1p mu Omega p) (w : W1p mu Omega q) (x : F) : ℝ :=
  ⟪v, W1p.gradient w x⟫_ℝ * W1p.value u x + W1p.value w x * ⟪v, W1p.gradient u x⟫_ℝ

theorem directionalProductIntegrand_apply (v : F) (u : W1p mu Omega p) (w : W1p mu Omega q)
    (x : F) :
    directionalProductIntegrand v u w x =
      ⟪v, W1p.gradient w x⟫_ℝ * W1p.value u x + W1p.value w x * ⟪v, W1p.gradient u x⟫_ℝ :=
  (rfl)

/-- The directional product-rule integrand is integrable by Hölder's inequality. -/
theorem integrable_directionalProductIntegrand (v : F) [p.HolderConjugate q]
    (u : W1p mu Omega p) (w : W1p mu Omega q) :
    Integrable (directionalProductIntegrand v u w) (mu.restrict Omega) := by
  have h1 := (Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.directionalGradientL v w))
  have h2 := (Lp.memLp (W1p.directionalGradientL v u)).integrable_mul (Lp.memLp (W1p.value w))
  apply (h1.add h2).congr
  filter_upwards [W1p.coeFn_directionalGradientL v u, W1p.coeFn_directionalGradientL v w]
    with x hu hw
  simp only [directionalProductIntegrand, Pi.add_apply, Pi.mul_apply, hu, hw, mul_comm]

/-- The integral of the directional product-rule integrand is the sum of the two `Lᵖ`-`L^q`
pairings of values against directional derivatives. -/
theorem lpPairing_add_lpPairing_eq_integral_directionalProductIntegrand (v : F)
    [p.HolderConjugate q] (u : W1p mu Omega p) (w : W1p mu Omega q) :
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (mu.restrict Omega) p q (W1p.value u)
        (W1p.directionalGradientL v w) +
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing (mu.restrict Omega) p q
        (W1p.directionalGradientL v u) (W1p.value w) =
      ∫ x in Omega, directionalProductIntegrand v u w x ∂mu := by
  rw [ContinuousLinearMap.lpPairing_mul_eq_integral, ContinuousLinearMap.lpPairing_mul_eq_integral,
    ← integral_add]
  · apply integral_congr_ae
    filter_upwards [W1p.coeFn_directionalGradientL v u, W1p.coeFn_directionalGradientL v w]
      with x hu hw
    simp only [directionalProductIntegrand, hu, hw, mul_comm]
  · exact (Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.directionalGradientL v w))
  · exact (Lp.memLp (W1p.directionalGradientL v u)).integrable_mul (Lp.memLp (W1p.value w))

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

local notation "𝓧" => WithLp 2 (ℝ × E)
local notation "𝓗" => normalHalfSpace (E := E)
local notation "𝓦[" a "]" => W1p (volume : Measure 𝓧) (𝓗 a)
local notation "μ[" a "]" => Measure.restrict (volume : Measure 𝓧) (𝓗 a)

/-- Gauss–Green on a half-space for two Sobolev factors at finite Hölder-conjugate
exponents, with outward normal `-e₁`. -/
theorem setIntegral_directionalProductIntegrand_normalHalfSpace (a : ℝ) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    [p.HolderConjugate q] (u : 𝓦[a] p) (w : 𝓦[a] q) (v : 𝓧) :
    (∫ x in 𝓗 a, directionalProductIntegrand v u w x) =
      -(v.fst * ∫ y : E, W1p.halfSpaceTrace hp a u y * W1p.halfSpaceTrace hq a w y) := by
  let M := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ[a] p q
  let T := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure E) p q
  have hleft (w : 𝓦[a] q) :
      M (W1p.value u) (W1p.directionalGradientL v w) +
          M (W1p.directionalGradientL v u) (W1p.value w) =
        ∫ x in 𝓗 a, directionalProductIntegrand v u w x :=
    lpPairing_add_lpPairing_eq_integral_directionalProductIntegrand v u w
  have hright (w : 𝓦[a] q) :
      T (W1p.halfSpaceTrace hp a u) (W1p.halfSpaceTrace hq a w) =
        ∫ y : E, W1p.halfSpaceTrace hp a u y * W1p.halfSpaceTrace hq a w y := by
    dsimp only [T]
    exact ContinuousLinearMap.lpPairing_mul_eq_integral (𝕜 := ℝ) _ _
  rw [← hleft, ← hright]
  refine (W1p.denseRange_restrictL_ofTestFunctionₗ_normalHalfSpace (E := E)
    (p := q) hq a).induction_on w ?_ ?_
  · have hv : Continuous (W1p.value : 𝓦[a] q → Lp ℝ q μ[a]) :=
      (W1p.valueL : 𝓦[a] q →L[ℝ] Lp ℝ q μ[a]).continuous.congr W1p.valueL_apply
    exact isClosed_eq
      (((M (W1p.value u)).continuous.comp (W1p.directionalGradientL v (p := q)).continuous).add
        ((M (W1p.directionalGradientL v u)).continuous.comp hv))
      (continuous_const.mul
        ((T (W1p.halfSpaceTrace hp a u)).continuous.comp (W1p.halfSpaceTrace hq a).continuous)).neg
  · intro φ
    let z := W1p.restrictL (le_top : 𝓗 a ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ q φ)
    -- The dense-range induction substitutes the restricted test function. Name it here
    -- so the two pairing identities both apply to the same Sobolev element.
    change M (W1p.value u) (W1p.directionalGradientL v z) +
        M (W1p.directionalGradientL v u) (W1p.value z) =
      -(v.fst * T (W1p.halfSpaceTrace hp a u) (W1p.halfSpaceTrace hq a z))
    rw [hleft, hright]
    unfold directionalProductIntegrand
    have hg := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient hp a u
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport v
    have hval := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := (volume : Measure 𝓧)) (p := q)
      (le_top : 𝓗 a ≤ ⊤) φ
    have hgrad := W1p.gradient_restrictL_ofTestFunctionₗ_ae (mu := (volume : Measure 𝓧)) (p := q)
      (le_top : 𝓗 a ≤ ⊤) φ
    have htrace : W1p.halfSpaceTrace hq a z =ᵐ[volume] fun y : E ↦ φ (WithLp.toLp 2 (a, y)) := by
      dsimp only [z]
      rw [W1p.halfSpaceTrace_restrictL]
      exact W1p.hyperplaneTrace_ofTestFunction_apply_ae hq a φ
    convert hg using 1
    · apply integral_congr_ae
      filter_upwards [hval, hgrad] with x hx hgx
      rw [hx, hgx, inner_gradient_right, conj_trivial]
    · congr 2
      apply integral_congr_ae
      filter_upwards [htrace] with y hy
      rw [hy]

end TauCeti.W1p
