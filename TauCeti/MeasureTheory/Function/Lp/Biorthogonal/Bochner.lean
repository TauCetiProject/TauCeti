/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Projection
public import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Operator.Postcomposition

/-!
# Finite biorthogonal projections with Bochner coefficients

At a matching finite exponent, the first-order projection on random sums with values in
`Lᵖ(ν; E)` has the same norm as the projection with values in `E` whenever scalar `Lᵖ(ν)` is
nonzero. The equality holds separately at each length and for every choice of coordinates
and tests, even without biorthogonality. Under the isometry `TauCeti.lpLpComm`, the projection
acts pointwise in the extra variable. The coordinates and tests may lie on different
measure spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4, p. 113.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {Ω Ω' S ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
  [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [CompleteSpace E]
  {μ : Measure Ω} {μ' : Measure Ω'} {ν : Measure S} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  [q.HolderConjugate p] (a : ι → Lp 𝕜 p μ') (b : ι → Lp 𝕜 q μ)

/-- Under interchange of two equal finite exponents, the finite coordinate operator with
Bochner coefficients acts on the inner function by postcomposition. -/
theorem finiteCoordinateOperator_comp_lpLpComm (hp : p ≠ ∞) :
    finiteCoordinateOperator a b ∘L
        (lpLpComm 𝕜 E ν μ p hp : Lp (Lp E p μ) p ν →L[𝕜] Lp (Lp E p ν) p μ) =
      (lpLpComm 𝕜 E ν μ' p hp : Lp (Lp E p μ') p ν →L[𝕜] Lp (Lp E p ν) p μ') ∘L
        (finiteCoordinateOperator a b).compLpL p ν := by
  refine ext_indicatorConstLp hp fun A hA hνA f ↦ ?_
  let J : E →L[𝕜] Lp E p ν := indicatorConstLpL 𝕜 p hA hνA
  have hint (i : ι) : (∫ ω, conj (b i ω) • J.compLp f ω ∂μ) =
      J (∫ ω, conj (b i ω) • f ω ∂μ) := by
    have hi : Integrable (fun ω ↦ conj (b i ω) • f ω) μ :=
      (Lp.memLp (b i)).star.integrable_smul (Lp.memLp f)
    rw [← J.integral_comp_comm hi]
    exact integral_congr_ae ((J.coeFn_compLp f).mono fun ω hω ↦ by simp only [hω, map_smul])
  dsimp only [J] at hint
  simp only [comp_apply, LinearIsometryEquiv.coe_coe'', compLpL_apply, compLp_indicatorConstLp,
    lpLpComm_apply, minkowskiContraction_indicatorConstLp_eq_compLp le_rfl hp,
    finiteCoordinateOperator_apply, hint]
  rw [← compLpL_apply, map_sum]
  simp only [compLpL_apply, compLp_compLp, comp_toSpanSingleton]

/-- Passing to Bochner coefficients at the same finite exponent does not increase the norm of
a finite coordinate operator. -/
theorem norm_finiteCoordinateOperator_Lp_le (hp : p ≠ ∞) :
    ‖finiteCoordinateOperator a b (p := p) (E := Lp E p ν)‖ ≤
      ‖finiteCoordinateOperator a b (p := p) (E := E)‖ := by
  have h := congrArg norm (finiteCoordinateOperator_comp_lpLpComm
    (E := E) (ν := ν) a b hp)
  rw [opNorm_comp_linearIsometryEquiv, opNorm_linearIsometryEquiv_comp] at h
  exact h.trans_le (norm_compLpL_le _)

/-- Finite coordinate operators have exactly the same norm on a Banach space and on its
Bochner space at the matching finite exponent, provided scalar `Lᵖ(ν)` is nonzero. -/
@[simp]
theorem norm_finiteCoordinateOperator_Lp [Nontrivial (Lp 𝕜 p ν)] (hp : p ≠ ∞) :
    ‖finiteCoordinateOperator a b (p := p) (E := Lp E p ν)‖ =
      ‖finiteCoordinateOperator a b (p := p) (E := E)‖ := by
  simpa only [opNorm_comp_linearIsometryEquiv, opNorm_linearIsometryEquiv_comp, norm_compLpL]
    using congrArg norm (finiteCoordinateOperator_comp_lpLpComm (E := E) (ν := ν) a b hp)

end TauCeti
