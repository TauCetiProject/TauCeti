/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Projection
public import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.Lp.Operator.Postcomposition

/-!
# Finite coordinate operators with Bochner coefficients

For scalar coordinates `aᵢ ∈ Lᵖ(μ')` and tests `bᵢ ∈ L^q(μ)` at conjugate exponents, the operator
`TauCeti.finiteCoordinateOperator` sends `F ∈ Lᵖ(μ; E)` to `∑ᵢ aᵢ ∫ conj(bᵢ) • F ∈ Lᵖ(μ'; E)`.
For finite `p`, replacing `E` by `Lᵖ(ν; E)` does not change its norm whenever scalar `Lᵖ(ν)` is
nonzero (`TauCeti.norm_finiteCoordinateOperator_Lp`). The reason is that, under the isometry
`TauCeti.lpLpComm`, the operator acts pointwise in the extra variable
(`TauCeti.finiteCoordinateOperator_comp_lpLpComm`).

The two measure spaces may differ and the families need not be biorthogonal. When `μ = μ'` and
the families are biorthogonal, the operator is the projection onto the finite sums `∑ᵢ aᵢ xᵢ`, so
the norm of this projection is the same for `E` and for `Lᵖ(ν; E)`.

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
  have hJ : finiteCoordinateOperator a b (J.compLp f) =
      J.compLp (finiteCoordinateOperator a b f) := by
    refine Lp.ext ?_
    filter_upwards [ae_map_finiteCoordinateOperator_eq (a := a) (b := b) (fun _ ↦ .rfl)
      (fun _ ↦ .rfl) (.id 𝕜 _) J (J.coeFn_compLp f),
      J.coeFn_compLp (finiteCoordinateOperator a b f)] with ω h₁ h₂
    exact h₁.trans h₂.symm
  simpa only [comp_apply, LinearIsometryEquiv.coe_coe'', compLpL_apply, compLp_indicatorConstLp,
    lpLpComm_apply, minkowskiContraction_indicatorConstLp_eq_compLp le_rfl hp] using hJ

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
