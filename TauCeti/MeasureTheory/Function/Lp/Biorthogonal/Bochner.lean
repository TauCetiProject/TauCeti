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
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Operator.Postcomposition

/-!
# Finite biorthogonal projections with Bochner coefficients

At a matching finite exponent, the first-order projection on random sums with values in
`Lᵖ(ν; E)` has the same norm as the projection with values in `E` whenever scalar `Lᵖ(ν)` is
nonzero. The equality holds separately at each length and for every choice of coordinates
and tests, even without biorthogonality. Under the isometry `TauCeti.lpLpComm`, the projection
acts pointwise in the extra variable. Both measure spaces are arbitrary.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4, p. 113.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {Ω S ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {μ : Measure Ω} {ν : Measure S} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [q.HolderConjugate p]
  (a : ι → Lp 𝕜 p μ) (b : ι → Lp 𝕜 q μ)

/-- Under interchange of two equal finite exponents, the finite coordinate operator with
Bochner coefficients acts on the inner function by postcomposition. -/
theorem finiteBiorthogonalProjection_comp_lpLpComm (hp : p ≠ ∞) :
    finiteBiorthogonalProjection a b ∘L
        (lpLpComm 𝕜 E ν μ p hp : Lp (Lp E p μ) p ν →L[𝕜] Lp (Lp E p ν) p μ) =
      (lpLpComm 𝕜 E ν μ p hp : Lp (Lp E p μ) p ν →L[𝕜] Lp (Lp E p ν) p μ) ∘L
        (finiteBiorthogonalProjection a b).compLpL p ν := by
  refine ext_indicatorConstLp hp fun A hA hνA f ↦ ?_
  let J : E →L[𝕜] Lp E p ν := indicatorConstLpL 𝕜 p hA hνA
  have hswap : (minkowskiContraction 𝕜 E ν μ p p).comp (indicatorConstLpL 𝕜 p hA hνA) =
      J.compLpL p μ := by
    refine ext_indicatorConstLp hp fun B hB hμB x ↦ ?_
    simp [J, minkowskiContraction_indicatorConstLp le_rfl hp]
  have hJ (g : Lp E p μ) :
      lpLpComm 𝕜 E ν μ p hp (indicatorConstLp p hA hνA g) = J.compLp g := by
    simpa only [comp_apply, indicatorConstLpL_apply, compLpL_apply, lpLpComm_apply] using
      DFunLike.congr_fun hswap g
  have hint (i : ι) : (∫ ω, conj (b i ω) • J.compLp f ω ∂μ) =
      J (∫ ω, conj (b i ω) • f ω ∂μ) := by
    have hi : Integrable (fun ω ↦ conj (b i ω) • f ω) μ :=
      (Lp.memLp (b i)).star.integrable_smul (Lp.memLp f)
    rw [← J.integral_comp_comm hi]
    exact integral_congr_ae ((J.coeFn_compLp f).mono fun ω hω ↦ by simp only [hω, map_smul])
  simp only [comp_apply, LinearIsometryEquiv.coe_coe'', compLpL_apply, compLp_indicatorConstLp,
    hJ, finiteBiorthogonalProjection_apply, hint]
  rw [← compLpL_apply, map_sum]
  simp only [compLpL_apply, compLp_compLp, comp_toSpanSingleton]

/-- Passing to Bochner coefficients at the same finite exponent does not increase the norm of
a finite biorthogonal projection. -/
theorem norm_finiteBiorthogonalProjection_Lp_le (hp : p ≠ ∞) :
    ‖finiteBiorthogonalProjection a b (E := Lp E p ν)‖ ≤
      ‖finiteBiorthogonalProjection a b (E := E)‖ := by
  have h := congrArg norm (finiteBiorthogonalProjection_comp_lpLpComm
    (E := E) (ν := ν) a b hp)
  rw [opNorm_comp_linearIsometryEquiv, opNorm_linearIsometryEquiv_comp] at h
  exact h.trans_le (norm_compLpL_le _)

/-- Finite biorthogonal projections have exactly the same norm on a Banach space and on its
Bochner space at the matching finite exponent, provided scalar `Lᵖ(ν)` is nonzero. -/
theorem norm_finiteBiorthogonalProjection_Lp [Nontrivial (Lp 𝕜 p ν)] (hp : p ≠ ∞) :
    ‖finiteBiorthogonalProjection a b (E := Lp E p ν)‖ =
      ‖finiteBiorthogonalProjection a b (E := E)‖ := by
  simpa only [opNorm_comp_linearIsometryEquiv, opNorm_linearIsometryEquiv_comp, norm_compLpL]
    using congrArg norm (finiteBiorthogonalProjection_comp_lpLpComm (E := E) (ν := ν) a b hp)

end TauCeti
