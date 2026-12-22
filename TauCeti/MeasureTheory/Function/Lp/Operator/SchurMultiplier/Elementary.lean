/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Multiplication
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Basic

/-!
# Elementary symbols and bimodularity of Schur multipliers

Let `μ` and `ν` be σ-finite measures, with scalars `𝕜 = ℝ` or `ℂ`, and write `D_f` for the
multiplication operator by `f ∈ L^∞` on `L²`. For `f ∈ L^∞(μ)` and `g ∈ L^∞(ν)` the
**elementary symbol** `f ⊗ g`, `(x, y) ↦ f x * g y` (`MeasureTheory.Lp.prodMul f g`), gives the
two-sided multiplication

`S_{f ⊗ g}(A) = D_f A D_g`,

so `D_f A D_g` is again Hilbert–Schmidt, namely the element `S_{f ⊗ g} A` of `S₂`. Since symbols
multiply pointwise, Schur multipliers commute with each other
(`TauCeti.commute_schurMultiplierOperator`), and in particular with the elementary ones: every
Schur multiplier is **bimodular**,

`S_M(D_f A D_g) = D_f S_M(A) D_g`.

## Main declarations

* `TauCeti.SchattenClass.toContinuousLinearMap_schurMultiplierOperator_prodMul`:
  `S_{f ⊗ g}(A) = D_f A D_g`.
* `MeasureTheory.Lp.toLinearMap_schurMultiplierOperator_prodMul`: `S_{f ⊗ g}` is the two-sided
  multiplication `TauCeti.SchattenClass.compCompₗ D_f D_g`.
* `TauCeti.SchattenClass.toContinuousLinearMap_schurMultiplierOperator_of_eq_comp`: bimodularity,
  `S_M(C) = D_f S_M(A) D_g` whenever `C = D_f A D_g`.
* `TauCeti.schurMultiplierOperator_schurMultiplierOperator_prodMul`: bimodularity in `S₂`,
  `S_M(S_{f ⊗ g} A) = S_{f ⊗ g}(S_M A)`.

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116, for Schur multipliers on `S₂`
  defined through kernels.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

/-- **Bimodularity of Schur multipliers** in `S₂`: `S_M(S_{f ⊗ g} A) = S_{f ⊗ g}(S_M A)`, where
`S_{f ⊗ g} A` is the Hilbert–Schmidt operator `D_f A D_g`
(`TauCeti.SchattenClass.toContinuousLinearMap_schurMultiplierOperator_prodMul`). -/
theorem schurMultiplierOperator_schurMultiplierOperator_prodMul (M : Lp 𝕜 ∞ (μ.prod ν))
    (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν) (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    schurMultiplierOperator M (schurMultiplierOperator (prodMul f g) A) =
      schurMultiplierOperator (prodMul f g) (schurMultiplierOperator M A) :=
  congrArg (· A) ((commute_schurMultiplierOperator M (prodMul f g)).eq)

namespace SchattenClass

/-- **Elementary symbols.** For `f ∈ L^∞(μ)` and `g ∈ L^∞(ν)`, the Schur multiplier with symbol
`(x, y) ↦ f x * g y` is the two-sided multiplication `S_{f ⊗ g}(A) = D_f A D_g`. -/
@[simp]
theorem toContinuousLinearMap_schurMultiplierOperator_prodMul (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν)
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    (schurMultiplierOperator (prodMul f g) A).toContinuousLinearMap =
      multiplicationOperator f ∘L A.toContinuousLinearMap ∘L multiplicationOperator g := by
  rw [toContinuousLinearMap_schurMultiplierOperator,
    integralOperatorL2_multiplicationOperator_prodMul, integralOperatorL2_kernel]

/-- The Schur multiplier with elementary symbol `(x, y) ↦ f x * g y`, as a linear map on `S₂`, is
the two-sided multiplication `A ↦ D_f A D_g`. -/
theorem _root_.MeasureTheory.Lp.toLinearMap_schurMultiplierOperator_prodMul (f : Lp 𝕜 ∞ μ)
    (g : Lp 𝕜 ∞ ν) :
    (schurMultiplierOperator (prodMul f g)).toLinearMap =
      compCompₗ (multiplicationOperator (p := 2) (E := 𝕜) f) (multiplicationOperator g) :=
  LinearMap.ext fun A ↦ OperatorGauge.Carrier.ext (by simp)

/-- **Bimodularity of Schur multipliers.** If `C = D_f A D_g` for Hilbert–Schmidt operators `A`
and `C`, then `S_M(C) = D_f S_M(A) D_g`. -/
theorem toContinuousLinearMap_schurMultiplierOperator_of_eq_comp (M : Lp 𝕜 ∞ (μ.prod ν))
    (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν) (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ))
    {C : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)}
    (h : C.toContinuousLinearMap =
      multiplicationOperator f ∘L A.toContinuousLinearMap ∘L multiplicationOperator g) :
    (schurMultiplierOperator M C).toContinuousLinearMap =
      multiplicationOperator f ∘L (schurMultiplierOperator M A).toContinuousLinearMap ∘L
        multiplicationOperator g := by
  have hC : C = schurMultiplierOperator (prodMul f g) A := by
    ext1
    rw [h, toContinuousLinearMap_schurMultiplierOperator_prodMul]
  rw [hC, schurMultiplierOperator_schurMultiplierOperator_prodMul,
    toContinuousLinearMap_schurMultiplierOperator_prodMul]

end SchattenClass

end TauCeti
