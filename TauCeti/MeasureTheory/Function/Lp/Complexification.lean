/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.MeasureTheory.Function.Lp.Convolution
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry

/-!
# The complexification of real `L²` fields

Let `E` be a finite-dimensional real inner product space with Lebesgue measure and `X` a real
inner product space. The complexification `f ↦ f + 0 i` of real fields, postcomposition with
`WithLp.complexificationOfRealₗᵢ X`, is a linear isometry from `L²(E; X)` to `L²(E; X_ℂ)`
(`TauCeti.complexificationLp`). It lets real fields be measured by norms defined for complex
ones, such as Mathlib's Bessel-potential norms or Plancherel's theorem.

## Main declarations

* `TauCeti.complexificationLp`: the complexification of real `L²` fields.
* `TauCeti.complexificationLp_eq_compLp`: it is the postcomposition `compLp` with the
  complexification map.
* `TauCeti.complexificationLp_convolutionLp`: it commutes with convolution with a real kernel.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

variable (E X) in
/-- The complexification of real `L²` fields, `f ↦ f + 0 i`. -/
abbrev complexificationLp : Lp X 2 (volume : Measure E) →ₗᵢ[ℝ]
    Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E) :=
  (WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume

/-- The complexification of real `L²` fields is the postcomposition with the complexification
map. -/
theorem complexificationLp_eq_compLp (f : Lp X 2 (volume : Measure E)) :
    complexificationLp E X f =
      (WithLp.complexificationOfRealₗᵢ X).toContinuousLinearMap.compLp f :=
  Lp.ext (((WithLp.complexificationOfRealₗᵢ X).coeFn_compLpₗᵢ f).trans
    ((WithLp.complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLp' f).symm)

/-- The complexification of real `L²` fields commutes with convolution with a real kernel. -/
theorem complexificationLp_convolutionLp [CompleteSpace X] (k : E → ℝ)
    (f : Lp X 2 (volume : Measure E)) :
    complexificationLp E X (convolutionLp (p := 2) ENNReal.ofNat_ne_top k volume f) =
      convolutionLp (p := 2) ENNReal.ofNat_ne_top k volume (complexificationLp E X f) := by
  rw [complexificationLp_eq_compLp, complexificationLp_eq_compLp]
  exact compLpL_convolutionLp ENNReal.ofNat_ne_top k _ f

end TauCeti
