/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LoopMultiplication
public import TauCeti.Analysis.Sobolev.Circle.VectorLp
import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication

/-!
# Multiplication by a loop acts pointwise on `L²` representatives

Let `F` be a finite-dimensional complex inner product space and `S` a continuous loop of
real-linear maps of `F`. Multiplication by `S` on `H⁰(F)` (`TauCeti.CircleSobolev.mulLoopL2`) is
defined as the continuous extension of `f ↦ (t ↦ S t (f t))` from the classes of continuous
loops, so it is only characterized on those classes. This file reads it on all of `H⁰(F)`
through the identification `TauCeti.CircleSobolev.toVectorLpₗᵢ` of `H⁰(F)` with
`L²(AddCircle T, F)`: the `L²` function of `mulLoopL2 T S a` is almost everywhere
`t ↦ S t (f t)`, for `f` the `L²` function of `a`
(`TauCeti.CircleSobolev.toVectorLpₗᵢ_mulLoopL2_ae_eq`).

The proof compares two bounded operators on `H⁰(F)`: `toVectorLpₗᵢ` after `mulLoopL2 T S`, and the
multiplication operator `BoundedContinuousFunction.mulLp` of `L²` after `toVectorLpₗᵢ`. Both send
the class of a continuous loop `f` to the class of `t ↦ S t (f t)`, since the `L²` function of the
class of `f` is `f` itself (`TauCeti.CircleSobolev.toVectorLpₗᵢ_ofContinuousMap`), and these classes
are dense.

## Main results

* `TauCeti.CircleSobolev.toVectorLpₗᵢ_ofContinuousMap`: the `L²` function of the class of a
  continuous loop is the loop.
* `TauCeti.CircleSobolev.toVectorLpₗᵢ_mulLoopL2_ae_eq`: multiplication by a loop acts pointwise on
  `L²` representatives.
-/

public section

open MeasureTheory AddCircle
open ContinuousMap (applyContinuousLinearMap applyContinuousLinearMap_apply)
open scoped BoundedContinuousFunction

namespace TauCeti.CircleSobolev

variable (T : ℝ) [Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- A finite-dimensional complex space is complete, as `H⁰(F) ≃ L²` needs. -/
local instance instCompleteSpaceVectorLpLoopMultiplication : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

/-- **The `L²` function of a continuous loop.** The element of `L²(AddCircle T, F)` attached to the
class in `H⁰(F)` of a continuous loop `f` is the class of `f`. -/
@[simp]
theorem toVectorLpₗᵢ_ofContinuousMap (f : C(AddCircle T, F)) :
    toVectorLpₗᵢ T (ofContinuousMap T f) = ContinuousMap.toLp 2 haarAddCircle ℂ f := by
  refine (toVectorLpₗᵢ T).symm.injective (CircleSobolev.ext (funext fun n ↦ ?_))
  rw [LinearIsometryEquiv.symm_apply_apply, coeff_toVectorLpₗᵢ_symm, coeff_ofContinuousMap,
    AddCircle.fourierCoeff_congr_ae
      (ContinuousMap.coeFn_toLp (E := F) (p := 2) (μ := haarAddCircle) (𝕜 := ℂ) f)]

/-- **Multiplication by a loop acts pointwise.** For a continuous loop `S` of real-linear maps of
`F` and `a ∈ H⁰(F)` with `L²` function `f`, the `L²` function of `mulLoopL2 T S a` is almost
everywhere `t ↦ S t (f t)`. -/
theorem toVectorLpₗᵢ_mulLoopL2_ae_eq (S : C(AddCircle T, F →L[ℝ] F)) (a : CircleSobolev 0 F) :
    toVectorLpₗᵢ T (mulLoopL2 T S a) =ᵐ[haarAddCircle]
      fun t ↦ S t (toVectorLpₗᵢ T a t) := by
  set Sb : AddCircle T →ᵇ (F →L[ℝ] F) := BoundedContinuousFunction.mkOfCompact S
  set e : CircleSobolev 0 F →L[ℝ] Lp F 2 (haarAddCircle (T := T)) :=
    (toVectorLpₗᵢ T).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have he (b : CircleSobolev 0 F) : e b = toVectorLpₗᵢ T b := by
    simp only [e, ContinuousLinearMap.coe_restrictScalars',
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  -- The two operators agree on the dense classes of continuous loops.
  have hcont (f : C(AddCircle T, F)) : e (mulLoopL2 T S (ofContinuousMap T f)) =
      Sb.mulLp haarAddCircle 2 ENNReal.ofNat_ne_top (e (ofContinuousMap T f)) := by
    rw [he, he, mulLoopL2_ofContinuousMap, toVectorLpₗᵢ_ofContinuousMap,
      toVectorLpₗᵢ_ofContinuousMap]
    refine ((BoundedContinuousFunction.mulLp_eq_iff (p := 2)).2 ?_).symm
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle) (𝕜 := ℂ) f,
      ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle) (𝕜 := ℂ)
        (applyContinuousLinearMap S f)] with t ht hSt
    rw [ht, hSt, applyContinuousLinearMap_apply, BoundedContinuousFunction.mkOfCompact_apply]
  have key : e.comp (mulLoopL2 T S) = (Sb.mulLp haarAddCircle 2 ENNReal.ofNat_ne_top).comp e :=
    DFunLike.coe_injective ((denseRange_ofContinuousMap T).equalizer
      (e.comp (mulLoopL2 T S)).continuous
      ((Sb.mulLp haarAddCircle 2 ENNReal.ofNat_ne_top).comp e).continuous (funext hcont))
  rw [← he, ← ContinuousLinearMap.comp_apply, key, ContinuousLinearMap.comp_apply]
  filter_upwards [BoundedContinuousFunction.coeFn_mulLp (μ := haarAddCircle) ENNReal.ofNat_ne_top Sb
    (e a)] with t ht
  rw [ht, he, BoundedContinuousFunction.mkOfCompact_apply]

end TauCeti.CircleSobolev
