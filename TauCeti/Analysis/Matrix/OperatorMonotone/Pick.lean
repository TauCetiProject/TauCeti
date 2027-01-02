/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.Pick.PickKernel
import TauCeti.Analysis.Matrix.OperatorMonotone.LoewnerCriterion

/-!
# Pick functions are operator monotone

A Pick function is a holomorphic function `F` on the open upper half-plane with `Im F ≥ 0`. If `F`
extends to the points of a real interval `J`, with real values there and complex differentiable from
the closed upper half-plane, then its restriction to `J` is operator monotone on `J`. This is the
direction of Loewner's theorem that produces operator monotone functions. It applies in particular
when `F` is holomorphic on an open subset of `ℂ` that contains the upper half-plane and `J`.

For example the principal branches of `√z` and `log z` give operator monotone functions on `(0, ∞)`,
and `-1 / z` gives one on `(0, ∞)` and one on `(-∞, 0)`. The set `J` must be an interval: `-1 / z`
is a Pick function, real on `ℝ \ {0}`, but `t ↦ -1 / t` is not even monotone there. The function
`z ^ 2` takes the value `-2 i` at `-1 + i`, so it is not a Pick function, and `t ↦ t ^ 2` is not
operator monotone on any interval with more than one point.

## Main results

* `DifferentiableOn.isOperatorMonotoneOn_of_pick`: a Pick function restricts to an operator monotone
  function on a real interval where it is real and complex differentiable from the closed upper
  half-plane.

## The argument

At points `z i` of the upper half-plane the matrix `[(F (z i) - conj F (z j)) / (z i - conj (z j))]`
is positive semidefinite (`DifferentiableOn.posSemidef_sub_conj_div_sub_conj`).
For `z i = x i + i ε`
and `ε → 0+` it tends to the Loewner matrix of the restriction at the points `x i`, which is
therefore positive semidefinite, and Loewner's criterion
(`TauCeti.isMatrixMonotoneOn_of_posSemidef_loewnerMatrix`) applies at every matrix order. This
route needs neither the integral representation of Pick functions nor a passage to other intervals.

## References

* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Grundlehren der mathematischen
  Wissenschaften 354, Springer (2019), Theorem 1.6, p. 7.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem V.4.7, p. 135, and Proposition V.4.14, p. 142.
-/

public section

open Complex Filter Set Topology UpperHalfPlane
open scoped ComplexConjugate ComplexOrder

namespace TauCeti

variable {F : ℂ → ℂ}

/-- **Pick functions are operator monotone.** Let `F` be holomorphic on the open upper half-plane
with nonnegative imaginary part there, and let `J` be a real interval of any kind. If `F` is complex
differentiable at every point of `J` as a function on the closed upper half-plane, and `F` agrees on
`J` with the real function `f`, then `f` is operator monotone on `J`. -/
theorem _root_.DifferentiableOn.isOperatorMonotoneOn_of_pick {f : ℝ → ℝ} {J : Set ℝ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (F z).im)
    (hI : J.OrdConnected) (hd : ∀ x ∈ J, DifferentiableWithinAt ℂ F {z | 0 ≤ z.im} x)
    (hf : ∀ x ∈ J, F x = f x) : IsOperatorMonotoneOn f J := by
  -- `Re F` agrees with `f` on `J` and is differentiable there, also at an end point of `J`.
  refine IsOperatorMonotoneOn.congr (f := fun t : ℝ ↦ (F t).re) ?_
    fun x hx ↦ by simp only [hf x hx, ofReal_re]
  have hre {x : ℝ} (hx : x ∈ J) :
      HasDerivAt (fun t : ℝ ↦ (F t).re) (derivWithin F {z | 0 ≤ z.im} x).re x := by
    simpa using! reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hd x hx).hasDerivWithinAt.comp_hasDerivAt x (hasDerivAt_id x).ofReal_comp
        (.of_forall fun _ ↦ by simp))
  refine isOperatorMonotoneOn_iff.2 fun n ↦ isMatrixMonotoneOn_of_posSemidef_loewnerMatrix hI
    (fun x hx ↦ (hre hx).differentiableAt) fun x hx ↦ ?_
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (f := fun ε : ℝ ↦ Matrix.of fun i j ↦ (F (x i + ε * I) - conj (F (x j + ε * I))) /
      ((x i + ε * I : ℂ) - conj (x j + ε * I : ℂ))) ?_ ?_
  · refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    simp only [Matrix.of_apply, loewnerMatrix_apply]
    rcases eq_or_ne (x i) (x j) with hij | hij
    · rw [hij, dslope_same, (hre (hx j)).deriv]
      exact (hd _ (hx j)).hasDerivWithinAt.tendsto_sub_conj_div_sub_conj_self
        (by rw [hf _ (hx j), ofReal_im])
    · convert (hd _ (hx i)).continuousWithinAt.tendsto_sub_conj_div_sub_conj_of_ne
        (hd _ (hx j)).continuousWithinAt hij using 2
      rw [dslope_of_ne _ hij.symm, slope_comm, slope_def_field, hf _ (hx i), hf _ (hx j),
        conj_ofReal]
      simp
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hF.posSemidef_sub_conj_div_sub_conj him fun i ↦ by simpa using hε

end TauCeti
