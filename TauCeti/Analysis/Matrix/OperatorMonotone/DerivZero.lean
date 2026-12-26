/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import Mathlib.Analysis.Calculus.Monotone
import TauCeti.Analysis.Matrix.OperatorMonotone.Continuity
import TauCeti.Analysis.Matrix.OperatorMonotone.LoewnerCriterion

/-!
# Matrix monotone functions with a vanishing derivative

A function that is matrix monotone of order at least two on a set `I` is constant on the interior
of `I` as soon as its derivative vanishes at one interior point. Consequently, unless it is
constant on the interior of `I`, its derivative is positive wherever it exists there, and it is
strictly monotone there.

## Main results

* `TauCeti.IsMatrixMonotoneOn.eqOn_const_of_hasDerivAt_zero`: if `f` is matrix monotone of order
  `n ≥ 2` on `I` and has derivative `0` at a point `x₀` of the interior of `I`, then `f` equals
  `f x₀` on the whole interior of `I`. The interior need not be connected.
* `TauCeti.IsMatrixMonotoneOn.pos_of_hasDerivAt`: if moreover `f` takes two different values on
  the interior of `I`, then every derivative of `f` at a point of the interior of `I` is positive.
* `TauCeti.IsMatrixMonotoneOn.strictMonoOn_interior`: under the same condition `f` is strictly
  monotone on the interior of `I`.

Order one does not suffice: `x ↦ x ^ 3` is monotone on `ℝ` with derivative `0` at `0`. The
interior cannot be replaced by `I`: on `I = [0, 1]` the indicator function of `{1}` is matrix
monotone of every order (on Hermitian contractions `A ≤ B` with spectra in `[0, 1]`, the kernel of
`1 - A` is contained in that of `1 - B`) and has derivative `0` at `1 / 2`.

## The argument

At two interior points `x₀` and `y` of differentiability, the two-point Loewner inequality
`TauCeti.IsMatrixMonotoneOn.dslope_sq_le_deriv_mul_deriv` gives
`dslope f x₀ y ^ 2 ≤ deriv f x₀ * deriv f y`, which is `0` when `deriv f x₀ = 0`; hence
`f y = f x₀`. A monotone function is differentiable almost everywhere, and `f` is continuous on
the interior of `I` (`TauCeti.IsMatrixMonotoneOn.continuousOn`), so `f = f x₀` holds on the whole
interior.

## References

* R. A. Horn, C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press (1991),
  Theorem 6.6.36 (2), p. 536.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {n : ℕ} {f : ℝ → ℝ} {I : Set ℝ}

/-- **A matrix monotone function with a vanishing derivative is constant.** If `f` is matrix
monotone of order `n ≥ 2` on `I` and has derivative `0` at a point `x₀` of the interior of `I`,
then `f` takes the value `f x₀` at every point of the interior of `I`, even when the interior is
not connected. -/
theorem IsMatrixMonotoneOn.eqOn_const_of_hasDerivAt_zero (hf : IsMatrixMonotoneOn n f I)
    (hn : 2 ≤ n) {x₀ : ℝ} (hx₀ : x₀ ∈ interior I) (h0 : HasDerivAt f 0 x₀) :
    EqOn f (fun _ ↦ f x₀) (interior I) := by
  have hfi := hf.mono interior_subset
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_interior
    (hfi.continuousOn hn isOpen_interior) continuousOn_const
  rw [EventuallyEq, ae_restrict_iff' isOpen_interior.measurableSet]
  filter_upwards [(hfi.monotoneOn (by lia)).ae_differentiableWithinAt_of_mem] with y hy hyI
  -- At a point `y` of differentiability, the Loewner inequality forces `dslope f x₀ y = 0`.
  have hle := hf.dslope_sq_le_deriv_mul_deriv hn hx₀ hyI h0.differentiableAt
    ((hy hyI).differentiableAt (isOpen_interior.mem_nhds hyI))
  rw [h0.deriv, zero_mul] at hle
  rcases eq_or_ne y x₀ with rfl | hne
  · rfl
  rw [dslope_of_ne f hne] at hle
  exact (slope_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1
    (hle.antisymm (sq_nonneg _)))).symm

/-- **The derivative of a nonconstant matrix monotone function is positive.** If `f` is matrix
monotone of order `n ≥ 2` on `I` and takes two different values on the interior of `I`, then any
derivative `f'` of `f` at a point of the interior of `I` is positive. -/
theorem IsMatrixMonotoneOn.pos_of_hasDerivAt (hf : IsMatrixMonotoneOn n f I) (hn : 2 ≤ n)
    {x y f' : ℝ} (hx : x ∈ interior I) (hy : y ∈ interior I) (hxy : f y ≠ f x)
    (hf' : HasDerivAt f f' x) : 0 < f' := by
  refine (hf'.hasDerivWithinAt.nonneg_of_monotoneOn ?_
    ((hf.mono interior_subset).monotoneOn (by lia))).lt_of_ne' fun h ↦ ?_
  · simpa using (PerfectSpace.univ_preperfect x (mem_univ x)).nhds_inter
      (isOpen_interior.mem_nhds hx)
  · exact hxy (hf.eqOn_const_of_hasDerivAt_zero hn hx (h ▸ hf') hy)

/-- **A nonconstant matrix monotone function is strictly monotone.** If `f` is matrix monotone of
order `n ≥ 2` on `I` and takes two different values on the interior of `I`, then `f` is strictly
monotone on the interior of `I`. -/
theorem IsMatrixMonotoneOn.strictMonoOn_interior (hf : IsMatrixMonotoneOn n f I) (hn : 2 ≤ n)
    {x y : ℝ} (hx : x ∈ interior I) (hy : y ∈ interior I) (hxy : f y ≠ f x) :
    StrictMonoOn f (interior I) := by
  have hmono := (hf.mono interior_subset).monotoneOn (by lia)
  intro a ha b hb hab
  refine (hmono ha hb hab.le).lt_of_ne fun hfab ↦ hxy ?_
  -- `f` is squeezed between `f a` and `f b = f a` on `(a, c)`, a right neighbourhood of `a` in
  -- the interior of `I`, so it has derivative `0` at the midpoint of `(a, c)`.
  obtain ⟨c, hac, hcI⟩ := exists_Ico_subset_of_mem_nhds' (isOpen_interior.mem_nhds ha) hab
  have hconst : EqOn f (fun _ ↦ f a) (Ioo a c) := fun z hz ↦
    le_antisymm (hfab ▸ hmono (hcI (Ioo_subset_Ico_self hz)) hb (hz.2.le.trans hac.2))
      (hmono ha (hcI (Ioo_subset_Ico_self hz)) hz.1.le)
  have hm : (a + c) / 2 ∈ Ioo a c := ⟨by linarith [hac.1], by linarith [hac.1]⟩
  have h0 : HasDerivAt f 0 ((a + c) / 2) := (hasDerivAt_const _ (f a)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds hm) hconst)
  have hc := hf.eqOn_const_of_hasDerivAt_zero hn (hcI (Ioo_subset_Ico_self hm)) h0
  rw [hc hy, hc hx]

end TauCeti
