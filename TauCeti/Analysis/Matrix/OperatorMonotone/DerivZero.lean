/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import TauCeti.Analysis.Calculus.Monotone.Basic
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
* `TauCeti.IsMatrixMonotoneOn.pos_of_hasDerivAt`: if `n ≥ 2` and `f` is nonconstant on the
  interior of `I`, every derivative there is positive.
* `TauCeti.IsMatrixMonotoneOn.lt_of_nonempty_Ioo_inter_interior`: under the same conditions,
  `f a < f b` for `a, b ∈ I` with an interior point strictly between them.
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

/-- If `f` is matrix monotone of order `n ≥ 2` on `I` and has derivative `0` at a point `x₀` of
the interior of `I`, then `f` takes the value `f x₀` at every point of the interior of `I`, even
when the interior is not connected. -/
theorem IsMatrixMonotoneOn.eqOn_const_of_hasDerivAt_zero (hf : IsMatrixMonotoneOn n f I)
    (hn : 2 ≤ n) {x₀ : ℝ} (hx₀ : x₀ ∈ interior I) (h0 : HasDerivAt f 0 x₀) :
    EqOn f (fun _ ↦ f x₀) (interior I) := by
  have hfi := hf.mono interior_subset
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_interior
    (hfi.continuousOn hn isOpen_interior) continuousOn_const
  rw [EventuallyEq, ae_restrict_iff' isOpen_interior.measurableSet]
  filter_upwards [(hf.monotoneOn (by lia)).ae_differentiableAt_of_mem_interior] with y hy hyI
  -- At a point `y` of differentiability, the Loewner inequality forces `dslope f x₀ y = 0`.
  have hle := hf.dslope_sq_le_deriv_mul_deriv hn hx₀ hyI h0.differentiableAt (hy hyI)
  rw [h0.deriv, zero_mul] at hle
  exact sub_eq_zero.mp (by
    simpa only [(sq_nonpos_iff _).mp hle, smul_zero] using (sub_smul_dslope f x₀ y).symm)

/-- If `f` is matrix monotone of order `n ≥ 2` on `I` and takes two different values on the
interior of `I`, then any derivative `f'` of `f` at a point of the interior of `I` is positive. -/
theorem IsMatrixMonotoneOn.pos_of_hasDerivAt (hf : IsMatrixMonotoneOn n f I) (hn : 2 ≤ n)
    {x y f' : ℝ} (hx : x ∈ interior I) (hy : y ∈ interior I) (hxy : f y ≠ f x)
    (hf' : HasDerivAt f f' x) : 0 < f' := by
  refine (hf'.hasDerivWithinAt.nonneg_of_monotoneOn ?_
    ((hf.mono interior_subset).monotoneOn (by lia))).lt_of_ne' fun h ↦ ?_
  · exact isOpen_interior.preperfect x hx
  · exact hxy (hf.eqOn_const_of_hasDerivAt_zero hn hx (h ▸ hf') hy)

/-- If `f` is matrix monotone of order `n ≥ 2` on `I` and nonconstant on its interior, then
`f a < f b` for any two points of `I` with an interior point strictly between them. -/
theorem IsMatrixMonotoneOn.lt_of_nonempty_Ioo_inter_interior (hf : IsMatrixMonotoneOn n f I)
    (hn : 2 ≤ n) {x y : ℝ} (hx : x ∈ interior I) (hy : y ∈ interior I) (hxy : f y ≠ f x)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : (Ioo a b ∩ interior I).Nonempty) :
    f a < f b := by
  obtain ⟨m, hm, hmI⟩ := hab
  have hmono := hf.monotoneOn (by lia)
  refine (hmono ha hb (hm.1.trans hm.2).le).lt_of_ne fun hfab ↦ hxy ?_
  have hconst : EqOn f (fun _ ↦ f a) (Ioo a b ∩ interior I) := fun z hz ↦
    le_antisymm ((hmono (interior_subset hz.2) hb hz.1.2.le).trans_eq hfab.symm)
      (hmono ha (interior_subset hz.2) hz.1.1.le)
  have h0 : HasDerivAt f 0 m := (hasDerivAt_const _ (f a)).congr_of_eventuallyEq
    (hconst.eventuallyEq_of_mem ((isOpen_Ioo.inter isOpen_interior).mem_nhds ⟨hm, hmI⟩))
  have hc := hf.eqOn_const_of_hasDerivAt_zero hn hmI h0
  rw [hc hy, hc hx]

/-- If `f` is matrix monotone of order `n ≥ 2` on `I` and takes two different values on the
interior of `I`, then `f` is strictly monotone on the interior of `I`. -/
theorem IsMatrixMonotoneOn.strictMonoOn_interior (hf : IsMatrixMonotoneOn n f I) (hn : 2 ≤ n)
    {x y : ℝ} (hx : x ∈ interior I) (hy : y ∈ interior I) (hxy : f y ≠ f x) :
    StrictMonoOn f (interior I) := by
  intro a ha b hb hab
  apply hf.lt_of_nonempty_Ioo_inter_interior hn hx hy hxy (interior_subset ha) (interior_subset hb)
  obtain ⟨c, hac, hcI⟩ := exists_Ico_subset_of_mem_nhds' (isOpen_interior.mem_nhds ha) hab
  obtain ⟨m, ham, hmc⟩ := exists_between hac.1
  exact ⟨m, ⟨ham, hmc.trans_le hac.2⟩, hcI ⟨ham.le, hmc⟩⟩

end TauCeti
