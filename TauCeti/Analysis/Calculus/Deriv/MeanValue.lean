/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Mean value consequences for pointwise derivatives

Two consequences of Mathlib's mean value theorems for a real function with a derivative
(`HasDerivAt`) at the points of an interval.

Mathlib's `monotoneOn_of_hasDerivWithinAt_nonneg` asks for continuity on a convex set `D ⊆ ℝ` and
for derivatives within `interior D` at each interior point
(`HasDerivWithinAt f (f' x) (interior D) x`). When the function has a derivative (`HasDerivAt`)
at every point of `D`, both hypotheses follow, and `TauCeti.monotoneOn_of_hasDerivAt_nonneg`
packages this common special case; as in Mathlib, the derivative need only be nonnegative on
`interior D`.

If `f` is continuous on `[a, b]` and its derivative at every point of `(a, b)` lies in a nonempty
set `s`, then every secant slope of `f` between two points of `[a, b]` lies in `s`. This is
`TauCeti.exists_mem_sub_eq_mul_sub_of_hasDerivAt`, stated as `f v - f u = d * (v - u)` for some
`d ∈ s` so that it also covers `u = v`.

## Main results

* `TauCeti.monotoneOn_of_hasDerivAt_nonneg`: a nonnegative derivative gives monotonicity.
* `TauCeti.exists_mem_sub_eq_mul_sub_of_hasDerivAt`: secant slopes are values of the derivative
  set.

## References

* Prior formalization of the secant-slope statement for intervals `s`:
  [lean-NASC](https://github.com/bjbraams/lean-NASC), commit `92a6dba`,
  `NASC/VerifiedComputation.lean`, `NASC.exists_intervalSlope`, which assumes derivatives within
  `[a, b]` (`HasDerivWithinAt`) in `s` at every point of `[a, b]`. The proof here takes the same
  route: the mean value theorem (`exists_deriv_eq_slope`) for `u < v`, symmetry for `v < u`, and
  any `d ∈ s` for `u = v`.
-/

public section

namespace TauCeti

/-- A function with a derivative at every point of a convex set `D ⊆ ℝ`, nonnegative on the
interior of `D`, is monotone on `D`. -/
theorem monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 ≤ f' x) :
    MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) hf'

/-- **Secant slopes are derivative values.** Let `f` be continuous on `[a, b]` with a derivative
in a nonempty set `s` at every point of `(a, b)`. Then for any `u, v ∈ [a, b]` there is `d ∈ s`
with `f v - f u = d * (v - u)`. For `u = v` every `d ∈ s` works, which is why `s` is assumed
nonempty. -/
theorem exists_mem_sub_eq_mul_sub_of_hasDerivAt {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hs : s.Nonempty) (hf : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ y ∈ Set.Ioo a b, ∃ d ∈ s, HasDerivAt f d y) {u v : ℝ}
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) : ∃ d ∈ s, f v - f u = d * (v - u) := by
  have hlt {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : u < v) :
      ∃ d ∈ s, f v - f u = d * (v - u) := by
    have hsub : Set.Ioo u v ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hu.1 hv.2
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f huv (hf.mono (Set.Icc_subset_Icc hu.1 hv.2))
      fun z hz ↦ (hderiv z (hsub hz)).elim fun _ h ↦ h.2.differentiableAt.differentiableWithinAt
    obtain ⟨d, hds, hdf⟩ := hderiv c (hsub hc)
    rw [hdf.deriv, eq_div_iff (sub_ne_zero.mpr huv.ne')] at hslope
    exact ⟨d, hds, hslope.symm⟩
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hlt hu hv huv
  · obtain ⟨d, hd⟩ := hs
    exact ⟨d, hd, by simp⟩
  · obtain ⟨d, hd, h⟩ := hlt hv hu hvu
    exact ⟨d, hd, by linarith⟩

end TauCeti
