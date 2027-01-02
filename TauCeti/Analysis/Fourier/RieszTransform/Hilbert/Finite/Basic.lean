/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic

/-!
# The finite Hilbert transform

The finite Hilbert transform on `(-1, 1)` is

`𝒯 f (x) = π⁻¹ p.v. ∫_{-1}^{1} f(y) / (x - y) dy`,

the principal-value Hilbert transform of the restriction of `f` to `(-1, 1)`. As for
`TauCeti.hilbertTransform`, the value is `0` where the principal value does not exist. Values at
points outside `(-1, 1)` are those of the Hilbert transform on the line.

## Main definitions and results

* `TauCeti.finiteHilbertTransform`: the finite Hilbert transform.
* `TauCeti.finiteHilbertTransform_congr_ae`: it depends only on the almost-everywhere class of `f`
  on `(-1, 1)`.

The definition is that of `finiteHilbertTransform` in `SFIT/Stieltjes/Basic/FiniteHilbert.lean` of
B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>).

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (11.2), p. 521.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The finite Hilbert transform** `𝒯 f (x) = π⁻¹ p.v. ∫_{-1}^{1} f(y) / (x - y) dy`: the Hilbert
transform of the restriction of `f` to `(-1, 1)`, with the value `0` where the principal value does
not exist. -/
def finiteHilbertTransform (f : ℝ → E) : ℝ → E :=
  hilbertTransform ((Ioo (-1 : ℝ) 1).indicator f)

/-- The finite Hilbert transform is the Hilbert transform of the restriction to `(-1, 1)`. -/
theorem finiteHilbertTransform_def (f : ℝ → E) :
    finiteHilbertTransform f = hilbertTransform ((Ioo (-1 : ℝ) 1).indicator f) :=
  (rfl)

/-- The finite Hilbert transform depends only on the almost-everywhere class of the function on
`(-1, 1)`. -/
theorem finiteHilbertTransform_congr_ae {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo (-1) 1)] g) :
    finiteHilbertTransform f = finiteHilbertTransform g :=
  funext (hilbertTransform_congr_ae ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioo).1 h))

end TauCeti
