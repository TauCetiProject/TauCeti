/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.MeasureTheory.Measure.Prod.Diagonal
public import TauCeti.MeasureTheory.Measure.Prod.Extension

/-!
# Examples: extending a probability space by a new coordinate

Checks for the extension of a probability space `(Ω, P)` to `Ω × E` with `P.prod ν`, where the
old random objects are read through `Prod.fst`.

* Extending by a point changes nothing: for a probability measure `ν` on a subsingleton type,
  `P.prod ν` is the image of `P` under `ω ↦ (ω, e)`
  (`TauCeti.Examples.prod_eq_map_prodMk_of_subsingleton`, from the general
  `MeasureTheory.Measure.prod_dirac_eq_map`).
* An extension by a probability measure `ν` keeps every event of the old space, also one
  involving several dependent old variables: `(P.prod ν) (Prod.fst ⁻¹' s) = P s` for every set
  `s` (`MeasureTheory.Measure.prod_preimage_fst` with `ν univ = 1`). Taking `s = {X = Z}`, the
  extended pair `(X ∘ fst, Z ∘ fst)` agrees with the same probability as `(X, Z)`; for
  `(X, Z) = (U, U)` this probability is `1`.
* A coupling that only preserves the marginal laws can lose this. For a probability measure `P`,
  placing two copies of `U` on independent coordinates keeps the law of each, but gives
  `{U ∘ fst = U ∘ snd}` probability `0` whenever the law of `U` gives every point mass `0`
  (`ProbabilityTheory.HasLaw.prod_setOf_eq_eq_zero`), in particular for `U` uniform on
  `[0, 1]` (`TauCeti.Examples.prod_self_setOf_eq_eq_zero_of_uniform`).

The reordering of two successive extensions is
`MeasureTheory.measurePreserving_prodRightComm`, and their reassociation into one extension by
`ν.prod ξ` is Mathlib's `MeasureTheory.measurePreserving_prodAssoc`.

## References

* T. Tao, *Topics in random matrix theory*, Graduate Studies in Mathematics 132, AMS, 2012,
  §1.1.2 (extension of the sample space).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Examples

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- **Extending by a point is the identity.** For a probability measure `ν` on a subsingleton
type, the extended measure `P.prod ν` is the image of `P` under the embedding `ω ↦ (ω, e)`. -/
theorem prod_eq_map_prodMk_of_subsingleton [Subsingleton E] (P : Measure Ω)
    (ν : Measure E) [IsProbabilityMeasure ν] (e : E) : P.prod ν = P.map (fun ω ↦ (ω, e)) := by
  rw [Measure.eq_dirac_of_subsingleton ν e, Measure.prod_dirac_eq_map]

/-- **Check: preserving only marginals can separate dependent variables.** For `U` uniform on
`[0, 1]`, the coupling of two copies of `U` on independent coordinates keeps the law of each copy
but makes them agree with probability `0`, whereas the extension of the old pair `(U, U)` keeps
probability `1` (`MeasureTheory.Measure.prod_preimage_fst`). -/
theorem prod_self_setOf_eq_eq_zero_of_uniform {P : Measure Ω} {U : Ω → ℝ}
    (hU : HasLaw U (volume.restrict (Icc 0 1)) P) :
    (P.prod P) {z | U z.1 = U z.2} = 0 :=
  hU.prod_setOf_eq_eq_zero hU.aemeasurable

end TauCeti.Examples
