/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.Measure.Prod

/-!
# Examples: extending a probability space by a new coordinate

Checks for the extension of a probability space `(Ω, P)` to `Ω × E` with `P.prod ν`, where the
old random objects are read through `Prod.fst`.

* Extending by a point changes nothing: for a probability measure `ν` on a subsingleton type,
  `P.prod ν` is the image of `P` under `ω ↦ (ω, e)`
  (`TauCeti.Examples.prod_eq_map_prodMk_of_subsingleton`).
* The extension keeps every event of the old space, also one involving several dependent old
  variables: `(P.prod ν) (Prod.fst ⁻¹' s) = P s` for every set `s`
  (`TauCeti.Examples.prod_preimage_fst`). Taking `s = {X = Z}`, the extended pair
  `(X ∘ fst, Z ∘ fst)` agrees with the same probability as `(X, Z)`; for `(X, Z) = (U, U)` this
  probability is `1`.
* A coupling that only preserves the marginal laws can lose this. Placing two copies of `U` on
  independent coordinates, which keeps the law of each, gives `{U ∘ fst = U ∘ snd}` probability
  `0` whenever the law of `U` gives every point mass `0`
  (`TauCeti.Examples.prod_self_setOf_eq_eq_zero`), in
  particular for `U` uniform on `[0, 1]` (`TauCeti.Examples.prod_self_setOf_eq_of_uniform`).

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
  have hν : ν = Measure.dirac e := by
    ext s -
    rcases (Set.subsingleton_of_subsingleton (s := s)).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
    · simp
    · rw [Subsingleton.elim x e, Measure.dirac_apply_of_mem rfl,
        show ({e} : Set E) = univ from eq_univ_of_forall fun y ↦ Subsingleton.elim y e,
        measure_univ]
  subst hν
  ext s hs
  rw [Measure.prod_apply hs, Measure.map_apply measurable_prodMk_right hs,
    ← lintegral_indicator_one (measurable_prodMk_right hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [Measure.dirac_apply' _ (measurable_prodMk_left hs)]
  rfl

/-- **The extension keeps the old events.** For a probability measure `ν`, the extended measure
`P.prod ν` gives the cylinder `Prod.fst ⁻¹' s` over any set `s` of the old space its old mass
`P s`. No measurability of `s` is needed. -/
theorem prod_preimage_fst (P : Measure Ω) (ν : Measure E) [IsProbabilityMeasure ν]
    (s : Set Ω) : (P.prod ν) (Prod.fst ⁻¹' s) = P s := by
  rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]

/-- **Independent copies of a random variable with null singletons almost surely differ.** If the
law of `U` gives every point mass `0`, then the two copies `U ∘ fst` and `U ∘ snd` on the product
space `P.prod P`, each with the law of `U`, agree only on a null set. -/
theorem prod_self_setOf_eq_eq_zero {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    {P : Measure Ω} {U : Ω → α} {μ : Measure α} [NullSingletonClass μ]
    (hU : HasLaw U μ P) : (P.prod P) {z | U z.1 = U z.2} = 0 := by
  by_cases hP : SFinite P
  swap
  · simp [Measure.prod_eq_zero_of_not_sfinite hP]
  have : SFinite μ := hU.map_eq ▸ inferInstance
  have hpair : (P.prod P).map (Prod.map U U) = μ.prod μ := by
    rw [← Measure.map_prod_map_of_aemeasurable P P hU.aemeasurable hU.aemeasurable, hU.map_eq]
  rw [show {z : Ω × Ω | U z.1 = U z.2} = Prod.map U U ⁻¹' diagonal α from rfl,
    ← Measure.map_apply_of_aemeasurable (hU.aemeasurable.prodMap hU.aemeasurable)
      measurableSet_diagonal, hpair, Measure.prod_diagonal]
  simp

/-- **Check: preserving only marginals can separate dependent variables.** For `U` uniform on
`[0, 1]`, the coupling of two copies of `U` on independent coordinates keeps the law of each copy
but makes them agree with probability `0`, whereas the extension of the old pair `(U, U)` keeps
probability `1` (`TauCeti.Examples.prod_preimage_fst`). -/
theorem prod_self_setOf_eq_of_uniform {P : Measure Ω} {U : Ω → ℝ}
    (hU : HasLaw U (volume.restrict (Icc 0 1)) P) :
    (P.prod P) {z | U z.1 = U z.2} = 0 :=
  prod_self_setOf_eq_eq_zero hU

end TauCeti.Examples
