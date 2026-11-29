/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Basic
import TauCeti.NumberTheory.LFunctions.Hecke.Nonvanishing.Continuation

/-!
# Nonvanishing and Landau criteria for presented Hecke L-functions

Given series agreement `hLL` on `Re z > 1` for `heckeLFunctionC χ`, this file lifts
`RayClassCharacter.meromorphicOrderAt_eq_zero_of_eqOn_LSeries_of_one_le_re` to
`heckeLFunctionC χ` on `Re s ≥ 1`:
* since `heckeLFunctionC χ` is meromorphic in normal form on `ℂ`, comparison with the analytic
  nonvanishing model yields `meromorphicOrderAt = 0` and nonvanishing away from `χ ^ 2 = 1 ∧ s = 1`;
* at `χ ^ 2 = 1 ∧ s = 1`, Landau's theorem asks for holomorphy on `{z | 1 / 2 < z.re}` and
  `¬ Tendsto (fun σ : ℝ ↦ (dedekindZetaC K σ * heckeLFunctionC χ σ).re) (𝓝[>] (1 / 2)) atTop`
  (supplying `dedekindZetaC K` internally); this excludes the principal pole `χ = 1, s = 1`, where
  `heckeLFunctionC 1` has a simple pole and is not holomorphic on `{z | 1 / 2 < z.re}`.

Unconditional canonical results (without supplying series agreement):
* `TauCeti.NumberTheory.LFunctions.Hecke.Rat.Basic` and `Rat.Nonvanishing`: over `ℚ`,
  `heckeLFunctionC χ` equals the normal form of `DirichletCharacter.LFunction` and is nonvanishing
  on `Re s ≥ 1` whenever `χ ≠ 1 ∨ s ≠ 1`.

Conditional cancellation results:
* `TauCeti.NumberTheory.LFunctions.Hecke.Nonvanishing.Basic`: unitary families and `Re s ≥ 1`
  nonvanishing of `continuedLFunctionOfWeight χ.toUnitaryIdealWeight`, assuming `χ ≠ 1` and
  excluding `s = 1` when `χ ^ 2 = 1`;
* `TauCeti.NumberTheory.LFunctions.Hecke.Cancellation`:
  `heckeLFunctionC_eqOn_continuedLFunctionOfWeight`;
* `TauCeti.NumberTheory.LFunctions.Hecke.Nonvanishing.DegreeOne`: `Re s ≥ 1` nonvanishing of
  `continuedLFunctionOfWeight χ.toUnitaryIdealWeight`, requiring `χ ≠ 1` on `Re s = 1` (which
  supplies cancellation), and `[K : ℚ] = 1` only at `χ ^ 2 = 1 ∧ s = 1`.

## Main results

* `TauCeti.LFunctions.meromorphicOrderAt_heckeLFunctionC_eq_zero_of_one_le_re`
* `TauCeti.LFunctions.heckeLFunctionC_ne_zero_of_one_le_re`

## References

* E. Landau, *Über die zu einem algebraischen Zahlkörper gehörige Zetafunction...*,
  J. Reine Angew. Math. 125 (1903), 64–188.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6 and §8.
* M. Stoll, D. Loeffler, T. Tao, `DirichletCharacter.LFunction_ne_zero_of_one_le_re` in
  `Mathlib/NumberTheory/LSeries/Nonvanishing.lean`.
-/

public section

open Filter IsDedekindDomain NumberField Set
open scoped NumberField Topology

namespace TauCeti.LFunctions

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- **Meromorphic order zero on `Re s ≥ 1` for presented Hecke L-functions.**
Given `EqOn` series agreement on `{z | 1 < z.re}` (e.g. via `heckeLFunctionC_eqOn_LSeries`),
`meromorphicOrderAt (heckeLFunctionC χ) s = 0` for `1 ≤ s.re`: with no further hypotheses beyond
series agreement away from `χ ^ 2 = 1 ∧ s = 1`, and at `χ ^ 2 = 1 ∧ s = 1` given holomorphy on
`{z | 1 / 2 < z.re}` (excluding the principal pole `χ = 1, s = 1`) and the sharp boundary
non-blowup condition with `dedekindZetaC K`.

For an arbitrary continuation `L`, see
`RayClassCharacter.meromorphicOrderAt_eq_zero_of_eqOn_LSeries_of_one_le_re`. -/
theorem meromorphicOrderAt_heckeLFunctionC_eq_zero_of_one_le_re {χ : RayClassCharacter 𝔪}
    (hLL : EqOn (heckeLFunctionC χ)
      (LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) {z | 1 < z.re})
    {s : ℂ} (hs : 1 ≤ s.re)
    (hlandau : χ ^ 2 = 1 → s = 1 →
      DifferentiableOn ℂ (heckeLFunctionC χ) {z | (1 / 2 : ℝ) < z.re} ∧
      ¬ Tendsto (fun σ : ℝ ↦ (dedekindZetaC K σ * heckeLFunctionC χ σ).re)
        (𝓝[>] (1 / 2 : ℝ)) atTop) :
    meromorphicOrderAt (heckeLFunctionC χ) s = 0 := by
  refine χ.meromorphicOrderAt_eq_zero_of_eqOn_LSeries_of_one_le_re hLL hs
    (fun _ ↦ (meromorphicNFOn_heckeLFunctionC χ (Set.mem_univ s)).meromorphicAt) ?_
  rw [toMeromorphicNFAt_eq_self.mpr (meromorphicNFOn_heckeLFunctionC χ (Set.mem_univ 1))]
  exact hlandau

/-- **Nonvanishing criterion on `Re s ≥ 1` for presented Hecke L-functions.**
Under the hypotheses of `meromorphicOrderAt_heckeLFunctionC_eq_zero_of_one_le_re`,
`heckeLFunctionC χ s ≠ 0`. For an arbitrary continuation `L`, see
`RayClassCharacter.ne_zero_of_eqOn_LSeries_of_one_le_re`. -/
theorem heckeLFunctionC_ne_zero_of_one_le_re {χ : RayClassCharacter 𝔪}
    (hLL : EqOn (heckeLFunctionC χ)
      (LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) {z | 1 < z.re})
    {s : ℂ} (hs : 1 ≤ s.re)
    (hlandau : χ ^ 2 = 1 → s = 1 →
      DifferentiableOn ℂ (heckeLFunctionC χ) {z | (1 / 2 : ℝ) < z.re} ∧
      ¬ Tendsto (fun σ : ℝ ↦ (dedekindZetaC K σ * heckeLFunctionC χ σ).re)
        (𝓝[>] (1 / 2 : ℝ)) atTop) :
    heckeLFunctionC χ s ≠ 0 :=
  ((meromorphicNFOn_heckeLFunctionC χ) (Set.mem_univ s)).meromorphicOrderAt_eq_zero_iff.mp
    (meromorphicOrderAt_heckeLFunctionC_eq_zero_of_one_le_re hLL hs hlandau)

end TauCeti.LFunctions
