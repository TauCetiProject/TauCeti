/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Data.Comparison
public import TauCeti.NumberTheory.LFunctions.Data.DedekindZeta
public import TauCeti.NumberTheory.LFunctions.Data.RiemannZeta
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Rat

/-!
# The Dedekind zeta card of `ℚ`

Over `ℚ` the Dedekind zeta card `dedekindZetaData ℚ` is the Riemann zeta card `riemannZetaData`
field by field, with two differences that the comparison has to record.

* Every natural number `n` is the norm of exactly one ideal of `ℤ`, including `n = 0`, so the
  Dedekind coefficients are all `1`, while `ArithmeticFunction.zeta 0 = 0`. The coefficient at
  zero is not read by `LSeries`.
* The completed Dedekind zeta function is a canonical continuation, so it is in meromorphic
  normal form and vanishes at its poles `0` and `1`; Mathlib's `completedRiemannZeta` takes
  the nonzero value `completedRiemannZeta 1` at `0`. The completed functions agree off the
  poles only.

So `dedekindZetaData ℚ` is the Riemann card with coefficients `1` and its completion in normal
form (`dedekindZetaData_rat`). Off the coefficient at zero it is the normal-form Riemann card,
which `ofSeries_riemannZetaData` recovers from the series
(`dedekindZetaData_rat_eqOffZero`). It is not equal to `riemannZetaData` off the coefficient
at zero (`not_dedekindZetaData_rat_eqOffZero_riemannZetaData`).

The conductor is the absolute discriminant `1` of `ℚ`, and the gamma shifts are one real shift
`0` for the real place of `ℚ` and no complex shift.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5.
-/

public section

open Complex NumberField NumberField.InfinitePlace

namespace TauCeti.LFunctions

/-- **The Dedekind zeta card of `ℚ` is the Riemann zeta card**, with every coefficient `1`
(the zero ideal is counted at index zero) and the completed function put in meromorphic
normal form. -/
theorem dedekindZetaData_rat :
    dedekindZetaData ℚ =
      { riemannZetaData with
        coeff := 1
        completed := toMeromorphicNFOn completedRiemannZeta Set.univ } := by
  have hr := nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)
  ext1
  · funext n
    simp [dedekindZetaCoeff_rat]
  · exact PNat.eq (by simp)
  · simp [hr]
  · simp
  · simp
  · simpa using completedDedekindZeta_rat_eq_toMeromorphicNFOn
  · simp

/-- **Comparison of the Dedekind zeta card of `ℚ` with the Riemann zeta card**: off the
coefficient at zero, `dedekindZetaData ℚ` is `riemannZetaData` with its completed function put
in meromorphic normal form. The completed functions agree off the poles `0` and `1`
(`completedDedekindZeta_rat_eq_completedRiemannZeta`). -/
theorem dedekindZetaData_rat_eqOffZero :
    (dedekindZetaData ℚ).EqOffZero
      { riemannZetaData with completed := toMeromorphicNFOn completedRiemannZeta Set.univ } := by
  rw [dedekindZetaData_rat]
  exact ⟨fun n hn ↦ by simp [hn], rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The Dedekind zeta card of `ℚ` does not agree with `riemannZetaData` off the coefficient at
zero: Mathlib's `completedRiemannZeta` is nonzero at the pole `0`, where the normal-form
completion vanishes. -/
theorem not_dedekindZetaData_rat_eqOffZero_riemannZetaData :
    ¬ (dedekindZetaData ℚ).EqOffZero riemannZetaData := fun h ↦
  completedDedekindZeta_rat_ne_completedRiemannZeta (by simpa using h.completed_eq)

end TauCeti.LFunctions
