/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.Analysis.Meromorphic.Continuation.Conjugate

/-!
# The continued Dedekind zeta function

Mathlib's `NumberField.dedekindZeta K` is the Dirichlet series `∑_𝔞 N𝔞 ^ (-s)` over the nonzero
integral ideals of `𝓞 K`, and its values are only meaningful on `Re s > 1`, where the series
converges. `TauCeti.LFunctions.dedekindZetaC K` is its canonical meromorphic continuation
(`TauCeti.meromorphicContinuation`): the function in meromorphic normal form on the whole plane
that agrees with `ζ_K` on `Re s > 1`, and `0` if there is none. Two such functions agreeing on a
half-plane agree everywhere, so the continued function is well defined, and every statement about
`ζ_K` off the half-plane of convergence, such as a factorization through other L-functions, is a
statement about `dedekindZetaC K`.

## Main definitions

* `TauCeti.LFunctions.dedekindZetaC`: the continued Dedekind zeta function.

## Main results

* `RingEquiv.dedekindZetaC_eq`: the field-isomorphism invariance of the series extends to the
  whole plane by applying the canonical continuation to equal functions.
* `TauCeti.LFunctions.dedekindZetaC_conj`: reflection symmetry
  `dedekindZetaC K (conj s) = conj (dedekindZetaC K s)`.
* `TauCeti.LFunctions.meromorphicNFOn_dedekindZetaC`: it is in meromorphic normal form on `ℂ`.
* `TauCeti.LFunctions.meromorphic_dedekindZetaC`: it is meromorphic on `ℂ`.
* `TauCeti.LFunctions.analyticOnNhd_dedekindZetaC`: it is holomorphic on `Re s > 1`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5.
-/

public section
noncomputable section

open Set

namespace TauCeti.LFunctions

variable (K : Type*) [Field K] [NumberField K]

/-- **The continued Dedekind zeta function** of a number field `K`: the canonical meromorphic
continuation from `Re s > 1` of Mathlib's `NumberField.dedekindZeta K`. It agrees with `ζ_K` on
`Re s > 1` once a continuation to the plane exists (`meromorphicContinuation_eqOn`), and is `0`
otherwise. -/
def dedekindZetaC : ℂ → ℂ :=
  meromorphicContinuation 1 (NumberField.dedekindZeta K)

/-- The defining equation of the continued Dedekind zeta function, through which the general
results on `meromorphicContinuation` apply to it. -/
theorem dedekindZetaC_def :
    dedekindZetaC K = meromorphicContinuation 1 (NumberField.dedekindZeta K) := (rfl)

open scoped ComplexConjugate in
/-- **Reflection symmetry of the continued Dedekind zeta function**:
`dedekindZetaC K (conj s) = conj (dedekindZetaC K s)` for every `s : ℂ`, including at its
pole `s = 1` where both sides are zero. -/
@[simp]
theorem dedekindZetaC_conj (s : ℂ) :
    dedekindZetaC K (conj s) = conj (dedekindZetaC K s) := by
  have hseries : conj ∘ NumberField.dedekindZeta K ∘ conj = NumberField.dedekindZeta K := by
    funext z
    simp only [Function.comp_apply, NumberField.dedekindZeta_conj, Complex.conj_conj]
  simpa only [dedekindZetaC_def, hseries, Function.comp_apply, Complex.conj_conj] using
    congrFun (meromorphicContinuation_conj_conj 1 (NumberField.dedekindZeta K)) (conj s)

variable {K} in
/-- The Dedekind zeta functions of isomorphic number fields agree under canonical
meromorphic continuation on the whole complex plane, including at the pole. -/
theorem _root_.RingEquiv.dedekindZetaC_eq {F : Type*} [Field F] [NumberField F] (e : K ≃+* F) :
    dedekindZetaC K = dedekindZetaC F := by
  rw [dedekindZetaC_def, dedekindZetaC_def, e.dedekindZeta_eq]

/-- The continued Dedekind zeta function is in meromorphic normal form on the plane. -/
theorem meromorphicNFOn_dedekindZetaC : MeromorphicNFOn (dedekindZetaC K) univ :=
  meromorphicNFOn_meromorphicContinuation _ _

/-- The continued Dedekind zeta function is meromorphic on the plane. -/
@[fun_prop]
theorem meromorphic_dedekindZetaC : Meromorphic (dedekindZetaC K) :=
  meromorphicOn_univ.mp (meromorphicNFOn_dedekindZetaC K).meromorphicOn

/-- The continued Dedekind zeta function is holomorphic on `Re s > 1`. -/
theorem analyticOnNhd_dedekindZetaC : AnalyticOnNhd ℂ (dedekindZetaC K) {s | 1 < s.re} :=
  analyticOnNhd_meromorphicContinuation (analyticOnNhd_dedekindZeta K)

end TauCeti.LFunctions
