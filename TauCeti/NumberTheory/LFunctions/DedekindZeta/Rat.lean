/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# The Dedekind zeta function of `ℚ` is the Riemann zeta function

Every positive integer is the absolute norm of a unique integral ideal of `𝓞 ℚ`
(`TauCeti.dedekindZetaCoeff_rat`), so `NumberField.dedekindZeta ℚ` has the same `LSeries` as `1`
(`TauCeti.dedekindZeta_rat`), and agrees with `riemannZeta` on the half-plane `Re s > 1`. Since
`riemannZeta` is meromorphic on `ℂ` (`TauCeti.meromorphic_riemannZeta`) and analytic away from
`s = 1`, the canonical continuation `TauCeti.LFunctions.dedekindZetaC ℚ` is the meromorphic normal
form of `riemannZeta`.

At `s = 1` both functions have a simple pole (`dedekindZetaC ℚ 1 = 0` by normal-form normalization,
whereas `riemannZeta 1` is an unnormalized Hurwitz value), so the comparison is stated as an
equality of punctured germs at every `s : ℂ` and as a value identity for `s ≠ 1`. Punctured-germ
agreement transports `meromorphicOrderAt` everywhere without excluding `1` (and transports divisors
and zero counts via the general `*_congr_nhdsNE` lemmas).

The completed functions compare in the same way. The discriminant of `ℚ` is `1` and `ℚ` has one
real place and no complex place, so `completedDedekindZeta ℚ` is the meromorphic normal form of
`completedRiemannZeta`. The two agree away from the poles `0` and `1`, but not as functions:
`completedDedekindZeta ℚ 0 = 0` by normalization, whereas Mathlib's `completedRiemannZeta 0` is
`completedRiemannZeta 1 = (γ - log (4π)) / 2`, which is nonzero.

## Main results

* `TauCeti.LFunctions.dedekindZeta_rat_eq_riemannZeta`,
  `TauCeti.LFunctions.dedekindZetaC_rat_eq_toMeromorphicNFOn`,
  `TauCeti.LFunctions.dedekindZetaC_rat_eventuallyEq_riemannZeta`, and
  `TauCeti.LFunctions.dedekindZetaC_rat_eq_riemannZeta`: over `ℚ`, `ζ_ℚ` and `dedekindZetaC ℚ`
  identify with `riemannZeta`.
* `TauCeti.LFunctions.meromorphicOrderAt_dedekindZetaC_rat`: order transport at every point.
* `TauCeti.LFunctions.completedDedekindZeta_rat_eq_toMeromorphicNFOn`,
  `TauCeti.LFunctions.completedDedekindZeta_rat_eventuallyEq_completedRiemannZeta`, and
  `TauCeti.LFunctions.completedDedekindZeta_rat_eq_completedRiemannZeta`: over `ℚ`, `Λ_ℚ` is
  `completedRiemannZeta` away from its poles.
* `TauCeti.LFunctions.completedDedekindZeta_rat_ne_completedRiemannZeta`: the two total functions
  differ, at `s = 0`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5.
-/

public section

open Complex Filter NumberField NumberField.InfinitePlace Set
open scoped Topology

namespace TauCeti.LFunctions

/-- **On `Re s > 1`, the Dedekind zeta function of `ℚ` equals the Riemann zeta function.** -/
theorem dedekindZeta_rat_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta_rat, LSeries_one_eq_riemannZeta hs]

/-- **The continued Dedekind zeta function of `ℚ` is the meromorphic normal form of
`riemannZeta`.** -/
theorem dedekindZetaC_rat_eq_toMeromorphicNFOn :
    dedekindZetaC ℚ = toMeromorphicNFOn riemannZeta univ := by
  rw [dedekindZetaC_def]
  exact meromorphicContinuation_eq_toMeromorphicNFOn meromorphic_riemannZeta
    (fun s hs ↦ analyticOn_riemannZeta s fun h1 ↦ by simp [mem_singleton_iff.mp h1] at hs)
    fun _ hs ↦ (dedekindZeta_rat_eq_riemannZeta hs).symm

/-- **The continued Dedekind zeta function of `ℚ` has the punctured germ of `riemannZeta`** at
every point of the plane, including the pole `s = 1`. -/
theorem dedekindZetaC_rat_eventuallyEq_riemannZeta (s : ℂ) :
    dedekindZetaC ℚ =ᶠ[𝓝[≠] s] riemannZeta := by
  rw [dedekindZetaC_rat_eq_toMeromorphicNFOn]
  exact meromorphic_riemannZeta.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s)

/-- **The continued Dedekind zeta function of `ℚ` equals `riemannZeta`** at every `s ≠ 1`. At
`s = 1` both sides have a pole, and `dedekindZetaC_rat_eventuallyEq_riemannZeta` compares their
germs there. -/
theorem dedekindZetaC_rat_eq_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC ℚ s = riemannZeta s := by
  rw [dedekindZetaC_rat_eq_toMeromorphicNFOn,
    toMeromorphicNFOn_apply_of_analyticAt meromorphic_riemannZeta (analyticOn_riemannZeta s hs)]

/-- Transports `meromorphicOrderAt` from `dedekindZetaC ℚ` to `riemannZeta` at every `s : ℂ`,
including at `s = 1`, since the two functions agree as punctured germs. -/
@[simp]
theorem meromorphicOrderAt_dedekindZetaC_rat (s : ℂ) :
    meromorphicOrderAt (dedekindZetaC ℚ) s = meromorphicOrderAt riemannZeta s :=
  meromorphicOrderAt_congr (dedekindZetaC_rat_eventuallyEq_riemannZeta s)

/-! ### The completed functions -/

/-- **The completed Dedekind zeta function of `ℚ` is the meromorphic normal form of
`completedRiemannZeta`.** -/
theorem completedDedekindZeta_rat_eq_toMeromorphicNFOn :
    completedDedekindZeta ℚ = toMeromorphicNFOn completedRiemannZeta univ := by
  rw [completedDedekindZeta_def]
  refine meromorphicContinuation_eq_toMeromorphicNFOn meromorphic_completedRiemannZeta
    (fun s hs ↦ ?_) fun s hs ↦ ?_
  · have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
    exact analyticAt_completedRiemannZeta h0 h1
  · have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hΓ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs)
    rw [dedekindZeta_rat_eq_riemannZeta hs, riemannZeta_def_of_ne_zero h0, discr_rat,
      nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ),
      nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)]
    simp [field]

/-- **The completed Dedekind zeta function of `ℚ` has the punctured germ of
`completedRiemannZeta`** at every point of the plane, including the poles `0` and `1`. -/
theorem completedDedekindZeta_rat_eventuallyEq_completedRiemannZeta (s : ℂ) :
    completedDedekindZeta ℚ =ᶠ[𝓝[≠] s] completedRiemannZeta := by
  rw [completedDedekindZeta_rat_eq_toMeromorphicNFOn]
  exact meromorphic_completedRiemannZeta.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
    (mem_univ s)

/-- **The completed Dedekind zeta function of `ℚ` equals `completedRiemannZeta`** away from the
poles `0` and `1`. At the poles `completedDedekindZeta_rat_eventuallyEq_completedRiemannZeta`
compares the germs, and `completedDedekindZeta_rat_ne_completedRiemannZeta` shows that the values
differ. -/
theorem completedDedekindZeta_rat_eq_completedRiemannZeta {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    completedDedekindZeta ℚ s = completedRiemannZeta s := by
  rw [completedDedekindZeta_rat_eq_toMeromorphicNFOn, toMeromorphicNFOn_apply_of_analyticAt
    meromorphic_completedRiemannZeta (analyticAt_completedRiemannZeta h0 h1)]

/-- The completed Dedekind zeta function of `ℚ` is not Mathlib's `completedRiemannZeta` as a total
function: at the pole `0` the former is `0` by normalization, while `completedRiemannZeta 0` is
the nonzero value `completedRiemannZeta 1`. -/
theorem completedDedekindZeta_rat_ne_completedRiemannZeta :
    completedDedekindZeta ℚ ≠ completedRiemannZeta := by
  intro h
  apply completedRiemannZeta_ne_zero_of_one_le_re (s := 1) (by simp)
  have h01 := completedRiemannZeta_one_sub 1
  rw [sub_self] at h01
  rw [← h01, ← h, completedDedekindZeta_zero]

end TauCeti.LFunctions
