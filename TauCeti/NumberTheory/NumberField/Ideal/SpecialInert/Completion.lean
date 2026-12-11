/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Ideal.SpecialInert
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
import TauCeti.NumberTheory.NumberField.Ideal.Norm

/-!
# Completions at special inert primes

At a special inert prime `v` in an extension of number fields `F / K`, the local extension at
the unique prime of `F` above `v` is unramified of degree `[F : K]`. Its residue field has
`(absNorm v) ^ [F : K]` elements. To identify the lower completion with the rational p-adic field,
apply `HeightOneSpectrum.adicCompletionEquivPadicOfPrimeAbsNorm` from
`NumberTheory.NumberField.FinitePlace.Padic.PrimeNorm` using `Ideal.IsSpecialInert.prime_absNorm`
and `Ideal.IsSpecialInert.ramificationIdx_int_eq_one`. In particular a special inert place of a
CM extension gives an unramified quadratic extension of the rational p-adic field.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), Definition 3.3.4.
-/

public section

open IsDedekindDomain NumberField
open scoped AdicCompletionExtension ValuativeRel

namespace Ideal.IsSpecialInert

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  {v : HeightOneSpectrum (𝓞 K)}

/-- At a special inert place, the completed extension has the full global degree. -/
theorem finrank_adicCompletion_primeAbove (h : v.asIdeal.IsSpecialInert F) :
    Module.finrank (v.adicCompletion K) (h.primeAbove.adicCompletion F) = Module.finrank K F := by
  rw [HeightOneSpectrum.finrank_adicCompletion, asIdeal_primeAbove, h.ramificationIdx_map,
    h.inertiaDeg_map, one_mul]

/-- The completed extension at a special inert place is unramified. -/
theorem isUnramified_adicCompletion_primeAbove (h : v.asIdeal.IsSpecialInert F) :
    TauCeti.IsUnramified (v.adicCompletion K) (h.primeAbove.adicCompletion F) := by
  rw [HeightOneSpectrum.isUnramified_adicCompletion_iff, asIdeal_primeAbove]
  exact h.ramificationIdx_map

/-- The residue cardinality of the upper completion at a special inert place is the absolute
norm of the lower place raised to the global degree. -/
theorem natCard_residueField_adicCompletion_primeAbove (h : v.asIdeal.IsSpecialInert F) :
    Nat.card 𝓀[h.primeAbove.adicCompletion F] =
      v.asIdeal.absNorm ^ Module.finrank K F := by
  rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, asIdeal_primeAbove,
    absNorm_algebraMap_ringOfIntegers]

end Ideal.IsSpecialInert
