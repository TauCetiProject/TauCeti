/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.PadicInt.ArithmeticSquare
public import TauCeti.RingTheory.QHodge.Glue

/-!
# The glued filtration over the integers

The case `D = ℤ` of the gluing in `TauCeti.RingTheory.QHodge.Glue`, for the filtration `F¹ = 0`. The
arithmetic square of `ℤ` is exact (`TauCeti.exactSquare_int`). Gluing the trivial deformation
`(∏ ℤ_p)⟦X⟧` of `∏ ℤ_p` with `ℚ⟦X⟧` along this square gives `ℤ⟦X⟧`, and the naive filtration of the
glued ring is the `X`-adic one. Without the rational corner one only has a deformation of `∏ ℤ_p`,
which is not `ℤ` (`TauCeti.algebraMap_pi_padicInt_not_surjective`).

The product `∏ ℤ_p` is treated as one ring here. The construction of comparison data on a product
from separate data at each prime, in `TauCeti.RingTheory.QHodge.Arithmetic`, is not used.

## Main results

* `TauCeti.Examples.comap_glueMapEquiv_naiveFiltration_int`: the glued filtration is `X`-adic.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Construction 4.28.
-/

public section

open PowerSeries TauCeti.QHodge

namespace TauCeti.Examples

variable (L : Type*) [CommRing L] [Algebra (∀ p : Nat.Primes, ℤ_[p]) L] [Algebra ℚ L]
  [IsLocalization (Algebra.algebraMapSubmonoid (∀ p : Nat.Primes, ℤ_[p]) (nonZeroDivisors ℤ)) L]

/-- **The glued filtration over the integers is the `X`-adic one.** The ring glued from
`(∏ ℤ_p)⟦X⟧` and `ℚ⟦X⟧` is `ℤ⟦X⟧` by `glueMapEquiv`, and for the filtration of `ℤ` with `F¹ = 0`
the `n`-th step of the naive filtration is `Xⁿ ℤ⟦X⟧`. -/
theorem comap_glueMapEquiv_naiveFiltration_int :
    (naiveFiltration (⊥ : Ideal ℤ).algFiltration
      ((PowerSeries.map (algebraMap (∀ p : Nat.Primes, ℤ_[p]) L)).pullbackSnd
        (PowerSeries.map (algebraMap ℚ L)))).comap (glueMapEquiv (exactSquare_int L) : ℤ⟦X⟧ →+* _) =
      (Ideal.span {X}).algFiltration := by
  have hsat : ((⊥ : Ideal ℤ).algFiltration.map (algebraMap ℤ ℚ)).comap (algebraMap ℤ ℚ) =
      (⊥ : Ideal ℤ).algFiltration := by
    ext1
    funext n
    rw [AlgFiltration.comap_ideal, AlgFiltration.map_ideal, Ideal.algFiltration_ideal]
    cases n with
    | zero => rw [pow_zero, Ideal.one_eq_top, Ideal.map_top, Ideal.comap_top]
    | succ n =>
      rw [Ideal.bot_pow n.succ_ne_zero, Ideal.map_bot]
      exact Ideal.comap_bot_of_injective _ (algebraMap ℤ ℚ).injective_int
  rw [comap_glueMapEquiv_naiveFiltration _ hsat, ← naiveFiltration_map_algebraMap hsat,
    isRationalComparison_map.naiveFiltration_eq_algFiltration hsat (by simp)]

end TauCeti.Examples
