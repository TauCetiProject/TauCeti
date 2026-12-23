/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Hyperbolic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.SpecificLimits.LogOneSubPow
import TauCeti.Dynamics.PeriodicPts.ToralEndomorphism
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.RingTheory.PolynomialLaw.Determinant.RootProducts

/-!
# Exponential growth of the fixed-point counts of toral endomorphisms

Let `A` be a square integer matrix, `f_A = TauCeti.toralEndomorphism A` the endomorphism of the
torus `UnitAddTorus ι` that it induces, and `λ` the complex characteristic roots of `A`, counted
with algebraic multiplicity. The number of fixed points of `f_A^m` is `|det (1 - A ^ m)|`
(`TauCeti.natCard_fixedPoints_iterate_toralEndomorphism`), and `det (1 - A ^ m) = ∏ (1 - λ ^ m)`,
so for every `m`

`#Fix(f_A^m) = ∏ ‖1 - λ ^ m‖`.

When `A` is hyperbolic, that is `‖λ‖ ≠ 1` for every `λ`, each factor satisfies
`log ‖1 - λ ^ m‖ / m → log⁺ ‖λ‖`. So `log #Fix(f_A^m) / m` tends to `∑ log⁺ ‖λ‖`, the logarithmic
Mahler measure of the characteristic polynomial of `A` over `ℂ`. Here `#Fix` is `Nat.card`, and for
`m = 0` the term `log #Fix(f_A^0) / 0` is the junk value `0`; this does not change the limit.

The hyperbolicity hypothesis is needed: for `A = !![2, 0; 0, -1]` the count is `2 (2 ^ m - 1)` for
odd `m` and `0` (infinitely many fixed points) for even `m`, so the sequence has no limit.

## Main statements

* `TauCeti.natCard_fixedPoints_iterate_toralEndomorphism_eq_prod_aroots`:
  `#Fix(f_A^m) = ∏ ‖1 - λ ^ m‖` over the complex characteristic roots `λ` of `A`.
* `TauCeti.tendsto_log_natCard_fixedPoints_iterate_toralEndomorphism`: for hyperbolic `A`,
  `log #Fix(f_A^m) / m` tends to the logarithmic Mahler measure of the characteristic polynomial
  of `A`.

-/

public section

open Filter Function Polynomial Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The fixed-point count as a product over the eigenvalues.** For every square integer matrix
`A` and every `m`, the number of fixed points of the `m`-th iterate of the toral endomorphism of
`A` is `∏ ‖1 - λ ^ m‖` over the complex characteristic roots `λ` of `A`, counted with algebraic
multiplicity. Both sides are `0` when there are infinitely many fixed points. -/
theorem natCard_fixedPoints_iterate_toralEndomorphism_eq_prod_aroots (A : Matrix ι ι ℤ) (m : ℕ) :
    (Nat.card (fixedPoints (⇑(toralEndomorphism A))^[m]) : ℝ) =
      ((A.charpoly.aroots ℂ).map fun z ↦ ‖1 - z ^ m‖).prod := by
  -- The determinant law of `Matrix ι ι ℤ` has value `det` and characteristic polynomial `charpoly`.
  have hdet := Determinant.algebraMap_apply_aeval_eq_prod_aroots
    (Determinant.algHomDet (AlgHom.id ℤ (Matrix ι ι ℤ))) A (S := ℂ) (IsAlgClosed.splits _)
    (1 - X ^ m)
  simp only [Determinant.algHomDet_apply, Determinant.charpoly_algHomDet, AlgHom.id_apply,
    map_sub, map_one, map_pow, aeval_X, eq_intCast] at hdet
  rw [natCard_fixedPoints_iterate_toralEndomorphism, Nat.cast_natAbs, Int.cast_abs,
    ← Complex.norm_intCast, hdet, Multiset.norm_prod, Multiset.map_map, comp_def]

/-- **Growth of the fixed-point counts of a hyperbolic toral endomorphism.** If no complex
characteristic root of the integer matrix `A` has norm `1`, then `log #Fix(f_A^m) / m` tends to
the logarithmic Mahler measure of the characteristic polynomial of `A` over `ℂ`, that is, to
`∑ log ‖λ‖` over the characteristic roots `λ` with `‖λ‖ > 1`. -/
theorem tendsto_log_natCard_fixedPoints_iterate_toralEndomorphism (A : Matrix ι ι ℤ)
    (hA : A.IsSpectrallyHyperbolic) :
    Tendsto (fun m : ℕ ↦ Real.log (Nat.card (fixedPoints (⇑(toralEndomorphism A))^[m])) / m)
      atTop (𝓝 (A.map (Int.castRingHom ℂ)).charpoly.logMahlerMeasure) := by
  rw [logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots,
    (Matrix.charpoly_monic _).leadingCoeff, norm_one, Real.log_one, zero_add, ← algebraMap_int_eq,
    Matrix.roots_charpoly_map_eq_aroots]
  refine (tendsto_multiset_sum _ fun z hz ↦
    tendsto_log_norm_one_sub_pow_div_atTop (hA.norm_ne_one hz)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  -- For `m ≠ 0` no factor `‖1 - λ ^ m‖` vanishes, since `‖λ‖ ≠ 1`.
  have hne : ∀ x ∈ (A.charpoly.aroots ℂ).map fun z ↦ ‖1 - z ^ m‖, x ≠ 0 := by
    simp only [Multiset.mem_map]
    rintro _ ⟨z, hz, rfl⟩ h
    rw [norm_eq_zero, sub_eq_zero] at h
    exact hA.norm_ne_one hz ((pow_eq_one_iff_of_nonneg (norm_nonneg z) hm).1
      (by rw [← norm_pow, ← h, norm_one]))
  rw [natCard_fixedPoints_iterate_toralEndomorphism_eq_prod_aroots, Real.log_multiset_prod hne,
    Multiset.map_map, comp_def, Multiset.sum_map_div]

end TauCeti
