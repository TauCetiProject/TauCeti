/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.PowerSeries.EvalAt
import Mathlib.Algebra.CharP.Algebra
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.OpenDisc.AnalyticSubst
import TauCeti.RingTheory.PowerSeries.TateAlgebra

/-!
# The logarithm on the open unit disc of a complete ultrametric field

Let `E` be a complete ultrametric normed field, for instance a finite extension of `ℚ_[p]` or
`ℂ_[p]`. Mathlib's logarithm `NormedSpace.log` is given on the open unit disc about `1` by the
series `log (1 + z) = ∑ (-1) ^ (n + 1) zⁿ / n` (`NormedSpace.hasSum_log_of_norm_sub_one_lt_one`).
This file proves that it turns products of principal units into sums on the *whole* disc:

`log (x * y) = log x + log y` for `‖x - 1‖ < 1` and `‖y - 1‖ < 1`.

For a normed `ℚ_[p]`-algebra, on the smaller disc of radius `p ^ (-1 / (p - 1))` where the
logarithm inverts the exponential, this is `TauCeti.log_mul_of_norm_sub_one_lt`. On the whole
disc there is no exponential to fall back on (at `p = 2` the root of unity `-1` lies in the disc
and `log (-1) = 0`), so the identity is obtained from the formal identity
`log ((1 + X) (1 + c X)) = log (1 + X) + log (1 + c X)` of `PowerSeries.logOf_mul`. For
`‖c‖ ≤ 1` the polynomial `(1 + X) (1 + c X) - 1` maps the open unit disc into itself with Gauss
norm less than one on every smaller closed disc, so substituting it into the logarithm series is
an analytic substitution on the open unit disc, and point evaluation commutes with it
(`TauCeti.PowerSeries.OnOpenDisc.evalAt_analyticSubst`). Evaluating at `z` gives the identity for
`x = 1 + z` and `y = 1 + c z`; after ordering the two factors by norm every pair of principal
units has this form. Outside characteristic zero `NormedSpace.log` is the junk value `0`, and the
identity is trivial.

## Main results

* `PowerSeries.evalAt_log`: in a topological `ℚ`-algebra, the series `log (1 + X)` evaluates to
  `NormedSpace.log (1 + s)` at `s`.
* `NormedSpace.log_mul_of_norm_sub_one_lt_one`: `log (x * y) = log x + log y` on principal units.
* `NormedSpace.log_pow_of_norm_sub_one_lt_one`: `log (x ^ n) = n * log x` on principal units.
* `TauCeti.norm_pow_sub_one_lt_one`: powers of principal units are principal units.

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, 2nd ed., Chapter IV, §1.
* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.4.
-/

public section

open PowerSeries TauCeti.PowerSeries

attribute [local instance] TauCeti.PowerSeries.OnOpenDisc.radius_pos

/-- **The logarithm series evaluates to the logarithm.** In a topological `ℚ`-algebra, the power
series `log (1 + X)` evaluated at `s` is `NormedSpace.log (1 + s)`: both are the sum of the series
`∑ (-1) ^ (n + 1) sⁿ / n`. -/
@[simp]
theorem PowerSeries.evalAt_log {A : Type*} [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
    [IsTopologicalRing A] (s : A) :
    (PowerSeries.log A).evalAt s = NormedSpace.log (1 + s) := by
  rw [evalAt_def, NormedSpace.log_eq_tsum ℚ]
  simp only [add_sub_cancel_left]
  congr with n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [coeff_log, hn, Algebra.smul_def]

/-- The polynomial `(1 + X) (1 + c X) - 1 = (1 + c) X + c X²`, whose substitution into the logarithm
series gives the product law. -/
private noncomputable def productPoly {R : Type*} [CommRing R] (c : R) : Polynomial R :=
  Polynomial.C (1 + c) * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2

/-- Formally, `log (1 + ((1 + X) (1 + c X) - 1)) = log (1 + X) + log (1 + c X)`. -/
private theorem subst_log_productPoly {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) :
    (PowerSeries.log R).subst (productPoly c : R⟦X⟧) =
      PowerSeries.log R + rescale c (PowerSeries.log R) := by
  have h1 : 1 + (productPoly c : R⟦X⟧) = (1 + X) * rescale c (1 + X) := by
    simp only [productPoly, map_add, map_one, rescale_X, Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
    ring
  have h2 : (PowerSeries.log R).subst (productPoly c : R⟦X⟧) =
      logOf (1 + (productPoly c : R⟦X⟧)) := by
    rw [logOf_eq, add_sub_cancel_left]
  rw [h2, h1, logOf_mul (by simp) (by simp), logOf_rescale c (by simp), logOf_one_add_X]

/-- In an ultrametric seminormed ring with `‖1‖ = 1`, powers of a principal unit are principal
units: `‖x - 1‖ < 1` implies `‖x ^ n - 1‖ < 1`. -/
theorem TauCeti.norm_pow_sub_one_lt_one {R : Type*} [SeminormedRing R] [NormOneClass R]
    [IsUltrametricDist R] {x : R} (hx : ‖x - 1‖ < 1) (n : ℕ) : ‖x ^ n - 1‖ < 1 :=
  (TauCeti.norm_pow_sub_one_le_norm_sub_one
    (TauCeti.norm_eq_one_of_norm_one_sub_lt_one (by rwa [norm_sub_rev])).le n).trans_lt hx

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

/-- For `‖c‖ ≤ 1`, the polynomial `(1 + c) X + c X²` has Gauss norm less than one on every closed
disc of radius less than one. -/
private theorem norm_restrict_productPoly_lt {c : E} (hc : ‖c‖ ≤ 1) (s : Set.Ioo (0 : ℝ) 1) :
    ‖OnOpenDisc.restrict s (OnOpenDisc.polynomialHom (productPoly c))‖ < 1 := by
  have hs0 : (0 : ℝ) ≤ s := s.property.1.le
  have hs1 : (s : ℝ) < 1 := s.property.2
  have hc1 : ‖1 + c‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le norm_one.le hc)
  refine (norm_le_iff.mpr fun n ↦ ?_).trans_lt hs1
  rw [OnOpenDisc.coe_restrict, OnOpenDisc.coe_polynomialHom, Polynomial.coeff_coe]
  rcases n with _ | _ | _ | n
  · simp [productPoly, hs0]
  · simpa [productPoly] using mul_le_of_le_one_left hs0 hc1
  · simp only [productPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X]
    simpa using mul_le_of_le_one_left (by positivity) hc |>.trans
      (pow_le_of_le_one hs0 hs1.le two_ne_zero)
  · simp only [productPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X]
    simp [hs0]

variable [CompleteSpace E]

namespace NormedSpace

/-- The product law in the normalized form `x = 1 + z`, `y = 1 + c z` with `‖c‖ ≤ 1`: evaluate
the analytic substitution of `(1 + c) X + c X²` into `log (1 + X)` at `z`. -/
private theorem log_one_add_mul_one_add_mul [CharZero E] {z c : E} (hz : ‖z‖ < 1)
    (hc : ‖c‖ ≤ 1) : log ((1 + z) * (1 + c * z)) = log (1 + z) + log (1 + c * z) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let g : OnOpenDisc.subring E 1 := OnOpenDisc.polynomialHom (productPoly c)
  have hg := norm_restrict_productPoly_lt hc
  have hsub : HasSubst (g : E⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp [g, productPoly])
  have hz' : ‖c * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hz
  -- The coefficients of the substituted series sum to `log (1 + z) + log (1 + c z)` at `z`.
  have hsum : HasSum (fun n ↦ coeff n ((PowerSeries.log E).subst (g : E⟦X⟧)) • z ^ n)
      (log (1 + z) + log (1 + c * z)) := by
    rw [← evalAt_log, ← evalAt_log, OnOpenDisc.coe_polynomialHom, subst_log_productPoly]
    convert ((onOpenDisc_log (K := E)).hasSum_evalAt hz).add
      ((onOpenDisc_log (K := E)).hasSum_evalAt hz') using 1
    ext n
    simp only [map_add, coeff_rescale, smul_eq_mul, mul_pow]
    ring
  -- Evaluation at `z` commutes with the analytic substitution.
  have heval := OnOpenDisc.evalAt_analyticSubst g hg hz
    ⟨PowerSeries.log E, OnOpenDisc.mem_subring.mpr onOpenDisc_log⟩
  rw [OnOpenDisc.coe_analyticSubst_eq_subst g hg hsub, evalAt_def, hsum.tsum_eq] at heval
  rw [heval, evalAt_log, OnOpenDisc.coe_polynomialHom, evalAt_coe]
  congr 1
  simp only [productPoly, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- **The logarithm is a homomorphism on principal units.** In a complete ultrametric normed
field, `log (x * y) = log x + log y` whenever `‖x - 1‖ < 1` and `‖y - 1‖ < 1`. -/
theorem log_mul_of_norm_sub_one_lt_one {x y : E} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) :
    log (x * y) = log x + log y := by
  -- Outside characteristic zero the logarithm is the junk value `0`.
  rcases isEmpty_or_nonempty (Algebra ℚ E) with _ | ⟨⟨_⟩⟩
  · simp [log_of_isEmpty_algebra_rat]
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  -- Write `x = 1 + z`, `y = 1 + w` and divide the factor of smaller norm by the other.
  wlog hle : ‖y - 1‖ ≤ ‖x - 1‖ generalizing x y
  · rw [mul_comm, add_comm]
    exact this hy hx (le_of_not_ge hle)
  rcases eq_or_ne (x - 1) 0 with h0 | h0
  · rw [sub_eq_zero.mp h0, one_mul, log_one, zero_add]
  have hc : ‖(y - 1) / (x - 1)‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ hle (norm_nonneg _)
  have h := log_one_add_mul_one_add_mul hx hc
  rwa [div_mul_cancel₀ _ h0, add_sub_cancel, add_sub_cancel] at h

/-- On principal units the logarithm turns powers into multiples: `log (x ^ n) = n * log x`. -/
theorem log_pow_of_norm_sub_one_lt_one {x : E} (hx : ‖x - 1‖ < 1) (n : ℕ) :
    log (x ^ n) = n * log x := by
  induction n with
  | zero => simp [log_one]
  | succ n ih =>
    rw [pow_succ, log_mul_of_norm_sub_one_lt_one (TauCeti.norm_pow_sub_one_lt_one hx n) hx, ih]
    push_cast
    ring

end NormedSpace
