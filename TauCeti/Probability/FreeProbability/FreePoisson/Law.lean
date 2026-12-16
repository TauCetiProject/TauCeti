/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.FreePoisson
public import TauCeti.Probability.FreeProbability.FreePoisson.Basic
public import TauCeti.Probability.FreeProbability.Law.Cumulant

/-!
# Free cumulants of the free Poisson law

The free Poisson law `TauCeti.Probability.freePoissonReal r c` of rate `r ≥ 0` and jump size
`c ∈ ℝ` is the compactly supported probability measure on `ℝ` whose free cumulants are
`κ_n = r c ^ n` for `n ≥ 1`. Its moments `∫ x ^ n dπ_{r,c} = c ^ n ∑_{π ∈ NC(n)} r ^ |π|` are the
moments of the algebraic free Poisson elements of `TauCeti.IsFreePoisson`, so a selfadjoint element
has the law `π_{r,c}` exactly when it is a free Poisson element. Conversely, the Marchenko–Pastur
law `MP_y` has the free cumulants `κ_n(MP_y) = y ^ (n - 1)`, so its formal R-series is the
geometric series `∑ y ^ n w ^ n = 1 / (1 - y w)`.

Since free cumulants linearize free additive convolution, free Poisson laws with a common jump size
form a semigroup, `π_{r,c} ⊞ π_{s,c} = π_{r+s,c}`. The law itself, its density, support and
moments are in `TauCeti.Probability.Distributions.FreePoisson`; the weak free Poisson limit
theorems are in `TauCeti.Probability.FreeProbability.Law.PoissonLimit`.

## Main results

* `TauCeti.Probability.freeCumulant_freePoissonReal`: `κ_n(π_{r,c}) = r c ^ n` for `n ≥ 1`.
* `TauCeti.Probability.freeCumulant_marchenkoPastur`: `κ_n(MP_y) = y ^ (n - 1)`, and
  `TauCeti.Probability.rSeries_marchenkoPastur`: the R-series of `MP_y` is `∑ y ^ n w ^ n`.
* `TauCeti.Probability.rSeries_freePoissonReal`: the R-series of `π_{r,c}` is `r c / (1 - c w)`.
* `PositiveLinearMap.law_eq_freePoissonReal_iff`: a selfadjoint element has the law `π_{r,c}`
  exactly when it is a free Poisson element of rate `r` and jump size `c`.
* `TauCeti.Probability.map_sq_semicircleReal`: the square of a centred semicircular variable of
  variance `v` has the free Poisson law of rate `1` and jump size `v`.
* `TauCeti.Probability.freePoissonReal_freeConv_freePoissonReal` and
  `TauCeti.Probability.freeConvPow_freePoissonReal`: the semigroup property.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Proposition 12.11 and
  Lecture 12.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, §5.3.3.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped NNReal ComplexOrder

namespace TauCeti.Probability

/-- **The free cumulants of the Marchenko–Pastur law** are `κ_n(MP_y) = y ^ (n - 1)` for
`n ≥ 1`; the formula also gives `κ₀ = 1` under truncated subtraction. -/
@[simp]
theorem freeCumulant_marchenkoPastur (y : ℝ≥0) (n : ℕ) :
    (marchenkoPastur y).freeCumulant n = (y : ℝ) ^ (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have h := freeCumulant_const_eq_of_forall_apply_pow (x := (Polynomial.X : Polynomial ℝ))
    (fun p : Polynomial ℝ => ∫ x, p.eval x ∂marchenkoPastur y) (fun k => (y : ℝ) ^ (k - 1))
    (univ_nonempty (α := Fin n)) fun t _ _ => by
      simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
        integral_pow_card_marchenkoPastur_eq_sum_prod y t
  rwa [Measure.freeCumulant_const_X, card_univ, Fintype.card_fin] at h

/-- **The free cumulants of the free Poisson law** are `κ_n(π_{r,c}) = r c ^ n` for `n ≥ 1`. -/
@[simp]
theorem freeCumulant_freePoissonReal (r : ℝ≥0) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (freePoissonReal r c).freeCumulant n = r * c ^ n := by
  rw [freePoissonReal_def, Measure.freeCumulant_map_const_mul, freeCumulant_marchenkoPastur,
    NNReal.coe_inv, mul_pow, inv_pow, mul_right_comm, ← pow_sub_of_lt _ (show n - 1 < n by omega),
    show n - (n - 1) = 1 by omega, pow_one]

/-- The formal **R-series of the Marchenko–Pastur law** is the geometric series
`∑_{n ≥ 0} y ^ n w ^ n = 1 / (1 - y w)`. -/
theorem rSeries_marchenkoPastur (y : ℝ≥0) :
    rSeries (fun p : Polynomial ℝ => ∫ x, p.eval x ∂marchenkoPastur y) Polynomial.X =
      PowerSeries.mk fun n => (y : ℝ) ^ n := by
  ext n
  rw [← coeff_succ_freeCumulantSeries, Measure.coeff_freeCumulantSeries_eq_freeCumulant,
    freeCumulant_marchenkoPastur, Nat.succ_sub_one, PowerSeries.coeff_mk]

/-- The formal **R-series of the free Poisson law** `π_{r,c}` is `∑_{n ≥ 0} r c ^ (n + 1) w ^ n`,
that is, `r c / (1 - c w)`. -/
theorem rSeries_freePoissonReal (r : ℝ≥0) (c : ℝ) :
    rSeries (fun p : Polynomial ℝ => ∫ x, p.eval x ∂freePoissonReal r c) Polynomial.X =
      PowerSeries.mk fun n => r * c ^ (n + 1) := by
  ext n
  rw [← coeff_succ_freeCumulantSeries, Measure.coeff_freeCumulantSeries_eq_freeCumulant,
    freeCumulant_freePoissonReal r c n.succ_ne_zero, PowerSeries.coeff_mk]

/-- **Free Poisson laws with a common jump size form a semigroup under free convolution:**
`π_{r,c} ⊞ π_{s,c} = π_{r+s,c}`. -/
@[simp]
theorem freePoissonReal_freeConv_freePoissonReal (r s : ℝ≥0) (c : ℝ) :
    (freePoissonReal r c).freeConv (freePoissonReal s c) = freePoissonReal (r + s) c := by
  have hr := isCompact_support_freePoissonReal r c
  have hs := isCompact_support_freePoissonReal s c
  have := Measure.isProbabilityMeasure_freeConv hr hs
  refine Measure.ext_of_forall_freeCumulant_eq (Measure.isCompact_support_freeConv _ _)
    (isCompact_support_freePoissonReal _ _) fun n hn => ?_
  rw [Measure.freeCumulant_freeConv hr hs hn, freeCumulant_freePoissonReal _ _ hn,
    freeCumulant_freePoissonReal _ _ hn, freeCumulant_freePoissonReal _ _ hn, NNReal.coe_add,
    add_mul]

/-- The free convolution powers of a free Poisson law are free Poisson laws:
`π_{r,c}^{⊞N} = π_{N r,c}`. -/
@[simp]
theorem freeConvPow_freePoissonReal (r : ℝ≥0) (c : ℝ) (N : ℕ) :
    (freePoissonReal r c).freeConvPow N = freePoissonReal (N * r) c := by
  have hr := isCompact_support_freePoissonReal r c
  have := Measure.isProbabilityMeasure_freeConvPow hr N
  refine Measure.ext_of_forall_freeCumulant_eq (Measure.isCompact_support_freeConvPow _ _)
    (isCompact_support_freePoissonReal _ _) fun n hn => ?_
  rw [Measure.freeCumulant_freeConvPow hr hn, freeCumulant_freePoissonReal _ _ hn,
    freeCumulant_freePoissonReal _ _ hn, NNReal.coe_mul, NNReal.coe_natCast, mul_assoc]

end TauCeti.Probability

namespace PositiveLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ)
  {a : A}

/-- A selfadjoint element `a` of a C⋆-algebra has the free Poisson law `π_{r,c}` with respect to a
positive functional `φ` if and only if it is a free Poisson element of rate `r` and jump size `c`
for `φ`, that is, `φ (a ^ n) = c ^ n ∑_{π ∈ NC(n)} r ^ |π|` for every `n`. -/
theorem law_eq_freePoissonReal_iff (ha : IsSelfAdjoint a) (r : ℝ≥0) (c : ℝ) :
    law φ a = TauCeti.Probability.freePoissonReal r c ↔
      TauCeti.IsFreePoisson φ.toLinearMap a ((r : ℝ) : ℂ) (c : ℂ) := by
  rw [eq_comm, eq_law_iff_forall_integral_pow ha
    (TauCeti.Probability.isCompact_support_freePoissonReal r c) Measure.measure_compl_support,
    TauCeti.isFreePoisson_iff_apply_pow]
  refine forall_congr' fun n => ?_
  rw [TauCeti.Probability.integral_pow_freePoissonReal, eq_comm, coe_toLinearMap]
  simp

end PositiveLinearMap

namespace TauCeti.Probability

/-- **The square of a semicircular variable is free Poisson.** The image of the centred semicircle
law of variance `v` under `x ↦ x ²` is the free Poisson law of rate `1` and jump size `v`. -/
@[simp]
theorem map_sq_semicircleReal (v : ℝ≥0) :
    (semicircleReal 0 v).map (· ^ 2) = freePoissonReal 1 v := by
  obtain ⟨A, _, _, _, φ, a, -, ha, -, hlaw, -⟩ :=
    exists_isFreelyIndependentElements_law_eq (fun _ : Unit => semicircleReal 0 v)
      fun _ => isCompact_support_semicircleReal 0 v
  have hs : IsSemicircular φ.toLinearMap (a ()) ((v : ℝ) : ℂ) := by
    simpa using (PositiveLinearMap.law_eq_semicircleReal_iff_isSemicircular_sub φ (ha ()) 0 v).1
      (hlaw ())
  rw [← hlaw (), ← PositiveLinearMap.law_cfc φ (ha ()) (· ^ 2), cfc_pow_id (a ()) 2 (ha ()),
    PositiveLinearMap.law_eq_freePoissonReal_iff φ ((ha ()).pow 2)]
  simpa using hs.isFreePoisson_sq

end TauCeti.Probability
