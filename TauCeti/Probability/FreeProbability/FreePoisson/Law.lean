/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.FreePoisson.Basic
public import TauCeti.Probability.FreeProbability.FreePoisson.Basic
public import TauCeti.Probability.FreeProbability.Law.MultiplicativeConvolution
public import TauCeti.Probability.FreeProbability.Law.RTransform
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.Distributions.FreePoisson.Moments
import TauCeti.Probability.Distributions.MarchenkoPastur.Moments

/-!
# The free Poisson law in free probability

The free Poisson law `π_{r, c}` (`TauCeti.Probability.freePoisson`) of rate `r ≥ 0` and jump size
`c ∈ ℝ` is the compactly supported probability measure on `ℝ` whose free cumulants are
`κ_n = r * c ^ n` for every `n ≥ 1`. Its moments
`∫ x ^ n dπ_{r, c} = c ^ n * ∑_{π ∈ NC(n)} r ^ |π|` (`TauCeti.Probability.integral_pow_freePoisson`)
make it the law of a selfadjoint free Poisson element (`TauCeti.IsFreePoisson`) of a
C⋆-probability space, and a compactly supported probability measure is `π_{r, c}` exactly when it
has these free cumulants. In particular the Marchenko–Pastur law `MP_y` has the free cumulants
`κ_n(MP_y) = y ^ (n - 1)`, so its formal R-series is the geometric series `1 / (1 - y w)`, and
the R-transform of `π_{r, c}` is `R(w) = r c / (1 - c w)` for `|c w| < 1`.

Since free cumulants linearize free additive convolution, the free Poisson laws with a common jump
form a convolution semigroup in the rate: `π_{r, c} ⊞ π_{r', c} = π_{r + r', c}`.

Free multiplicative convolution with `MP_y` glues the cumulants `y ^ (|B| - 1)` along Kreweras
complements: for a compactly supported probability measure `ν`,
`∫ xⁿ d(MP_y ⊠ ν) = ∑_{σ ∈ NC(n)} y ^ (|σ| - 1) ∏_{B ∈ σ} ∫ x^{|B|} dν`, and the same formula with
free cumulants in place of moments gives `κ_n(MP_y ⊠ ν)`. When `ν` lives on `[0, ∞)` these are
also the moments of the population-covariance law `ν ⊠ MP_y`. Through the moment–cumulant relation
the moment series `M` of `MP_y ⊠ ν` and `M_ν` of `ν` satisfy `M(w) = M_ν(w (1 - y + y M(w)))`,
the formal power series form of Silverstein's equation. For `y = 1` the free cumulants of
`MP₁ ⊠ ν` are the moments of `ν`: `MP₁ ⊠ ν` is the free compound Poisson law of rate `1` and jump
law `ν`.

## Main results

* `MeasureTheory.Measure.freeCumulant_freePoisson`: the free cumulants `κ_n(π_{r, c}) = r c ^ n`.
* `MeasureTheory.Measure.freeCumulant_marchenkoPastur`: `κ_n(MP_y) = y ^ (n - 1)`, and
  `TauCeti.Probability.rSeries_marchenkoPastur`: the R-series of `MP_y` is `∑ y ^ n w ^ n`.
* `TauCeti.Probability.rSeries_freePoisson`: the R-series of `π_{r, c}` is `r c / (1 - c w)`.
* `MeasureTheory.Measure.rTransform_freePoisson` and
  `MeasureTheory.Measure.rTransform_marchenkoPastur`: the R-transforms `r c / (1 - c w)` of
  `π_{r, c}` for `|c w| < 1`, and `1 / (1 - y w)` of `MP_y` for `y |w| < 1`.
* `MeasureTheory.Measure.eq_freePoisson_iff_freeCumulant`: a compactly supported probability
  measure is `π_{r, c}` if and only if its free cumulants are `r c ^ n`.
* `PositiveLinearMap.law_eq_freePoisson_iff`: a selfadjoint element has the law `π_{r, c}` if and
  only if it is a free Poisson element of rate `r` and jump size `c`.
* `MeasureTheory.Measure.freePoisson_freeConv_freePoisson` and
  `MeasureTheory.Measure.freeConvPow_freePoisson`: free convolutions of free Poisson laws.
* `MeasureTheory.Measure.integral_pow_card_marchenkoPastur_freeMulConv` and
  `MeasureTheory.Measure.freeCumulant_card_marchenkoPastur_freeMulConv`: the moments and free
  cumulants of `MP_y ⊠ ν`.
* `MeasureTheory.Measure.subst_mk_integral_pow_marchenkoPastur_freeMulConv`: the formal
  Silverstein equation `M(w) = M_ν(w (1 - y + y M(w)))`.
* `MeasureTheory.Measure.freeCumulant_marchenkoPastur_one_freeMulConv`: `κ_n(MP₁ ⊠ ν) = ∫ xⁿ dν`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 12, for free
  Poisson and free compound Poisson laws, their free cumulants and their free convolutions, and
  Lecture 14, for products of free variables.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, §5.3.3.
* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), §3.1.3, (3.9), for Silverstein's equation.
-/

public section

noncomputable section

open Finset MeasureTheory NNReal TauCeti TauCeti.Probability
open scoped ComplexOrder ENNReal

namespace PositiveLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ)
  {a : A}

/-- **The law of a free Poisson element.** A selfadjoint element `a` of a C⋆-algebra has the free
Poisson law of rate `r` and jump size `c` with respect to `φ` if and only if it is free Poisson of
rate `r` and jump size `c` for `φ`. -/
theorem law_eq_freePoisson_iff (ha : IsSelfAdjoint a) (r : ℝ≥0) (c : ℝ) :
    law φ a = TauCeti.Probability.freePoisson r c ↔
      IsFreePoisson φ.toLinearMap a ((r : ℝ) : ℂ) (c : ℂ) := by
  rw [eq_comm, eq_law_iff_forall_integral_pow ha isCompact_uIcc
    (TauCeti.Probability.freePoisson_compl_uIcc r c), isFreePoisson_iff_apply_pow]
  refine forall_congr' fun n ↦ ?_
  rw [TauCeti.Probability.integral_pow_freePoisson, coe_toLinearMap, eq_comm]
  simp

end PositiveLinearMap

namespace MeasureTheory.Measure

/-- **The free cumulants of the free Poisson law.** For `n ≥ 1`, the `n`-th free cumulant of the
free Poisson law of rate `r` and jump size `c` is `r * c ^ n`. -/
@[simp]
theorem freeCumulant_freePoisson (r : ℝ≥0) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (freePoisson r c).freeCumulant n = r * c ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [← coeff_freeCumulantSeries_eq_freeCumulant, coeff_freeCumulantSeries,
    freeCumulant_const_eq_of_forall_apply_pow _ (fun k ↦ (r : ℝ) * c ^ k) univ_nonempty,
    card_univ, Fintype.card_fin]
  intro t _ _
  simpa using integral_pow_card_freePoisson_eq_sum_prod r c t

/-- **The free cumulants of the Marchenko–Pastur law** are `κ_n(MP_y) = y ^ (n - 1)` for
`n ≥ 1`; the formula also gives `κ₀ = 1` under truncated subtraction. -/
@[simp]
theorem freeCumulant_marchenkoPastur (y : ℝ≥0) (n : ℕ) :
    (marchenkoPastur y).freeCumulant n = (y : ℝ) ^ (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have h := freeCumulant_const_eq_of_forall_apply_pow (x := (Polynomial.X : Polynomial ℝ))
    (fun p : Polynomial ℝ ↦ ∫ x, p.eval x ∂marchenkoPastur y) (fun k ↦ (y : ℝ) ^ (k - 1))
    (univ_nonempty (α := Fin n)) fun t _ _ ↦ by
      simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
        integral_pow_card_marchenkoPastur_eq_sum_prod y t
  rwa [freeCumulant_const_X, card_univ, Fintype.card_fin] at h

/-- **Free cumulants determine the free Poisson law.** A compactly supported probability measure
is the free Poisson law of rate `r` and jump size `c` if and only if its free cumulants are
`κ_n = r * c ^ n` for every `n ≥ 1`. -/
theorem eq_freePoisson_iff_freeCumulant {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (r : ℝ≥0) (c : ℝ) :
    μ = freePoisson r c ↔ ∀ n, n ≠ 0 → μ.freeCumulant n = r * c ^ n := by
  refine ⟨fun h n hn ↦ h ▸ freeCumulant_freePoisson r c hn, fun h ↦ ?_⟩
  refine ext_of_forall_freeCumulant_eq hμ (isCompact_support_freePoisson r c) fun n hn ↦ ?_
  rw [h n hn, freeCumulant_freePoisson r c hn]

/-- **Free Poisson laws form a semigroup under free convolution.** For a common jump size `c`,
`π_{r, c} ⊞ π_{r', c} = π_{r + r', c}`. -/
@[simp]
theorem freePoisson_freeConv_freePoisson (r r' : ℝ≥0) (c : ℝ) :
    (freePoisson r c).freeConv (freePoisson r' c) = freePoisson (r + r') c := by
  have hr := isCompact_support_freePoisson r c
  have hr' := isCompact_support_freePoisson r' c
  have := isProbabilityMeasure_freeConv hr hr'
  refine (eq_freePoisson_iff_freeCumulant (isCompact_support_freeConv _ _) _ _).2 fun n hn ↦ ?_
  rw [freeCumulant_freeConv hr hr' hn, freeCumulant_freePoisson _ _ hn,
    freeCumulant_freePoisson _ _ hn]
  push_cast
  ring

/-- The free convolution powers of a free Poisson law are free Poisson laws:
`π_{r, c}^{⊞N} = π_{N r, c}`. -/
@[simp]
theorem freeConvPow_freePoisson (r : ℝ≥0) (c : ℝ) (N : ℕ) :
    (freePoisson r c).freeConvPow N = freePoisson (N * r) c := by
  have hr := isCompact_support_freePoisson r c
  have := isProbabilityMeasure_freeConvPow hr N
  refine (eq_freePoisson_iff_freeCumulant (isCompact_support_freeConvPow _ _) _ _).2
    fun n hn ↦ ?_
  rw [freeCumulant_freeConvPow hr hn, freeCumulant_freePoisson _ _ hn]
  push_cast
  ring

/-- The R-transform of the free Poisson law of rate `s` and jump size `c` is
`R(w) = s c / (1 - c w)` for `|c w| < 1`, since its free cumulants are `κₙ = s cⁿ`. -/
theorem rTransform_freePoisson (s : NNReal) (c : ℝ) {w : ℂ} (hw : |c| * ‖w‖ < 1) :
    (freePoisson s c).rTransform w = s * c * (1 - c * w)⁻¹ := by
  have hcw : ‖(c : ℂ) * w‖ < 1 := by rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [rTransform_eq_tsum, ← tsum_geometric_of_norm_lt_one hcw, ← _root_.tsum_mul_left]
  exact tsum_congr fun n ↦ by
    rw [freeCumulant_freePoisson s c n.add_one_ne_zero]
    push_cast
    ring

/-- The R-transform of the Marchenko–Pastur law `MP_y` is `R(w) = 1 / (1 - y w)` for `y |w| < 1`:
`MP_0` is the point mass `δ_1`, and for `y ≠ 0`, `MP_y` is the free Poisson law of rate `1 / y`
and jump size `y`. -/
theorem rTransform_marchenkoPastur (y : NNReal) {w : ℂ} (hw : (y : ℝ) * ‖w‖ < 1) :
    (marchenkoPastur y).rTransform w = (1 - (y : ℝ) * w)⁻¹ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [marchenkoPastur_zero]
  have hy' : ((y : ℝ) : ℂ) ≠ 0 := mod_cast hy
  rw [marchenkoPastur_eq_freePoisson hy, rTransform_freePoisson _ _ (by rwa [NNReal.abs_eq]),
    NNReal.coe_inv, Complex.ofReal_inv, inv_mul_cancel₀ hy', one_mul]

/-! ### Free multiplicative convolution with the Marchenko–Pastur law -/

/-- Over the parts of a noncrossing partition `π`, the free cumulants
`κ_{|B|}(MP_y) = y ^ (|B| - 1)` multiply to `y ^ (|K(π)| - 1)`, where `K(π)` is the Kreweras
complement of `π`. -/
private theorem prod_freeCumulant_marchenkoPastur (y : ℝ≥0) {α : Type*} [LinearOrder α]
    {s : Finset α} (π : NoncrossingPartition s) :
    ∏ B ∈ π.val.parts, (marchenkoPastur y).freeCumulant #B =
      (y : ℝ) ^ (#(NoncrossingPartition.kreweras π).val.parts - 1) := by
  simp only [freeCumulant_marchenkoPastur, prod_pow_eq_pow_sum, π.val.sum_card_sub_one]
  congr 1
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finpartition.parts_eq_empty_iff.2 rfl, Finpartition.parts_eq_empty_iff.2 rfl]
    simp
  -- `|π| + |K(π)| = |s| + 1`.
  have h := NoncrossingPartition.card_parts_add_card_parts_kreweras π hs
  omega

/-- **Moments of `MP_y ⊠ ν`.** For a compactly supported probability measure `ν` on `ℝ` and a
finite set `s` of positions in a linear order,
`∫ x ^ |s| d(MP_y ⊠ ν) = ∑_{σ ∈ NC(s)} y ^ (|σ| - 1) ∏_{B ∈ σ} ∫ x^{|B|} dν`. These are the moments
of the population-covariance law `ν ⊠ MP_y`, which for `ν` on `[0, ∞)` is the same measure
(`MeasureTheory.Measure.freeMulConv_comm`). For `ν = δ₁` they are the moments
`∑_{σ ∈ NC(s)} y ^ (|σ| - 1)` of `MP_y`. -/
theorem integral_pow_card_marchenkoPastur_freeMulConv (y : ℝ≥0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : IsCompact ν.support) {α : Type*} [LinearOrder α]
    (s : Finset α) :
    ∫ x, x ^ #s ∂(marchenkoPastur y).freeMulConv ν =
      ∑ σ : NoncrossingPartition s, (y : ℝ) ^ (#σ.val.parts - 1) * ∏ B ∈ σ.val.parts,
        ∫ x, x ^ #B ∂ν := by
  rw [integral_pow_card_freeMulConv (isCompact_support_marchenkoPastur y)
    (ae_nonneg_marchenkoPastur y) hν s]
  -- Reindex the sum by the Kreweras complement.
  exact Fintype.sum_bijective _ NoncrossingPartition.kreweras_bijective _ _ fun π ↦ by
    rw [prod_freeCumulant_marchenkoPastur y π]

/-- **Free cumulants of `MP_y ⊠ ν`.** For a compactly supported probability measure `ν` on `ℝ` and
a finite set `s` of positions in a linear order,
`κ_{|s|}(MP_y ⊠ ν) = ∑_{σ ∈ NC(s)} y ^ (|σ| - 1) ∏_{B ∈ σ} κ_{|B|}(ν)`. -/
theorem freeCumulant_card_marchenkoPastur_freeMulConv (y : ℝ≥0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : IsCompact ν.support) {α : Type*} [LinearOrder α]
    (s : Finset α) :
    ((marchenkoPastur y).freeMulConv ν).freeCumulant #s =
      ∑ σ : NoncrossingPartition s, (y : ℝ) ^ (#σ.val.parts - 1) * ∏ B ∈ σ.val.parts,
        ν.freeCumulant #B := by
  rw [freeCumulant_card_freeMulConv (isCompact_support_marchenkoPastur y)
    (ae_nonneg_marchenkoPastur y) hν s]
  -- Reindex the sum by the Kreweras complement.
  exact Fintype.sum_bijective _ NoncrossingPartition.kreweras_bijective _ _ fun π ↦ by
    rw [prod_freeCumulant_marchenkoPastur y π]

/-- **`MP₁ ⊠ ν` is the free compound Poisson law of rate `1` and jump law `ν`:** for a compactly
supported probability measure `ν` on `ℝ`, the free cumulants of `MP₁ ⊠ ν` are the moments of `ν`,
`κ_n(MP₁ ⊠ ν) = ∫ xⁿ dν`. For `ν = δ_c` this is the free Poisson law `π_{1, c}`. -/
theorem freeCumulant_marchenkoPastur_one_freeMulConv {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (n : ℕ) :
    ((marchenkoPastur 1).freeMulConv ν).freeCumulant n = ∫ x, x ^ n ∂ν := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have h := freeCumulant_card_marchenkoPastur_freeMulConv 1 hν (univ : Finset (Fin n))
  simp only [NNReal.coe_one, one_pow, one_mul] at h
  rwa [← integral_pow_card_eq_sum_prod_freeCumulant ν univ_nonempty, card_univ,
    Fintype.card_fin] at h

/-- **The moment series of `MP_y ⊠ ν` solves Silverstein's equation formally.** For a compactly
supported probability measure `ν` on `ℝ`, let `M(w) = ∑ₙ (∫ xⁿ d(MP_y ⊠ ν)) wⁿ` and
`M_ν(w) = ∑ₙ (∫ xⁿ dν) wⁿ` be the moment series. Then `M(w) = M_ν(w (1 - y + y M(w)))`. In the
variable `w = 1 / z`, with `m(z) = -z⁻¹ M(z⁻¹)` and the companion `c(z) = -(1 - y) / z + y m(z)`,
this is the formal power series form of Silverstein's equation
`z = -1 / c(z) + y ∫ t / (1 + t c(z)) dν(t)` (`TauCeti.Probability.IsSilversteinSolution`); the
corresponding identity of analytic functions of `z` is not proved here. -/
theorem subst_mk_integral_pow_marchenkoPastur_freeMulConv (y : ℝ≥0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : IsCompact ν.support) :
    (PowerSeries.mk fun n ↦ ∫ x, x ^ n ∂ν).subst (PowerSeries.X *
        (PowerSeries.C (1 - (y : ℝ)) + PowerSeries.C (y : ℝ) *
          PowerSeries.mk fun n ↦ ∫ x, x ^ n ∂(marchenkoPastur y).freeMulConv ν)) =
      PowerSeries.mk fun n ↦ ∫ x, x ^ n ∂(marchenkoPastur y).freeMulConv ν := by
  have := isProbabilityMeasure_freeMulConv (isCompact_support_marchenkoPastur y)
    (ae_nonneg_marchenkoPastur y) hν
  rcases eq_or_ne y 0 with rfl | hy
  · -- `MP₀ = δ₁` is the identity for `⊠`.
    simp [marchenkoPastur_zero, dirac_one_freeMulConv ν hν]
  set M := PowerSeries.mk fun n ↦ ∫ x, x ^ n ∂(marchenkoPastur y).freeMulConv ν with hM
  set Mν := PowerSeries.mk fun n ↦ ∫ x, x ^ n ∂ν with hMν
  -- The coefficients of positive order of `1 - y + y N` are those of `N` times `y`.
  have hcoeff (N : PowerSeries ℝ) (hN : PowerSeries.constantCoeff N = 1) (k : ℕ) :
      PowerSeries.coeff k (PowerSeries.C (1 - (y : ℝ)) + PowerSeries.C (y : ℝ) * N) =
        if k = 0 then 1 else y * PowerSeries.coeff k N := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hN]
    · simp [hk, PowerSeries.coeff_C]
  have hCν (k : ℕ) (hk : k ≠ 0) :
      PowerSeries.coeff k (PowerSeries.C (1 - (y : ℝ)) + PowerSeries.C (y : ℝ) * Mν) =
        y * ∫ x, x ^ k ∂ν := by
    rw [hcoeff Mν (by simp [hMν])]
    simp only [hk, ↓reduceIte, hMν, PowerSeries.coeff_mk]
  -- The moment–cumulant relation `C(w N(w)) = N(w)` for `N = 1 - y + y M` and
  -- `C = 1 - y + y M_ν`: the moments of order `n ≥ 1` of `MP_y ⊠ ν` are
  -- `y⁻¹ ∑_{σ ∈ NC(n)} ∏_{B ∈ σ} y m_{|B|}(ν)`.
  have hsubst := NoncrossingPartition.subst_eq_of_forall_sum_prod_coeff_eq (α := ℕ)
    (C := PowerSeries.C (1 - (y : ℝ)) + PowerSeries.C (y : ℝ) * Mν)
    (M := PowerSeries.C (1 - (y : ℝ)) + PowerSeries.C (y : ℝ) * M) (by simp [hMν]) fun s ↦ by
      rw [hcoeff M (by simp [hM])]
      rcases s.eq_empty_or_nonempty with rfl | hs
      · rw [Fintype.sum_unique, Finpartition.parts_eq_empty_iff.2 rfl, prod_empty]
        simp
      simp only [hs.card_pos.ne', ↓reduceIte, hM, PowerSeries.coeff_mk]
      rw [integral_pow_card_marchenkoPastur_freeMulConv y hν s, mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [prod_congr rfl fun B hB ↦ hCν #B (σ.val.nonempty_of_mem_parts hB).card_pos.ne',
        prod_mul_distrib, prod_const, ← mul_assoc, ← pow_succ',
        Nat.sub_add_cancel (σ.val.parts_nonempty hs.ne_empty).card_pos]
  -- Cancel `1 - y` and then the factor `y ≠ 0`.
  have hS : PowerSeries.HasSubst
      (PowerSeries.X * (PowerSeries.C (1 - (y : ℝ)) + PowerSeries.C (y : ℝ) * M)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.subst_add hS, PowerSeries.subst_mul hS, PowerSeries.subst_C,
    PowerSeries.subst_C, ← PowerSeries.C_apply, ← PowerSeries.C_apply] at hsubst
  refine mul_left_cancel₀ (fun h ↦ hy ?_) (add_left_cancel hsubst)
  simpa using congrArg PowerSeries.constantCoeff h

end MeasureTheory.Measure

namespace TauCeti.Probability

/-- The formal **R-series of the Marchenko–Pastur law** is the geometric series
`∑_{n ≥ 0} y ^ n w ^ n = 1 / (1 - y w)`. -/
theorem rSeries_marchenkoPastur (y : ℝ≥0) :
    rSeries (fun p : Polynomial ℝ ↦ ∫ x, p.eval x ∂marchenkoPastur y) Polynomial.X =
      PowerSeries.mk fun n ↦ (y : ℝ) ^ n := by
  ext n
  rw [← coeff_succ_freeCumulantSeries, Measure.coeff_freeCumulantSeries_eq_freeCumulant,
    Measure.freeCumulant_marchenkoPastur, Nat.succ_sub_one, PowerSeries.coeff_mk]

/-- The formal **R-series of the free Poisson law** `π_{r, c}` is
`∑_{n ≥ 0} r c ^ (n + 1) w ^ n`, that is, `r c / (1 - c w)`. -/
theorem rSeries_freePoisson (r : ℝ≥0) (c : ℝ) :
    rSeries (fun p : Polynomial ℝ ↦ ∫ x, p.eval x ∂freePoisson r c) Polynomial.X =
      PowerSeries.mk fun n ↦ r * c ^ (n + 1) := by
  ext n
  rw [← coeff_succ_freeCumulantSeries, Measure.coeff_freeCumulantSeries_eq_freeCumulant,
    Measure.freeCumulant_freePoisson r c n.succ_ne_zero, PowerSeries.coeff_mk]

end TauCeti.Probability
