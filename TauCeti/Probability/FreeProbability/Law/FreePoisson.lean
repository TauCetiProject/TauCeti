/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
public import TauCeti.Probability.FreeProbability.Law.Convergence
public import TauCeti.Probability.FreeProbability.Law.Cumulant
public import TauCeti.Probability.FreeProbability.PoissonLimit
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.MarchenkoPastur.Moments

/-!
# The free Poisson law and the weak free Poisson limit theorem

For a rate `r ≥ 0` and a jump size `c ∈ ℝ`, the *free Poisson law* `π_{r,c}` is the compactly
supported probability measure on `ℝ` whose free cumulants are `κ_n = r c ^ n` for `n ≥ 1`. It is
the dilation by `r c` of the Marchenko–Pastur law of aspect ratio `r⁻¹`; under Lean's convention
`0⁻¹ = 0` and `marchenkoPastur 0 = δ₁`, the same formula gives `π_{0,c} = δ₀`. Its moments are

`∫ x ^ n dπ_{r,c} = c ^ n ∑_{π ∈ NC(n)} r ^ |π|`,

the moments of the algebraic free Poisson elements of `TauCeti.IsFreePoisson`. Conversely, the
Marchenko–Pastur law `MP_y` has the free cumulants `κ_n(MP_y) = y ^ (n - 1)`, so its formal
R-series is the geometric series `∑ y ^ n w ^ n = 1 / (1 - y w)`.

Since free cumulants linearize free additive convolution, free Poisson laws with a common jump size
form a semigroup, `π_{r,c} ⊞ π_{s,c} = π_{r+s,c}`. The free Poisson limit theorem identifies the
weak limit of the laws of sums of `N` free elements with the Bernoulli moments `r / N * c ^ k`: in
particular, sums of `N` free projections of trace `r / N` have laws converging weakly to `π_{r,1}`.
Such projections exist in a state only once `N ≥ r`, so the hypotheses are required only for all
large `N`. Realizing `N` free copies of a law `μ_N` turns this into the measure-level statement that
`μ_N^{⊞N}` converges weakly to `π_{r,c}` when `μ_N` has the moments `r / N * c ^ k` for `k ≥ 1`.

## Main definitions

* `TauCeti.Probability.freePoissonReal r c`: the free Poisson law of rate `r` and jump size `c`.

## Main results

* `TauCeti.Probability.freePoissonReal_eq_withDensity`: `π_{r,1}` is the atom
  `(1 - r)₊ δ₀` plus the density `√((b - t) (t - a)) / (2 π t)` on `[a, b]`,
  `a = (1 - √r) ²`, `b = (1 + √r) ²`.
* `TauCeti.Probability.integral_pow_card_freePoissonReal`,
  `TauCeti.Probability.integral_pow_freePoissonReal`: the moments of `π_{r,c}`.
* `TauCeti.Probability.freeCumulant_freePoissonReal`: `κ_n(π_{r,c}) = r c ^ n` for `n ≥ 1`.
* `TauCeti.Probability.freeCumulant_marchenkoPastur`: `κ_n(MP_y) = y ^ (n - 1)`, and
  `TauCeti.Probability.rSeries_marchenkoPastur`: the R-series of `MP_y` is `∑ y ^ n w ^ n`.
* `TauCeti.Probability.rSeries_freePoissonReal`: the R-series of `π_{r,c}` is `r c / (1 - c w)`.
* `TauCeti.Probability.marchenkoPastur_eq_freePoissonReal`: `MP_y = π_{y⁻¹,y}` for `y ≠ 0`.
* `PositiveLinearMap.law_eq_freePoissonReal_iff`: a selfadjoint element has the law `π_{r,c}`
  exactly when it is a free Poisson element of rate `r` and jump size `c`.
* `TauCeti.Probability.map_sq_semicircleReal`: the square of a centred semicircular variable of
  variance `v` has the free Poisson law of rate `1` and jump size `v`.
* `TauCeti.Probability.freePoissonReal_freeConv_freePoissonReal` and
  `TauCeti.Probability.freeConvPow_freePoissonReal`: the semigroup property.
* `TauCeti.IsFreelyIndependentElements.tendsto_law_sum_freePoissonReal`: the weak free Poisson
  limit theorem, and
  `TauCeti.IsFreelyIndependentElements.tendsto_law_sum_freePoissonReal_of_isStarProjection` for
  free projections of trace `r / N`.
* `TauCeti.Probability.tendsto_freeConvPow_freePoissonReal`: the same limit theorem for the free
  convolution powers `μ_N^{⊞N}` of laws with the Bernoulli moments `r / N * c ^ k`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Proposition 12.11 and
  Lecture 12.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, §5.3.3.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Finset
open scoped NNReal ComplexOrder

namespace TauCeti.Probability

/-- The **free Poisson law** `π_{r,c}` of rate `r ≥ 0` and jump size `c`: the pushforward of the
Marchenko–Pastur law `marchenkoPastur r⁻¹` along `x ↦ r c x`. Its free cumulants are `r c ^ n`
(`freeCumulant_freePoissonReal`). For `r = 0` or `c = 0` it is `δ₀`. -/
def freePoissonReal (r : ℝ≥0) (c : ℝ) : Measure ℝ :=
  (marchenkoPastur r⁻¹).map (((r : ℝ) * c) * ·)

instance isProbabilityMeasure_freePoissonReal (r : ℝ≥0) (c : ℝ) :
    IsProbabilityMeasure (freePoissonReal r c) := by
  rw [freePoissonReal]
  infer_instance

/-- The free Poisson law has compact support. -/
theorem isCompact_support_freePoissonReal (r : ℝ≥0) (c : ℝ) :
    IsCompact (freePoissonReal r c).support := by
  have hK : IsCompact ((((r : ℝ) * c) * ·) '' Set.Icc 0 ((1 + √((r⁻¹ : ℝ≥0) : ℝ)) ^ 2)) :=
    isCompact_Icc.image (continuous_const.mul continuous_id)
  refine hK.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed hK.isClosed ?_)
  rw [freePoissonReal]
  refine (ae_map_iff (measurable_const_mul _).aemeasurable hK.isClosed.measurableSet).2 ?_
  filter_upwards [ae_mem_Icc_zero_marchenkoPastur r⁻¹] with x hx
  exact Set.mem_image_of_mem _ hx

/-- **The density of the free Poisson law.** The free Poisson law of rate `r` and jump size `1` is
the atom `(1 - r)₊ δ₀` plus the density `√((b - t) (t - a)) / (2 π t)`, where `a = (1 - √r) ²` and
`b = (1 + √r) ²`. The real square root vanishes outside `[a, b]`, so for `r = 0` the density is
zero, and the value of the density at `t = 0` is immaterial. -/
theorem freePoissonReal_eq_withDensity (r : ℝ≥0) :
    freePoissonReal r 1 = ENNReal.ofReal (1 - r) • Measure.dirac 0 +
      volume.withDensity fun t ↦ ENNReal.ofReal
        (√(((1 + √(r : ℝ)) ^ 2 - t) * (t - (1 - √(r : ℝ)) ^ 2)) / (2 * Real.pi * t)) := by
  rcases eq_or_ne r 0 with rfl | hr0'
  · -- At rate `0` the radicand `-(1 - t) ²` is nonpositive, so the density vanishes.
    have h0 (t : ℝ) : √((1 - t) * (t - 1)) = 0 :=
      Real.sqrt_eq_zero'.2 (by nlinarith [sq_nonneg (t - 1)])
    simp [h0, freePoissonReal]
  have hr : 0 < r := pos_iff_ne_zero.2 hr0'
  have hr0 : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hr0'
  have hlin : (fun x : ℝ => (r : ℝ) * 1 * x) = fun x => 0 + (r : ℝ) * x := by
    funext x
    ring
  rw [freePoissonReal, marchenkoPastur_eq_withDensity (inv_pos.2 hr),
    Measure.map_add _ _ (measurable_const_mul _),
    Measure.map_smul _ (measurable_const_mul _).aemeasurable, hlin,
    map_affine_withDensity_volume _ hr0]
  congr 2
  · rw [NNReal.coe_inv]
    field_simp
  · simp
  · funext t
    rw [affineDensity_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    set s := √(r : ℝ)
    have hs : 0 < s := Real.sqrt_pos.2 (NNReal.coe_pos.2 hr)
    have hrs : (r : ℝ) = s ^ 2 := (Real.sq_sqrt r.coe_nonneg).symm
    have hinv : √((r⁻¹ : ℝ≥0) : ℝ) = s⁻¹ := by rw [NNReal.coe_inv, Real.sqrt_inv]
    rw [hinv, NNReal.coe_inv, hrs, sub_zero, abs_of_pos (by positivity)]
    have hprod : ((1 + s⁻¹) ^ 2 - t / s ^ 2) * (t / s ^ 2 - (1 - s⁻¹) ^ 2) =
        ((1 + s) ^ 2 - t) * (t - (1 - s) ^ 2) / (s ^ 2) ^ 2 := by
      field_simp
      ring
    rw [hprod, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · field_simp

/-- The free Poisson law of rate `0` is the point mass at `0`. -/
@[simp]
theorem freePoissonReal_zero_left (c : ℝ) : freePoissonReal 0 c = Measure.dirac 0 := by
  simp [freePoissonReal]

/-- The free Poisson law of jump size `0` is the point mass at `0`. -/
@[simp]
theorem freePoissonReal_zero_right (r : ℝ≥0) : freePoissonReal r 0 = Measure.dirac 0 := by
  simp [freePoissonReal, Measure.map_const]

/-- Dilating the free Poisson law of jump size `c` by `d` gives jump size `d c`. -/
theorem map_const_mul_freePoissonReal (r : ℝ≥0) (c d : ℝ) :
    (freePoissonReal r c).map (d * ·) = freePoissonReal r (d * c) := by
  rw [freePoissonReal, freePoissonReal,
    Measure.map_map (measurable_const_mul _) (measurable_const_mul _)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

/-- A block of size `k ≥ 1` of a noncrossing partition contributes the same weight to the moments
of `marchenkoPastur r⁻¹` dilated by `r c` as the free cumulant `r c ^ k`. -/
private theorem mul_pow_mul_inv_pow_sub_one (r : ℝ≥0) (c : ℝ) {k : ℕ} (hk : k ≠ 0) :
    ((r : ℝ) * c) ^ k * ((r⁻¹ : ℝ≥0) : ℝ) ^ (k - 1) = r * c ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hr' : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hr
  rw [Nat.succ_sub_one, NNReal.coe_inv, inv_pow, mul_pow, pow_succ (r : ℝ)]
  field_simp

/-- **Moment–cumulant formula for the free Poisson law.** For any finite set `s` in a linear
order, `∫ x ^ |s| dπ_{r,c}` is the sum over noncrossing partitions `π` of `s` of
`∏_{B ∈ π} r c ^ |B|`. -/
theorem integral_pow_card_freePoissonReal {α : Type*} [LinearOrder α] (r : ℝ≥0) (c : ℝ)
    (s : Finset α) :
    ∫ x, x ^ #s ∂freePoissonReal r c =
      ∑ π : NoncrossingPartition s, ∏ B ∈ π.val.parts, (r : ℝ) * c ^ #B := by
  rw [freePoissonReal, integral_map (measurable_const_mul _).aemeasurable (by fun_prop)]
  simp_rw [mul_pow ((r : ℝ) * c)]
  rw [integral_const_mul, integral_pow_card_marchenkoPastur_eq_sum_prod, mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [← π.val.sum_card_parts, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun B hB =>
    mul_pow_mul_inv_pow_sub_one r c (π.val.nonempty_of_mem_parts hB).card_ne_zero

/-- **The moments of the free Poisson law**:
`∫ x ^ n dπ_{r,c} = c ^ n ∑_{π ∈ NC(n)} r ^ |π|`. -/
theorem integral_pow_freePoissonReal (r : ℝ≥0) (c : ℝ) (n : ℕ) :
    ∫ x, x ^ n ∂freePoissonReal r c =
      c ^ n * ∑ π : NoncrossingPartition (univ : Finset (Fin n)), (r : ℝ) ^ #π.val.parts := by
  have h := integral_pow_card_freePoissonReal r c (univ : Finset (Fin n))
  rwa [NoncrossingPartition.sum_prod_mul_pow_card, card_univ, Fintype.card_fin] at h

/-- **The free cumulants of the free Poisson law** are `κ_n(π_{r,c}) = r c ^ n` for `n ≥ 1`. -/
@[simp]
theorem freeCumulant_freePoissonReal (r : ℝ≥0) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (freePoissonReal r c).freeCumulant n = r * c ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have h := freeCumulant_const_eq_of_forall_apply_pow (x := (Polynomial.X : Polynomial ℝ))
    (fun p : Polynomial ℝ => ∫ x, p.eval x ∂freePoissonReal r c) (fun k => (r : ℝ) * c ^ k)
    (univ_nonempty (α := Fin n)) fun t _ _ => by
      simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
        integral_pow_card_freePoissonReal r c t
  rwa [Measure.freeCumulant_const_X, card_univ, Fintype.card_fin] at h

/-- The free Poisson law `π_{r,c}` has mean `r c`. -/
theorem integral_id_freePoissonReal (r : ℝ≥0) (c : ℝ) :
    ∫ x, x ∂freePoissonReal r c = r * c := by
  rw [← Measure.freeCumulant_one, freeCumulant_freePoissonReal r c one_ne_zero, pow_one]

/-- The free Poisson law `π_{r,c}` has second moment `r c ² + (r c) ²`, so its variance is
`r c ²`. -/
theorem integral_sq_freePoissonReal (r : ℝ≥0) (c : ℝ) :
    ∫ x, x ^ 2 ∂freePoissonReal r c = r * c ^ 2 + (r * c) ^ 2 := by
  have h := Measure.freeCumulant_two (freePoissonReal r c)
  rw [freeCumulant_freePoissonReal r c two_ne_zero, integral_id_freePoissonReal] at h
  linarith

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

/-- For a positive aspect ratio `y`, the Marchenko–Pastur law `MP_y` is the free Poisson law of
rate `y⁻¹` and jump size `y`. -/
theorem marchenkoPastur_eq_freePoissonReal {y : ℝ≥0} (hy : y ≠ 0) :
    marchenkoPastur y = freePoissonReal y⁻¹ y := by
  rw [freePoissonReal, inv_inv, NNReal.coe_inv, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hy)]
  simp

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
  rw [TauCeti.Probability.integral_pow_freePoissonReal, eq_comm]
  push_cast
  rfl

end PositiveLinearMap

namespace TauCeti.Probability

/-- **The square of a semicircular variable is free Poisson.** The image of the centred semicircle
law of variance `v` under `x ↦ x ²` is the free Poisson law of rate `1` and jump size `v`. -/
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

namespace TauCeti.IsFreelyIndependentElements

variable {A : ℕ → Type*} [∀ N, CStarAlgebra (A N)] [∀ N, PartialOrder (A N)]
  [∀ N, StarOrderedRing (A N)] {φ : ∀ N, A N →ₚ[ℂ] ℂ} {b : ∀ N, Fin N → A N}

/-- **The weak free Poisson limit theorem.** Let `φ N` be states and `b N j` selfadjoint, and
suppose that, for all large `N`, the elements `b N 0, …, b N (N - 1)` are free with the Bernoulli
moments `φ N (b N j ^ k) = r / N * c ^ k` for `k ≥ 1`. Then the laws of the row sums converge
weakly to the free Poisson law `π_{r,c}`. -/
theorem tendsto_law_sum_freePoissonReal
    (h : ∀ᶠ N in atTop, IsFreelyIndependentElements (φ N).toLinearMap (b N))
    (hφ : ∀ N, φ N 1 = 1) (hb : ∀ N j, IsSelfAdjoint (b N j)) {r : ℝ≥0} {c : ℝ}
    (hmom : ∀ᶠ N in atTop, ∀ j k, k ≠ 0 →
      φ N (b N j ^ k) = ((r : ℝ) : ℂ) / N * (c : ℂ) ^ k) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun N =>
      ⟨(φ N).law (∑ j, b N j),
        (φ N).isProbabilityMeasure_law (hφ N) (isSelfAdjoint_sum _ fun j _ => hb N j)⟩) atTop
      (𝓝 (Probability.freePoissonReal r c).toProbabilityMeasure) := by
  refine PositiveLinearMap.tendsto_law_of_tendsto_apply_pow φ hφ (fun N => ∑ j, b N j)
    (fun N => isSelfAdjoint_sum _ fun j _ => hb N j)
    (Probability.isCompact_support_freePoissonReal r c) Measure.measure_compl_support
    fun n => ?_
  have := tendsto_apply_sum_pow_of_apply_pow_eq_div_mul_pow (φ := fun N => (φ N).toLinearMap) h
    (Eventually.of_forall hφ) hmom n
  simpa [Probability.integral_pow_freePoissonReal] using this

/-- **The weak free Poisson limit theorem for projections.** Let `φ N` be states and `b N j`
selfadjoint. If, for all large `N`, the elements `b N 0, …, b N (N - 1)` are free projections of
trace `r / N`, then the laws of their sums converge weakly to the free Poisson law `π_{r,1}` of
rate `r`. Such projections exist only once `N ≥ r`. -/
theorem tendsto_law_sum_freePoissonReal_of_isStarProjection
    (h : ∀ᶠ N in atTop, IsFreelyIndependentElements (φ N).toLinearMap (b N))
    (hφ : ∀ N, φ N 1 = 1) (hb : ∀ N j, IsSelfAdjoint (b N j)) {r : ℝ≥0}
    (hp : ∀ᶠ N in atTop, ∀ j, IsStarProjection (b N j) ∧ φ N (b N j) = ((r : ℝ) : ℂ) / N) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun N =>
      ⟨(φ N).law (∑ j, b N j),
        (φ N).isProbabilityMeasure_law (hφ N) (isSelfAdjoint_sum _ fun j _ => hb N j)⟩) atTop
      (𝓝 (Probability.freePoissonReal r 1).toProbabilityMeasure) := by
  refine tendsto_law_sum_freePoissonReal h hφ hb ?_
  filter_upwards [hp] with N hN j k hk
  rw [(hN j).1.isIdempotentElem.pow_eq hk, (hN j).2]
  simp

end TauCeti.IsFreelyIndependentElements

namespace TauCeti.Probability

/-- **The free Poisson limit theorem for free convolution powers.** Let `μ N` be compactly
supported probability measures with, for all large `N`, the Bernoulli moments
`∫ x ^ k dμ_N = r / N * c ^ k` for `k ≥ 1`, as for `(1 - r / N) δ₀ + (r / N) δ_c` once `N ≥ r`.
Then the free convolution powers `μ_N^{⊞N}` converge weakly to the free Poisson law `π_{r,c}`. -/
theorem tendsto_freeConvPow_freePoissonReal {μ : ℕ → Measure ℝ} [∀ N, IsProbabilityMeasure (μ N)]
    (hμ : ∀ N, IsCompact (μ N).support) {r : ℝ≥0} {c : ℝ}
    (hmom : ∀ᶠ N in atTop, ∀ k, k ≠ 0 → ∫ x, x ^ k ∂μ N = r / N * c ^ k) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N => ⟨(μ N).freeConvPow N, Measure.isProbabilityMeasure_freeConvPow (hμ N) N⟩) atTop
      (𝓝 (freePoissonReal r c).toProbabilityMeasure) := by
  -- Realize `μ_N^{⊞N}` as the law of a sum of `N` free copies of `μ N`.
  choose A _ _ _ φ b hφ hb hfree hlaw _ using fun N =>
    exists_isFreelyIndependentElements_law_eq (fun _ : Fin N => μ N) fun _ => hμ N
  refine (IsFreelyIndependentElements.tendsto_law_sum_freePoissonReal
    (Eventually.of_forall hfree) hφ hb ?_).congr fun N => Subtype.ext ?_
  · filter_upwards [hmom] with N hN j k hk
    rw [← PositiveLinearMap.ofReal_integral_pow_law _ (hb N j), hlaw N j, hN k hk]
    push_cast
    rfl
  · simpa using (hfree N).law_sum (hφ N) (T := univ) (fun j _ => hb N j) fun j _ => hlaw N j

end TauCeti.Probability
