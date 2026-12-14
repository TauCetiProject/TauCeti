/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
public import TauCeti.Probability.FreeProbability.FreePoisson.Basic
public import TauCeti.Probability.FreeProbability.Law.Cumulant
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.MarchenkoPastur.Moments
import TauCeti.Probability.Distributions.Semicircle.Moments
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# The free Poisson law

For a rate `r ≥ 0` and a jump size `c ∈ ℝ`, the *free Poisson law* `π_{r, c}` is the compactly
supported probability measure on `ℝ` whose free cumulants are `κ_n = r * c ^ n` for every
`n ≥ 1`. By the moment–cumulant formula its moments are

`∫ x ^ n dπ_{r, c} = c ^ n * ∑_{π ∈ NC(n)} r ^ |π|`,

so it is the law of a selfadjoint free Poisson element (`TauCeti.IsFreePoisson`) of a
C⋆-probability space.

The Marchenko–Pastur law `MP_y` has the free cumulants `κ_n = y ^ (n - 1)`, so the free Poisson
law of rate `r > 0` and jump `1` is the dilation of `MP_{1/r}` by `r`, and the general jump `c` is
a further dilation by `c`. We define `freePoisson r c` as the pushforward of `MP_{1/r}` under
`x ↦ r c x`; at `r = 0` this is `δ₀`, since `MP_0 = δ₁`. For `r > 0` and `c = 1`, with
`a = (1 - √r)²` and `b = (1 + √r)²`,

`π_{r, 1} = (1 - r)₊ δ₀ + √((b - t)(t - a)) / (2π t) 𝟙_{[a, b]}(t) dt`,

with an integrable singularity at `t = 0` when `r = 1`.

Since free cumulants linearize free additive convolution, the free Poisson laws with a common jump
form a convolution semigroup in the rate: `π_{r, c} ⊞ π_{r', c} = π_{r + r', c}`. The square of a
centred semicircular variable of variance `v` has the law `π_{1, v}`.

## Main definitions

* `TauCeti.Probability.freePoisson r c`: the free Poisson law of rate `r` and jump size `c`.

## Main results

* `TauCeti.Probability.integral_pow_freePoisson`: the moments
  `∫ x ^ n dπ_{r, c} = c ^ n * ∑_{π ∈ NC(n)} r ^ |π|`.
* `MeasureTheory.Measure.freeCumulant_freePoisson`: the free cumulants `κ_n(π_{r, c}) = r c ^ n`.
* `MeasureTheory.Measure.eq_freePoisson_iff_freeCumulant`: a compactly supported probability
  measure is `π_{r, c}` if and only if its free cumulants are `r c ^ n`.
* `TauCeti.Probability.freePoisson_one_eq_withDensity`: the atom and the density of `π_{r, 1}`.
* `TauCeti.Probability.support_freePoisson_one`: the support of `π_{r, 1}`.
* `TauCeti.Probability.isCompact_support_freePoisson`: free Poisson laws are compactly supported.
* `PositiveLinearMap.law_eq_freePoisson_iff`: a selfadjoint element has the law `π_{r, c}` if and
  only if it is a free Poisson element of rate `r` and jump size `c`.
* `MeasureTheory.Measure.freePoisson_freeConv_freePoisson` and
  `MeasureTheory.Measure.freeConvPow_freePoisson`: free convolutions of free Poisson laws.
* `TauCeti.Probability.map_sq_semicircleReal_zero`: the square of a centred semicircle law of
  variance `v` is `π_{1, v}`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 12, for free
  Poisson laws, their free cumulants and their free convolutions.
-/

public section

noncomputable section

open Finset MeasureTheory NNReal TauCeti TauCeti.Probability
open scoped ComplexOrder ENNReal

namespace TauCeti.Probability

/-- The **free Poisson law** of rate `r` and jump size `c`: the pushforward of the
Marchenko–Pastur law `MP_{1/r}` under `x ↦ r c x`. It is the compactly supported probability
measure whose free cumulants are `κ_n = r * c ^ n` for `n ≥ 1`
(`MeasureTheory.Measure.freeCumulant_freePoisson`). At `r = 0` it is `δ₀`, since `MP_0 = δ₁`. -/
def freePoisson (r : ℝ≥0) (c : ℝ) : Measure ℝ :=
  (marchenkoPastur r⁻¹).map fun x ↦ r * c * x

/-- The free Poisson law is the dilation of a Marchenko–Pastur law. -/
theorem freePoisson_def (r : ℝ≥0) (c : ℝ) :
    freePoisson r c = (marchenkoPastur r⁻¹).map fun x ↦ r * c * x :=
  (rfl)

/-- Every free Poisson law is a probability measure. -/
instance isProbabilityMeasure_freePoisson (r : ℝ≥0) (c : ℝ) :
    IsProbabilityMeasure (freePoisson r c) := by
  rw [freePoisson_def]
  infer_instance

/-- The free Poisson law of rate `0` is the point mass at `0`. -/
@[simp]
theorem freePoisson_zero_left (c : ℝ) : freePoisson 0 c = Measure.dirac 0 := by
  simp [freePoisson_def]

/-- The free Poisson law of jump size `0` is the point mass at `0`. -/
@[simp]
theorem freePoisson_zero_right (r : ℝ≥0) : freePoisson r 0 = Measure.dirac 0 := by
  simp [freePoisson_def, Measure.map_const]

/-- Dilating the free Poisson law of rate `r` and jump size `c` by `d` gives the free Poisson law
of rate `r` and jump size `d * c`. -/
@[simp]
theorem map_const_mul_freePoisson (r : ℝ≥0) (c d : ℝ) :
    (freePoisson r c).map (d * ·) = freePoisson r (d * c) := by
  rw [freePoisson_def, freePoisson_def, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp only [Function.comp_apply]
  ring

/-- For `y ≠ 0`, the Marchenko–Pastur law `MP_y` is the free Poisson law of rate `1 / y` and jump
size `y`. -/
theorem marchenkoPastur_eq_freePoisson {y : ℝ≥0} (hy : y ≠ 0) :
    marchenkoPastur y = freePoisson y⁻¹ y := by
  have hy' : (y : ℝ) ≠ 0 := mod_cast hy
  rw [freePoisson_def, inv_inv, NNReal.coe_inv, inv_mul_cancel₀ hy']
  simp

/-- The weight `(r c) ^ m (1 / r) ^ (m - 1)` of a block of size `m ≥ 1` in the moments of the
dilated Marchenko–Pastur law is the free Poisson cumulant `r c ^ m`. -/
private theorem mul_pow_mul_inv_pow_sub_one (r : ℝ≥0) (c : ℝ) {m : ℕ} (hm : m ≠ 0) :
    ((r : ℝ) * c) ^ m * ((r⁻¹ : ℝ≥0) : ℝ) ^ (m - 1) = r * c ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hr' : (r : ℝ) ≠ 0 := mod_cast hr
  rw [Nat.succ_sub_one, NNReal.coe_inv, mul_pow, pow_succ (r : ℝ), inv_pow]
  field_simp

/-- **Moment–cumulant formula for the free Poisson law.** For a finite set `s` in a linear order,
`∫ x ^ #s dπ_{r, c} = ∑_{π ∈ NC(s)} ∏_{B ∈ π} r c ^ #B`. -/
theorem integral_pow_card_freePoisson_eq_sum_prod {α : Type*} [LinearOrder α] (r : ℝ≥0) (c : ℝ)
    (s : Finset α) :
    ∫ x, x ^ #s ∂freePoisson r c =
      ∑ π : NoncrossingPartition s, ∏ B ∈ π.val.parts, (r : ℝ) * c ^ #B := by
  rw [freePoisson_def, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow (_ * c)]
  rw [integral_const_mul, integral_pow_card_marchenkoPastur_eq_sum_prod, mul_sum]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [← P.val.sum_card_parts, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun B hB ↦
    mul_pow_mul_inv_pow_sub_one r c (P.val.nonempty_of_mem_parts hB).card_ne_zero

/-- **Moments of the free Poisson law.** `∫ x ^ n dπ_{r, c} = c ^ n * ∑_{π ∈ NC(n)} r ^ |π|`,
where `|π|` is the number of blocks of `π`. -/
theorem integral_pow_freePoisson (r : ℝ≥0) (c : ℝ) (n : ℕ) :
    ∫ x, x ^ n ∂freePoisson r c =
      c ^ n * ∑ π : NoncrossingPartition (univ : Finset (Fin n)), (r : ℝ) ^ #π.val.parts := by
  have h := integral_pow_card_freePoisson_eq_sum_prod r c (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, P.val.sum_card_parts, card_univ,
    Fintype.card_fin, mul_comm]

/-- The free Poisson law of rate `r` and jump size `c` is concentrated on the interval between
`0` and `c (1 + √r) ^ 2`. -/
theorem ae_mem_uIcc_freePoisson (r : ℝ≥0) (c : ℝ) :
    ∀ᵐ x ∂freePoisson r c, x ∈ Set.uIcc 0 (c * (1 + √r) ^ 2) := by
  rw [freePoisson_def]
  refine (ae_map_iff (by fun_prop) measurableSet_uIcc).2 ?_
  filter_upwards [ae_mem_Icc_zero_marchenkoPastur r⁻¹] with x hx
  -- `t = r x` lies in `[0, (1 + √r) ^ 2]`, and `r c x = c t`.
  have ht : (r : ℝ) * x ∈ Set.Icc 0 ((1 + √r) ^ 2) := by
    refine ⟨mul_nonneg r.coe_nonneg hx.1, ?_⟩
    rcases eq_or_ne r 0 with rfl | hr
    · simp only [NNReal.coe_zero, zero_mul]
      positivity
    have hs : √(r : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hx2 := hx.2
    rw [NNReal.coe_inv, Real.sqrt_inv] at hx2
    calc (r : ℝ) * x ≤ √r ^ 2 * (1 + (√r)⁻¹) ^ 2 := by
          rw [Real.sq_sqrt r.coe_nonneg]
          exact mul_le_mul_of_nonneg_left hx2 r.coe_nonneg
      _ = (1 + √r) ^ 2 := by
          field_simp [hs]
          ring
  have hmul : (r : ℝ) * c * x = c * (r * x) := by ring
  rw [hmul]
  rcases le_total 0 c with hc | hc
  · exact Set.mem_uIcc.2 (Or.inl ⟨mul_nonneg hc ht.1, mul_le_mul_of_nonneg_left ht.2 hc⟩)
  · exact Set.mem_uIcc.2
      (Or.inr ⟨mul_le_mul_of_nonpos_left ht.2 hc, mul_nonpos_of_nonpos_of_nonneg hc ht.1⟩)

/-- The free Poisson law of rate `r` and jump size `c` vanishes off the interval between `0` and
`c (1 + √r) ^ 2`. -/
theorem freePoisson_compl_uIcc (r : ℝ≥0) (c : ℝ) :
    freePoisson r c (Set.uIcc 0 (c * (1 + √r) ^ 2))ᶜ = 0 := by
  simpa only [Set.ofPred_mem_eq] using mem_ae_iff.1 (ae_mem_uIcc_freePoisson r c)

/-- The support of the free Poisson law of rate `r` and jump size `c` lies between `0` and
`c (1 + √r) ^ 2`. -/
theorem support_freePoisson_subset_uIcc (r : ℝ≥0) (c : ℝ) :
    (freePoisson r c).support ⊆ Set.uIcc 0 (c * (1 + √r) ^ 2) :=
  Measure.support_subset_of_isClosed isClosed_uIcc (ae_mem_uIcc_freePoisson r c)

/-- Free Poisson laws are compactly supported. -/
theorem isCompact_support_freePoisson (r : ℝ≥0) (c : ℝ) : IsCompact (freePoisson r c).support :=
  isCompact_uIcc.of_isClosed_subset Measure.isClosed_support
    (support_freePoisson_subset_uIcc r c)

/-- The upper edge of the free Poisson law: `r (1 + √(1 / r)) ^ 2 = (1 + √r) ^ 2` for `r > 0`. -/
private theorem mul_one_add_sqrt_inv_sq {r : ℝ≥0} (hr : 0 < r) :
    (r : ℝ) * (1 + √((r⁻¹ : ℝ≥0) : ℝ)) ^ 2 = (1 + √r) ^ 2 := by
  have hs : √(r : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [NNReal.coe_inv, Real.sqrt_inv]
  nth_rewrite 1 [← Real.sq_sqrt r.coe_nonneg]
  field_simp [hs]
  ring

/-- The lower edge of the free Poisson law: `r (1 - √(1 / r)) ^ 2 = (1 - √r) ^ 2` for `r > 0`. -/
private theorem mul_one_sub_sqrt_inv_sq {r : ℝ≥0} (hr : 0 < r) :
    (r : ℝ) * (1 - √((r⁻¹ : ℝ≥0) : ℝ)) ^ 2 = (1 - √r) ^ 2 := by
  have hs : √(r : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [NNReal.coe_inv, Real.sqrt_inv]
  nth_rewrite 1 [← Real.sq_sqrt r.coe_nonneg]
  field_simp [hs]
  ring

/-- **Density of the free Poisson law.** For `r > 0`, with `a = (1 - √r)²` and `b = (1 + √r)²`,
the free Poisson law of rate `r` and jump size `1` has an atom of mass `(1 - r)₊` at `0` and the
density `√((b - t)(t - a)) / (2π t)` on `(a, b)`. The real square root makes the density zero
outside `(a, b)`. -/
theorem freePoisson_one_eq_withDensity {r : ℝ≥0} (hr : 0 < r) :
    freePoisson r 1 = ENNReal.ofReal (1 - r) • Measure.dirac 0 +
      volume.withDensity fun t ↦ ENNReal.ofReal
        (√(((1 + √r) ^ 2 - t) * (t - (1 - √r) ^ 2)) / (2 * Real.pi * t)) := by
  have hr' : (0 : ℝ) < r := hr
  have hb := mul_one_add_sqrt_inv_sq hr
  have ha := mul_one_sub_sqrt_inv_sq hr
  have hf : Differentiable ℝ fun x : ℝ ↦ (r : ℝ) * x := differentiable_id.const_mul _
  have hbij : Function.Bijective fun x : ℝ ↦ (r : ℝ) * x :=
    ⟨fun _ _ h ↦ mul_left_cancel₀ hr'.ne' h, fun y ↦ ⟨(r : ℝ)⁻¹ * y, by field_simp⟩⟩
  have hfd (x : ℝ) : (fderiv ℝ (fun x : ℝ ↦ (r : ℝ) * x) x).det = r := by
    simp
  rw [freePoisson_def, mul_one, marchenkoPastur_eq_withDensity (inv_pos.2 hr),
    Measure.map_add _ _ hf.continuous.measurable,
    Measure.map_smul _ hf.continuous.measurable.aemeasurable,
    Measure.map_dirac' hf.continuous.measurable, mul_zero]
  congr 2
  · rw [NNReal.coe_inv]
    field_simp
  -- Push the Marchenko–Pastur density of ratio `1 / r` forward along the dilation `t ↦ r t`.
  refine hf.map_withDensity_eq_withDensity volume hbij fun x ↦ ?_
  rw [hfd, abs_of_pos hr', ← ENNReal.ofReal_mul hr'.le]
  congr 1
  -- The square roots scale by `r`, since `r b_{1/r} = b` and `r a_{1/r} = a`.
  have hq : ((1 + √r) ^ 2 - r * x) * (r * x - (1 - √r) ^ 2) =
      (r : ℝ) ^ 2 * (((1 + √((r⁻¹ : ℝ≥0) : ℝ)) ^ 2 - x) *
        (x - (1 - √((r⁻¹ : ℝ≥0) : ℝ)) ^ 2)) := by
    rw [← hb, ← ha]
    ring
  rw [hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr'.le, NNReal.coe_inv]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  field_simp

/-- **Support of the free Poisson law.** For `r > 0`, the support of the free Poisson law of rate
`r` and jump size `1` is `[(1 - √r)², (1 + √r)²]` for `1 ≤ r`, and `{0} ∪ [(1 - √r)², (1 + √r)²]`
for `r < 1`, when the law has an atom at `0`. -/
theorem support_freePoisson_one {r : ℝ≥0} (hr : 0 < r) :
    (freePoisson r 1).support =
      if 1 ≤ r then Set.Icc ((1 - √r) ^ 2) ((1 + √r) ^ 2)
      else insert 0 (Set.Icc ((1 - √r) ^ 2) ((1 + √r) ^ 2)) := by
  have hr' : (0 : ℝ) < r := hr
  have hb := mul_one_add_sqrt_inv_sq hr
  have ha := mul_one_sub_sqrt_inv_sq hr
  -- The dilation `t ↦ r t` is a homeomorphism, so it carries the support of `MP_{1/r}`.
  have himage : ((r : ℝ) * ·) '' Set.Icc ((1 - √((r⁻¹ : ℝ≥0) : ℝ)) ^ 2)
      ((1 + √((r⁻¹ : ℝ≥0) : ℝ)) ^ 2) = Set.Icc ((1 - √r) ^ 2) ((1 + √r) ^ 2) := by
    rw [Set.image_mul_left_Icc' hr', ha, hb]
  rw [freePoisson_def, mul_one, ← Homeomorph.coe_mulLeft₀ (r : ℝ) hr'.ne',
    Measure.support_map_homeomorph, Homeomorph.coe_mulLeft₀, support_marchenkoPastur]
  split_ifs with h₁ h₂ h₂
  · exact himage
  · exact absurd ((inv_le_one₀ hr).1 h₁) h₂
  · exact absurd ((inv_le_one₀ hr).2 h₂) h₁
  · rw [Set.image_insert_eq, himage, mul_zero]

/-- **The square of a semicircular variable is free Poisson.** The pushforward of the centred
semicircle law of variance `v` under `x ↦ x ^ 2` is the free Poisson law of rate `1` and jump
size `v`: both have the moments `v ^ n * catalan n`. -/
theorem map_sq_semicircleReal_zero (v : ℝ≥0) :
    (semicircleReal 0 v).map (· ^ 2) = freePoisson 1 v := by
  have hv : (2 * √(v : ℝ)) ^ 2 = v * (1 + √((1 : ℝ≥0) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt v.coe_nonneg, NNReal.coe_one, Real.sqrt_one]
    ring
  -- Both laws are carried by `[0, 4 v]` and have the moments `v ^ n * catalan n`.
  have hsq : ∀ᵐ x ∂(semicircleReal 0 v).map (· ^ 2),
      x ∈ Set.uIcc 0 ((v : ℝ) * (1 + √((1 : ℝ≥0) : ℝ)) ^ 2) := by
    refine (ae_map_iff (by fun_prop) measurableSet_uIcc).2 ?_
    filter_upwards [ae_mem_Icc_semicircleReal 0 v] with x ⟨h1, h2⟩
    exact Set.mem_uIcc.2 (Or.inl ⟨sq_nonneg x, hv ▸ sq_le_sq' (by linarith) (by linarith)⟩)
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_uIcc (ae_iff.1 hsq)
    (freePoisson_compl_uIcc 1 v) fun n ↦ ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_pow_freePoisson]
  simp_rw [← pow_mul]
  rw [integral_pow_two_mul_semicircleReal_zero]
  simp [NoncrossingPartition.card_fin_eq_catalan]

end TauCeti.Probability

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

end MeasureTheory.Measure

namespace TauCeti.Probability

/-- The mean of the free Poisson law of rate `r` and jump size `c` is `r * c`. -/
theorem integral_id_freePoisson (r : ℝ≥0) (c : ℝ) : ∫ x, x ∂freePoisson r c = r * c := by
  rw [← Measure.freeCumulant_one, Measure.freeCumulant_freePoisson r c one_ne_zero, pow_one]

end TauCeti.Probability
