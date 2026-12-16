/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Affine

/-!
# The free Poisson law

For a rate `r ≥ 0` and a jump size `c ∈ ℝ`, the *free Poisson law* `π_{r, c}` is the compactly
supported probability measure on `ℝ` whose free cumulants are `κ_n = r * c ^ n` for every
`n ≥ 1` (`MeasureTheory.Measure.freeCumulant_freePoisson`).

The Marchenko–Pastur law `MP_y` has the free cumulants `κ_n = y ^ (n - 1)`, so the free Poisson
law of rate `r > 0` and jump `1` is the dilation of `MP_{1/r}` by `r`, and the general jump `c` is
a further dilation by `c`. We define `freePoisson r c` as the pushforward of `MP_{1/r}` under
`x ↦ r c x`; at `r = 0` this is `δ₀`, since `MP_0 = δ₁`. For `r > 0` and `c = 1`, with
`a = (1 - √r)²` and `b = (1 + √r)²`,

`π_{r, 1} = (1 - r)₊ δ₀ + √((b - t)(t - a)) / (2π t) 𝟙_{[a, b]}(t) dt`,

with an integrable singularity at `t = 0` when `r = 1`.

## Main definitions

* `TauCeti.Probability.freePoisson r c`: the free Poisson law of rate `r` and jump size `c`.

## Main results

* `TauCeti.Probability.freePoisson_map_const_mul`: dilating `π_{r, c}` by `d` gives `π_{r, d c}`.
* `TauCeti.Probability.marchenkoPastur_eq_freePoisson`: `MP_y = π_{1/y, y}` for `y ≠ 0`.
* `TauCeti.Probability.integral_id_freePoisson`: the mean of `π_{r, c}` is `r c`.
* `TauCeti.Probability.freePoisson_one_eq_withDensity`: the atom and the density of `π_{r, 1}`.
* `TauCeti.Probability.support_freePoisson_one`: the support of `π_{r, 1}`.
* `TauCeti.Probability.support_freePoisson`, `TauCeti.Probability.support_freePoisson_of_pos`:
  the support of `π_{r, c}` is the image of the support of `MP_{1/r}` under `x ↦ r c x`; for
  `r > 0` it is the image under `x ↦ c x` of the support of `π_{r, 1}`.
* `TauCeti.Probability.isCompact_support_freePoisson`: free Poisson laws are compactly supported.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 12, for free
  Poisson laws.
-/

public section

noncomputable section

open MeasureTheory NNReal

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
theorem freePoisson_map_const_mul (r : ℝ≥0) (c d : ℝ) :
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

/-- The mean of the free Poisson law of rate `r` and jump size `c` is `r * c`. -/
theorem integral_id_freePoisson (r : ℝ≥0) (c : ℝ) : ∫ x, x ∂freePoisson r c = r * c := by
  rw [freePoisson_def, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_marchenkoPastur, mul_one]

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
    have hx2 := hx.2
    rw [NNReal.coe_inv] at hx2
    exact (mul_le_mul_of_nonneg_left hx2 r.coe_nonneg).trans_eq
      (Real.mul_one_add_sqrt_inv_sq (by positivity))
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

/-- **Density of the free Poisson law.** With `a = (1 - √r)²` and `b = (1 + √r)²`, the free
Poisson law of rate `r` and jump size `1` has an atom of mass `(1 - r)₊` at `0` and the density
`√((b - t)(t - a)) / (2π t)` on `(a, b)`. The real square root makes the density zero outside
`(a, b)`, so for `r = 0` the density vanishes and the law is `δ₀`. -/
theorem freePoisson_one_eq_withDensity (r : ℝ≥0) :
    freePoisson r 1 = ENNReal.ofReal (1 - r) • Measure.dirac 0 +
      volume.withDensity fun t ↦ ENNReal.ofReal
        (√(((1 + √r) ^ 2 - t) * (t - (1 - √r) ^ 2)) / (2 * Real.pi * t)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · -- At rate `0` the radicand `-(1 - t) ²` is nonpositive, so the density vanishes.
    have h0 (t : ℝ) : √((1 - t) * (t - 1)) = 0 :=
      Real.sqrt_eq_zero'.2 (by nlinarith [sq_nonneg (t - 1)])
    simp [h0]
  have hr : 0 < r := pos_iff_ne_zero.2 hr0
  have hr' : (0 : ℝ) < r := hr
  have hb := Real.mul_one_add_sqrt_inv_sq hr'
  have ha := Real.mul_one_sub_sqrt_inv_sq hr'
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
      (r : ℝ) ^ 2 * (((1 + √(r : ℝ)⁻¹) ^ 2 - x) * (x - (1 - √(r : ℝ)⁻¹) ^ 2)) := by
    rw [← hb, ← ha]
    ring
  rw [NNReal.coe_inv, hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr'.le]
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
  have hb := Real.mul_one_add_sqrt_inv_sq hr'
  have ha := Real.mul_one_sub_sqrt_inv_sq hr'
  -- The dilation `t ↦ r t` is a homeomorphism, so it carries the support of `MP_{1/r}`.
  have himage : ((r : ℝ) * ·) '' Set.Icc ((1 - √((r⁻¹ : ℝ≥0) : ℝ)) ^ 2)
      ((1 + √((r⁻¹ : ℝ≥0) : ℝ)) ^ 2) = Set.Icc ((1 - √r) ^ 2) ((1 + √r) ^ 2) := by
    rw [Set.image_mul_left_Icc' hr', NNReal.coe_inv, ha, hb]
  rw [freePoisson_def, mul_one, ← Homeomorph.coe_mulLeft₀ (r : ℝ) hr'.ne',
    Measure.support_map_homeomorph, Homeomorph.coe_mulLeft₀, support_marchenkoPastur]
  split_ifs with h₁ h₂ h₂
  · exact himage
  · exact absurd ((inv_le_one₀ hr).1 h₁) h₂
  · exact absurd ((inv_le_one₀ hr).2 h₂) h₁
  · rw [Set.image_insert_eq, himage, mul_zero]

/-- The topological support of the free Poisson law `π_{r, c}` is the image of the support of
`MP_{1/r}` under `x ↦ r c x`. This holds for every jump size, negative or zero, and for the rate
`0`, where both sides are `{0}`. -/
theorem support_freePoisson (r : ℝ≥0) (c : ℝ) :
    (freePoisson r c).support = (fun x ↦ r * c * x) '' (marchenkoPastur r⁻¹).support := by
  rw [freePoisson_def]
  simpa only [zero_add] using
    support_map_affine (μ := marchenkoPastur r⁻¹) (a := 0) (b := (r : ℝ) * c)

/-- **Support of the free Poisson law with a general jump.** For a positive rate `r`, the support
of the free Poisson law `π_{r, c}` is the image under `x ↦ c x` of `[(1 - √r)², (1 + √r)²]`,
together with the atom `0` when `r < 1`. -/
theorem support_freePoisson_of_pos {r : ℝ≥0} (hr : 0 < r) (c : ℝ) :
    (freePoisson r c).support = (c * ·) ''
      if 1 ≤ r then Set.Icc ((1 - √r) ^ 2) ((1 + √r) ^ 2)
      else insert 0 (Set.Icc ((1 - √r) ^ 2) ((1 + √r) ^ 2)) := by
  have hcomp : (fun x ↦ (r : ℝ) * c * x) = (c * ·) ∘ fun x ↦ (r : ℝ) * 1 * x := by
    funext x
    simp only [Function.comp_apply]
    ring
  rw [← support_freePoisson_one hr, support_freePoisson, support_freePoisson, hcomp,
    Set.image_comp]

end TauCeti.Probability
