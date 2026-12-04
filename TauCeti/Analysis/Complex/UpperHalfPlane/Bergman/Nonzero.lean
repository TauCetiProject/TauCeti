/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Bergman
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Distribution.SchwartzSpace.SingularWeight

/-!
# Nonvanishing of the weighted Bergman spaces of the upper half-plane

For `α > -1` the weighted Bergman space of the upper half-plane for the measure `y ^ α dx dy`
(`TauCeti.upperHalfPlaneWeightedMeasure α`), with values in any nontrivial complex normed space,
is nonzero: for every natural number `m` with `α + 2 < 2 m`, the function `z ↦ (z + i) ^ (-m)`,
holomorphic on the upper half-plane, is square integrable for `y ^ α dx dy`.

With `z = x + i y` and `b = y + 1 ≥ 1` one has `|z + i| ^ 2 = x ^ 2 + b ^ 2`, and for `0 ≤ r ≤ 2 m`

`(x ^ 2 + b ^ 2) ^ (-m) ≤ (1 + x ^ 2) ^ (-r / 2) · b ^ (-(2 m - r))`,

a product of a function of `x` and a function of `y`. Taking `r = (2 m - α) / 2`, the first factor
is integrable on `ℝ` because `r > 1`, and `y ^ α (1 + y) ^ (-(2 m - r))` is integrable on `(0, ∞)`
because `α > -1` and `2 m - r = (2 m + α) / 2 > α + 1`.

For the holomorphic discrete series of `SL(2, ℝ)` of weight `n` on `y ^ (n - 2) dx dy`, this gives
the nonvanishing of the representation space for `n ≥ 2`
(`TauCeti.weightedBergmanSpace_upperHalfPlaneWeightedMeasure_natCast_sub_two_ne_bot`); there
`(z + i) ^ (-n)` is square integrable by
`TauCeti.memLp_add_I_pow_inv_upperHalfPlaneWeightedMeasure` with `m = n`.

## Main results

* `TauCeti.enorm_add_I_pow_inv_sq`: `‖(z + i) ^ (-m)‖ₑ ^ 2 = (x ^ 2 + (y + 1) ^ 2) ^ (-m)`.
* `TauCeti.memLp_add_I_pow_inv_upperHalfPlaneWeightedMeasure`: `(z + i) ^ (-m)` lies in
  `L²(y ^ α dx dy)` when `-1 < α` and `α + 2 < 2 m`.
* `TauCeti.weightedBergmanSpace_upperHalfPlaneWeightedMeasure_ne_bot`: the weighted Bergman space
  of `y ^ α dx dy` is nonzero for `α > -1`.
* `TauCeti.weightedBergmanSpace_upperHalfPlaneWeightedMeasure_natCast_sub_two_ne_bot`: the space
  `A²_n` of `y ^ (n - 2) dx dy` is nonzero for `n ≥ 2`.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (the holomorphic discrete series of `PSL₂(ℝ)` on weighted Bergman spaces).
-/

public noncomputable section

open MeasureTheory Set Complex
open scoped ENNReal

namespace TauCeti

/-- The product bound `(x ^ 2 + b ^ 2) ^ (-m) ≤ (1 + x ^ 2) ^ (-r / 2) · b ^ (-(2 m - r))` for
`b ≥ 1` and `0 ≤ r ≤ 2 m`. -/
private theorem sq_add_sq_pow_inv_le {x b r : ℝ} {m : ℕ} (hb : 1 ≤ b) (hr0 : 0 ≤ r)
    (hrm : r ≤ 2 * m) :
    ((x ^ 2 + b ^ 2) ^ m)⁻¹ ≤ (1 + x ^ 2) ^ (-r / 2) * b ^ (-(2 * m - r)) := by
  have hb0 : 0 < b := one_pos.trans_le hb
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have hb2 : 0 < b ^ 2 := by positivity
  have hle1 : 1 + x ^ 2 ≤ x ^ 2 + b ^ 2 := by nlinarith
  have hle2 : b ^ 2 ≤ x ^ 2 + b ^ 2 := by nlinarith
  have hsplit : ((x ^ 2 + b ^ 2) ^ m)⁻¹ =
      (x ^ 2 + b ^ 2) ^ (-r / 2) * (x ^ 2 + b ^ 2) ^ (-((m : ℝ) - r / 2)) := by
    rw [← Real.rpow_add (h1.trans_le hle1), ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
    ring_nf
  have hb' : b ^ (-(2 * m - r)) = (b ^ 2) ^ (-((m : ℝ) - r / 2)) := by
    rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb0.le]
    ring_nf
  rw [hsplit, hb']
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos h1 hle1 (by linarith))
    (Real.rpow_le_rpow_of_nonpos hb2 hle2 (by linarith)) (by positivity) (by positivity)

/-- The integrand `‖(z + i) ^ (-m)‖ ^ 2 = (x ^ 2 + (y + 1) ^ 2) ^ (-m)`, for `z = x + i y`, as an
extended nonnegative real. -/
theorem enorm_add_I_pow_inv_sq (z : ℂ) (m : ℕ) :
    ‖((z + I) ^ m)⁻¹‖ₑ ^ 2 = ENNReal.ofReal ((z.re ^ 2 + (z.im + 1) ^ 2) ^ m)⁻¹ := by
  have hsq : ‖z + I‖ ^ 2 = z.re ^ 2 + (z.im + 1) ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp [sq]
  have hnorm : ‖((z + I) ^ m)⁻¹‖ ^ 2 = ((z.re ^ 2 + (z.im + 1) ^ 2) ^ m)⁻¹ := by
    simp only [norm_inv, norm_pow, ← hsq]
    ring
  rw [← hnorm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The function `(z + i) ^ (-m)` is square integrable on the upper half-plane for the measure
`y ^ α dx dy` when `-1 < α` and `α + 2 < 2 m`. -/
theorem memLp_add_I_pow_inv_upperHalfPlaneWeightedMeasure {α : ℝ} (hα : -1 < α) {m : ℕ}
    (hm : α + 2 < 2 * m) :
    MemLp (fun z : ℂ ↦ ((z + I) ^ m)⁻¹) 2 (upperHalfPlaneWeightedMeasure α) := by
  set r : ℝ := (2 * m - α) / 2 with hr_def
  have hr1 : 1 < r := by rw [hr_def]; linarith
  have hrm : r ≤ 2 * m := by rw [hr_def]; linarith
  -- The dominating function on `ℝ × ℝ`, integrable as a product.
  set G : ℝ × ℝ → ℝ := fun p ↦
    (1 + ‖p.1‖ ^ 2) ^ (-r / 2) * (‖p.2‖ ^ α * (1 + ‖p.2‖) ^ (-(2 * m - r))) with hG_def
  have hG : Integrable G (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    refine Integrable.mul_prod (f := fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (-r / 2))
      (g := fun y : ℝ ↦ ‖y‖ ^ α * (1 + ‖y‖) ^ (-(2 * m - r)))
      (integrable_rpow_neg_one_add_norm_sq (by simpa using hr1)) ?_
    exact integrable_norm_rpow_mul_one_add_norm_rpow_neg volume (by simpa using hα)
      (by simp only [Module.finrank_self, Nat.cast_one]; rw [hr_def]; linarith)
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ((z + I) ^ m)⁻¹)
      (upperHalfPlaneWeightedMeasure α) :=
    (by fun_prop : Measurable fun z : ℂ ↦ ((z + I) ^ m)⁻¹).aestronglyMeasurable
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hmeas,
    upperHalfPlaneWeightedMeasure_def, lintegral_weightedAreaMeasure (by fun_prop) (by fun_prop),
    coe_upperHalfPlaneOpens]
  -- Bound the integrand on the upper half-plane by `G (re z, im z)`.
  have hbound : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ENNReal.ofReal (z.im ^ α) * ‖((z + I) ^ m)⁻¹‖ₑ ^ (2 : ℝ≥0∞).toReal ≤
        ENNReal.ofReal (G (measurableEquivRealProd z)) := by
    intro z hz
    have hy : 0 < z.im := hz
    have hle := sq_add_sq_pow_inv_le (x := z.re) (m := m) (by linarith : 1 ≤ z.im + 1)
      (by linarith) hrm
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, enorm_add_I_pow_inv_sq,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hG_def, measurableEquivRealProd_apply, Real.norm_eq_abs, sq_abs,
      abs_of_pos hy, add_comm (1 : ℝ) z.im]
    calc z.im ^ α * ((z.re ^ 2 + (z.im + 1) ^ 2) ^ m)⁻¹
        ≤ z.im ^ α * ((1 + z.re ^ 2) ^ (-r / 2) * (z.im + 1) ^ (-(2 * m - r))) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hy.le _)
      _ = (1 + z.re ^ 2) ^ (-r / 2) * (z.im ^ α * (z.im + 1) ^ (-(2 * m - r))) := by ring
  calc ∫⁻ z in UpperHalfPlane.upperHalfPlaneSet,
        ENNReal.ofReal (z.im ^ α) * ‖((z + I) ^ m)⁻¹‖ₑ ^ (2 : ℝ≥0∞).toReal
      ≤ ∫⁻ z in UpperHalfPlane.upperHalfPlaneSet, ENNReal.ofReal (G (measurableEquivRealProd z)) :=
        setLIntegral_mono' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet hbound
    _ ≤ ∫⁻ z, ENNReal.ofReal (G (measurableEquivRealProd z)) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ p, ENNReal.ofReal (G p) := by
        rw [← volume_preserving_equiv_real_prod.lintegral_comp_emb
          measurableEquivRealProd.measurableEmbedding]
    _ < ∞ := hG.lintegral_lt_top

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]

/-- **The weighted Bergman space of `y ^ α dx dy` on the upper half-plane is nonzero** for
`α > -1` and every nontrivial complex normed space `F` of values, since `(z + i) ^ (-m)` is square
integrable for `m` with `α + 2 < 2 m` (`memLp_add_I_pow_inv_upperHalfPlaneWeightedMeasure`), and
so is `z ↦ (z + i) ^ (-m) • v` for a nonzero `v : F`. -/
theorem weightedBergmanSpace_upperHalfPlaneWeightedMeasure_ne_bot {α : ℝ} (hα : -1 < α) :
    weightedBergmanSpace F upperHalfPlaneOpens (upperHalfPlaneWeightedMeasure α) ≠ ⊥ := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((α + 2) / 2)
  have hm' : α + 2 < 2 * m := by linarith
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ ((z + I) ^ m)⁻¹ • v) upperHalfPlaneOpens := by
    intro z hz
    have hz' : z + I ≠ 0 := add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneOpens.1 hz).le
    exact ((((differentiableAt_id.add_const I).pow m).inv (pow_ne_zero m hz')).smul_const
      v).differentiableWithinAt
  have hmem : MemLp (fun z : ℂ ↦ ((z + I) ^ m)⁻¹ • v) 2 (upperHalfPlaneWeightedMeasure α) :=
    (memLp_add_I_pow_inv_upperHalfPlaneWeightedMeasure hα hm').smul (memLp_top_const v)
  intro hbot
  have hu : WeightedBergmanSpace.of _ hdiff hmem = 0 :=
    Subtype.ext ((Submodule.eq_bot_iff _).1 hbot _ (WeightedBergmanSpace.of _ hdiff hmem).property)
  have hI : I ∈ upperHalfPlaneOpens := mem_upperHalfPlaneOpens.2 (by simp)
  have h := WeightedBergmanSpace.representative_of _ hdiff hmem hI
  rw [hu, WeightedBergmanSpace.representative_zero hI] at h
  have h2 : (I + I) ^ m ≠ 0 := pow_ne_zero m (by simp [← two_mul, I_ne_zero])
  exact smul_ne_zero (inv_ne_zero h2) hv h.symm

/-- **The holomorphic discrete series space `A²_n` is nonzero for `n ≥ 2`**: the weighted Bergman
space of `y ^ (n - 2) dx dy` on the upper half-plane, with values in a nontrivial complex normed
space `F`, is not `⊥`. -/
theorem weightedBergmanSpace_upperHalfPlaneWeightedMeasure_natCast_sub_two_ne_bot {n : ℕ}
    (hn : 2 ≤ n) :
    weightedBergmanSpace F upperHalfPlaneOpens (upperHalfPlaneWeightedMeasure ((n : ℝ) - 2)) ≠
      ⊥ :=
  weightedBergmanSpace_upperHalfPlaneWeightedMeasure_ne_bot F (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)

end TauCeti
