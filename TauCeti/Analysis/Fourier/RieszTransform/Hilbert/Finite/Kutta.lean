/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Finite.Basic
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Annular.AlmostEverywhere
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.DoubleTruncation
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Moment
import TauCeti.Analysis.Normed.Module.UMD.Hilbert.Basic
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison

/-!
# The airfoil solution and its Kutta form

The airfoil equation `𝒯 f = g` on `(-1, 1)`, with the finite Hilbert transform `𝒯`, has the
solution formula

`C / √(1 - x²) - 𝒯 [√(1 - y²) g] (x) / √(1 - x²)`

with a free constant `C`. The Kutta form of the solution moves the square root singularity of the
second term to the end `x = 1`:

`C / √(1 - x²) - √((1 + x) / (1 - x)) 𝒯 [√((1 - y) / (1 + y)) g] (x)`.

Both formulas give the same family of functions: the airfoil solution with constant `C` is the
Kutta form with constant `C + π⁻¹ ∫_{-1}^{1} √((1 - y) / (1 + y)) g(y) dy`. With
`h(y) = √((1 - y) / (1 + y)) g(y)` this is the moment rule
`𝒯 [(1 + y) h] (x) = (1 + x) 𝒯 h (x) - π⁻¹ ∫_{-1}^{1} h`, divided by `√(1 - x²)`. It holds at every
point where the principal value `𝒯 h (x)` exists, which for `g ∈ L^q (-1, 1)`, `q > 2`, is almost
every point, since `h` is then in `Lʳ (-1, 1)` for some `r > 1`.

That the formulas solve the airfoil equation is not proved here.

## Main definitions and results

* `TauCeti.airfoilSolution`, `TauCeti.kuttaSolution`: the two formulas.
* `TauCeti.airfoilSolution_eq_kuttaSolution`: the relation at a point where the principal value
  exists.
* `TauCeti.airfoilSolution_ae_eq_kuttaSolution`: the relation almost everywhere, for `g ∈ L^q`,
  `q > 2`.

The definition of `airfoilSolution` is that of `SFIT/Stieltjes/Basic/FiniteHilbert.lean` of
B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>). The proofs are written for the
Tau Ceti API with AI assistance (Claude).

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (11.63), p. 531,
  and (11.91)–(11.94), pp. 535–536.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

/-- **The airfoil solution** `C / √(1 - x²) - 𝒯 [√(1 - y²) g] (x) / √(1 - x²)`, for `x` in
`(-1, 1)`. Outside this interval the square root vanishes and the value is `0`. -/
def airfoilSolution (C : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  C / √(1 - x ^ 2) - finiteHilbertTransform (fun y ↦ √(1 - y ^ 2) * g y) x / √(1 - x ^ 2)

/-- The defining formula of the airfoil solution. -/
theorem airfoilSolution_def (C : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    airfoilSolution C g x =
      C / √(1 - x ^ 2) - finiteHilbertTransform (fun y ↦ √(1 - y ^ 2) * g y) x / √(1 - x ^ 2) :=
  (rfl)

/-- **The Kutta form** `C / √(1 - x²) - √((1 + x) / (1 - x)) 𝒯 [√((1 - y) / (1 + y)) g] (x)`, for
`x` in `(-1, 1)`. Outside this interval both square roots vanish and the value is `0`. -/
def kuttaSolution (C : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  C / √(1 - x ^ 2) -
    √((1 + x) / (1 - x)) * finiteHilbertTransform (fun y ↦ √((1 - y) / (1 + y)) * g y) x

/-- The defining formula of the Kutta form. -/
theorem kuttaSolution_def (C : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    kuttaSolution C g x = C / √(1 - x ^ 2) -
      √((1 + x) / (1 - x)) * finiteHilbertTransform (fun y ↦ √((1 - y) / (1 + y)) * g y) x :=
  (rfl)

/-- `(1 + y) √((1 - y) / (1 + y)) = √(1 - y²)`. For `y ≤ -1` both sides vanish. -/
private theorem one_add_mul_sqrt_div (y : ℝ) :
    (1 + y) * √((1 - y) / (1 + y)) = √(1 - y ^ 2) := by
  rcases le_or_gt y (-1) with hy | hy
  · rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)),
      Real.sqrt_eq_zero_of_nonpos (by nlinarith), mul_zero]
  have h : 0 < 1 + y := by linarith
  rw [← Real.sqrt_sq h.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]
  congr 1
  field_simp
  ring

/-- `√((1 + x) / (1 - x)) = (1 + x) / √(1 - x²)`. For `x` outside `(-1, 1)` both sides vanish. -/
private theorem sqrt_div_eq_div_sqrt (x : ℝ) :
    √((1 + x) / (1 - x)) = (1 + x) / √(1 - x ^ 2) := by
  have h := one_add_mul_sqrt_div (-x)
  rw [neg_sq, sub_neg_eq_add, ← sub_eq_add_neg] at h
  rcases le_or_gt (1 - x ^ 2) 0 with h0 | h0
  · rw [Real.sqrt_eq_zero_of_nonpos h0, div_zero]
    refine Real.sqrt_eq_zero_of_nonpos (div_nonpos_iff.2 ?_)
    rcases le_total x 0 with hx | hx
    · exact .inr ⟨by nlinarith, by linarith⟩
    · exact .inl ⟨by linarith, by nlinarith⟩
  · have h1 : 0 < 1 - x := by nlinarith
    have h2 : 0 < 1 + x := by nlinarith
    rw [eq_div_iff (Real.sqrt_pos.2 h0).ne', ← h, mul_left_comm,
      Real.mul_self_sqrt (by positivity)]
    field_simp

/-- **The Kutta form at a point.** Let `h(y) = √((1 - y) / (1 + y)) g(y)` be integrable on
`(-1, 1)`, and let the principal value of the Hilbert transform of its restriction to `(-1, 1)`
exist at `x`. Then the airfoil solution with constant `C` is at `x` the Kutta form with
constant `C + π⁻¹ ∫_{-1}^{1} h`. -/
theorem airfoilSolution_eq_kuttaSolution {g : ℝ → ℝ} {x L : ℝ}
    (hg : IntegrableOn (fun y ↦ √((1 - y) / (1 + y)) * g y) (Ioo (-1) 1))
    (hL : HasHilbertTransformAt
      ((Ioo (-1 : ℝ) 1).indicator fun y ↦ √((1 - y) / (1 + y)) * g y) L x) (C : ℝ) :
    airfoilSolution C g x =
      kuttaSolution (C + Real.pi⁻¹ * ∫ y in Ioo (-1 : ℝ) 1, √((1 - y) / (1 + y)) * g y) g x := by
  have hi := (integrable_indicator_iff measurableSet_Ioo).2 hg
  have key := hL.smul_of_sub_eq (p := fun y ↦ 1 + y) (q := fun _ ↦ 1) (fun y ↦ by ring)
    (hi.eventually_integrableOn_inv_sub_smul x) (by simpa only [one_smul] using hi)
  have hfun : (fun y ↦ (1 + y) • (Ioo (-1 : ℝ) 1).indicator
      (fun y ↦ √((1 - y) / (1 + y)) * g y) y) =
      (Ioo (-1 : ℝ) 1).indicator fun y ↦ √(1 - y ^ 2) * g y := by
    ext y
    by_cases hy : y ∈ Ioo (-1 : ℝ) 1
    · simp only [indicator_of_mem hy, smul_eq_mul, ← mul_assoc, one_add_mul_sqrt_div]
    · simp only [indicator_of_notMem hy, smul_zero]
  rw [hfun] at key
  simp only [smul_eq_mul, one_mul, integral_indicator measurableSet_Ioo] at key
  rw [airfoilSolution_def, kuttaSolution_def, finiteHilbertTransform_def,
    finiteHilbertTransform_def, key.hilbertTransform_eq, hL.hilbertTransform_eq,
    sqrt_div_eq_div_sqrt]
  ring

/-- A real function in `Lᵖ`, `1 < p < ∞`, has a principal value of the Hilbert transform almost
everywhere. -/
private theorem ae_exists_hasHilbertTransformAt {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞)
    (hf : MemLp f p) : ∀ᵐ x, ∃ L, HasHilbertTransformAt f L x := by
  obtain ⟨B, hB⟩ := UMD.exists_cubeBound_hilbert (𝕜 := ℝ) (E := ℝ) hp hp'
  obtain ⟨T, -, -, -, hT⟩ := exists_memLp_tendsto_eLpNorm_ae_tendsto_integral_hilbertKernel hp hp'
    (hB.randomBound hp.le hp' false) (hB.randomBound hp.le hp' true) hf
  filter_upwards [hT] with x hx
  exact ⟨T x, (hasHilbertTransformAt_iff_tendsto_integral_hilbertKernel
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      integrableOn_inv_sub_smul_of_memLp hp.le hp' hf x hε)).2 hx⟩

/-- The weight `√((1 - y) / (1 + y))` is in `Lˢ (-1, 1)` for `s < 2`. -/
private theorem memLp_sqrt_div {s : ℝ} (hs2 : s < 2) :
    MemLp (fun y : ℝ ↦ √((1 - y) / (1 + y))) (ENNReal.ofReal s)
      (volume.restrict (Ioo (-1) 1)) := by
  have hmeas : Measurable fun y : ℝ ↦ √((1 - y) / (1 + y)) := by fun_prop
  rcases le_or_gt s 0 with hs | hs
  · rw [ENNReal.ofReal_of_nonpos hs]
    exact memLp_zero_iff.2 ⟨hmeas.aestronglyMeasurable, measure_lt_top _ _⟩
  rw [← integrable_norm_rpow_iff hmeas.aestronglyMeasurable (ENNReal.ofReal_pos.2 hs).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs.le]
  have h1 : IntervalIntegrable (fun y : ℝ ↦ (1 + y) ^ (-(s / 2))) volume (-1) 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2)
      (r := -(s / 2)) (by linarith)).comp_add_left 1
    norm_num at h ⊢
    exact h
  have h2 := (((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 h1).const_mul
    ((2 : ℝ) ^ (s / 2)))
  refine h2.mono' (hmeas.norm.pow_const s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hy2 : 0 < 1 + y := by linarith [hy.1]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), one_div_mul_eq_div, Real.div_rpow hy1.le hy2.le,
    Real.rpow_neg hy2.le, div_eq_mul_inv]
  gcongr
  linarith [hy.1]

/-- For `g ∈ L^q (-1, 1)`, `q > 2`, the function `√((1 - y) / (1 + y)) g(y)` is in `Lʳ (-1, 1)` for
some `1 < r < ∞`. -/
private theorem exists_memLp_sqrt_div_mul {q : ℝ≥0∞} (hq : 2 < q) {g : ℝ → ℝ}
    (hg : MemLp g q (volume.restrict (Ioo (-1) 1))) :
    ∃ r : ℝ≥0∞, 1 < r ∧ r ≠ ∞ ∧
      MemLp (fun y ↦ √((1 - y) / (1 + y)) * g y) r (volume.restrict (Ioo (-1) 1)) := by
  -- The interval has finite measure, so `q` may be decreased to a finite exponent.
  obtain ⟨t, ht2, htq⟩ : ∃ t : ℝ, 2 < t ∧ ENNReal.ofReal t ≤ q := by
    obtain ⟨u, hu2, huq⟩ := exists_between hq
    have hu : u ≠ ∞ := huq.ne_top
    refine ⟨u.toReal, ?_, by rw [ENNReal.ofReal_toReal hu]; exact huq.le⟩
    simpa using ENNReal.toReal_strict_mono hu hu2
  have hgt := hg.mono_exponent htq
  -- Hölder's inequality with `1 / s = 3 / 4 - 1 / (2 t)` and `1 / r = 3 / 4 + 1 / (2 t)`.
  have hs : 0 < 3 * t - 2 := by linarith
  have hr : 0 < 3 * t + 2 := by linarith
  have ht : 0 < t := by linarith
  have hw := memLp_sqrt_div (s := 4 * t / (3 * t - 2))
    (by rw [div_lt_iff₀ hs]; linarith)
  have : ENNReal.HolderTriple (ENNReal.ofReal (4 * t / (3 * t - 2))) (ENNReal.ofReal t)
      (ENNReal.ofReal (4 * t / (3 * t + 2))) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos ht,
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    congr 1
    field_simp
    ring
  have hmul := hgt.mul (r := ENNReal.ofReal (4 * t / (3 * t + 2))) hw
  rw [mul_comm g] at hmul
  refine ⟨ENNReal.ofReal (4 * t / (3 * t + 2)), ?_, ENNReal.ofReal_ne_top, hmul⟩
  rw [ENNReal.one_lt_ofReal, one_lt_div hr]
  linarith

/-- **The Kutta form describes the same family.** For `g ∈ L^q (-1, 1)`, `q > 2`, the airfoil
solution with constant `C` is almost everywhere on `(-1, 1)` the Kutta form with constant
`C + π⁻¹ ∫_{-1}^{1} √((1 - y) / (1 + y)) g(y) dy`. -/
theorem airfoilSolution_ae_eq_kuttaSolution {q : ℝ≥0∞} (hq : 2 < q) {g : ℝ → ℝ}
    (hg : MemLp g q (volume.restrict (Ioo (-1) 1))) (C : ℝ) :
    airfoilSolution C g =ᵐ[volume.restrict (Ioo (-1) 1)]
      kuttaSolution (C + Real.pi⁻¹ * ∫ y in Ioo (-1 : ℝ) 1, √((1 - y) / (1 + y)) * g y) g := by
  obtain ⟨r, hr1, hr, hh⟩ := exists_memLp_sqrt_div_mul hq hg
  have hae := ae_exists_hasHilbertTransformAt hr1 hr
    ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hh)
  filter_upwards [ae_restrict_of_ae hae] with x ⟨L, hL⟩
  exact airfoilSolution_eq_kuttaSolution (hh.integrable hr1.le) hL C

end TauCeti
