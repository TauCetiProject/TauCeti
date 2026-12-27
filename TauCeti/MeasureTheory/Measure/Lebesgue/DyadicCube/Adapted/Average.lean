/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Average
import TauCeti.Analysis.Normed.Group.Basic

/-!
# Adapted dyadic averages and differences

For `b, f : (ι → ℝ) → 𝕜`, where `𝕜` is a normed field over `ℝ` such as `ℝ` or `ℂ`, the
**level-`k` adapted dyadic expectation** of `f` with respect to `b` is
`E_k^b f = E_k(b f) / E_k b`, and the **level-`k` adapted dyadic difference** is
`D_k^b f = E_k^b f - E_{k+1}^b f`. They build the `b`-adapted dyadic square function
`∑_k |D_k^b f|²` of the accretive `T(b)` theory. Where `E_k b` and `E_{k+1} b` do not vanish, the
splitting of `D_k^b f` proved here reduces its estimates to those for the ordinary differences
`D_k(b f)` and `D_k b`.

## Main results

* `TauCeti.adaptedDyadicExpectation`, `TauCeti.adaptedDyadicDifference`: the adapted expectations
  and differences.
* `TauCeti.adaptedDyadicDifference_eq_dyadicDifference_div_sub`: whenever `E_k b x ≠ 0` and
  `E_{k+1} b x ≠ 0`, the splitting
  `D_k^b f = D_k(b f) / E_k b - E_{k+1}(b f) * D_k b / (E_k b * E_{k+1} b)`.
* `TauCeti.norm_adaptedDyadicDifference_sq_le`, `TauCeti.eNorm_adaptedDyadicDifference_sq_le`: if
  `0 < δ`, `δ ≤ ‖E_k b x‖` and `δ ≤ ‖E_{k+1} b x‖`, then `‖D_k^b f x‖ ^ 2` is at most
  `2 δ⁻² ‖D_k(b f) x‖ ^ 2 + 2 δ⁻⁴ ‖E_{k+1}(b f) x‖ ^ 2 ‖D_k b x‖ ^ 2`.

## References

* A. McIntosh and Y. Meyer, *Algèbres d'opérateurs définis par des intégrales singulières*,
  C. R. Acad. Sci. Paris 301 (1985), 395–397.
* G. David, J.-L. Journé and S. Semmes, *Opérateurs de Calderón–Zygmund, fonctions para-accrétives
  et interpolation*, Rev. Mat. Iberoamericana 1 (1985), no. 4, 1–56.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]
variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- The **level-`k` adapted dyadic expectation** of `f : (ι → ℝ) → 𝕜` with respect to `b`:
`E_k^b f = E_k(b f) / E_k b`, with value `0` where `E_k b x = 0`. -/
noncomputable def adaptedDyadicExpectation (b : (ι → ℝ) → 𝕜) (k : ℤ) (f : (ι → ℝ) → 𝕜)
    (x : ι → ℝ) : 𝕜 :=
  dyadicExpectation k (fun y ↦ b y * f y) x / dyadicExpectation k b x

theorem adaptedDyadicExpectation_def (b : (ι → ℝ) → 𝕜) (k : ℤ) (f : (ι → ℝ) → 𝕜) (x : ι → ℝ) :
    adaptedDyadicExpectation b k f x =
      dyadicExpectation k (fun y ↦ b y * f y) x / dyadicExpectation k b x :=
  (rfl)

/-- On any dyadic cube `dyadicCube k m`, `adaptedDyadicExpectation b k f` takes the constant value
`(⨍ y in dyadicCube k m, b y * f y) / ⨍ y in dyadicCube k m, b y`. -/
theorem adaptedDyadicExpectation_eq_setAverage_div {k : ℤ} {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube k m) (b f : (ι → ℝ) → 𝕜) :
    adaptedDyadicExpectation b k f x =
      (⨍ y in dyadicCube k m, b y * f y) / ⨍ y in dyadicCube k m, b y := by
  rw [adaptedDyadicExpectation_def, dyadicExpectation_eq_setAverage hx,
    dyadicExpectation_eq_setAverage hx]

/-- The **level-`k` adapted dyadic difference** `D_k^b f = E_k^b f - E_{k+1}^b f`. -/
noncomputable def adaptedDyadicDifference (b : (ι → ℝ) → 𝕜) (k : ℤ) (f : (ι → ℝ) → 𝕜)
    (x : ι → ℝ) : 𝕜 :=
  adaptedDyadicExpectation b k f x - adaptedDyadicExpectation b (k + 1) f x

theorem adaptedDyadicDifference_def (b : (ι → ℝ) → 𝕜) (k : ℤ) (f : (ι → ℝ) → 𝕜) (x : ι → ℝ) :
    adaptedDyadicDifference b k f x =
      adaptedDyadicExpectation b k f x - adaptedDyadicExpectation b (k + 1) f x :=
  (rfl)

/-- On any dyadic cube `dyadicCube k m`, `adaptedDyadicDifference b k f` is the constant difference
between the quotients of averages on `dyadicCube k m` and on its level-`(k + 1)` parent
`dyadicCube (k + 1) (fun i ↦ m i / 2)`. -/
theorem adaptedDyadicDifference_eq_setAverage_div_sub {k : ℤ} {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube k m) (b f : (ι → ℝ) → 𝕜) :
    adaptedDyadicDifference b k f x =
      (⨍ y in dyadicCube k m, b y * f y) / (⨍ y in dyadicCube k m, b y) -
        (⨍ y in dyadicCube (k + 1) (fun i ↦ m i / 2), b y * f y) /
          ⨍ y in dyadicCube (k + 1) (fun i ↦ m i / 2), b y := by
  rw [adaptedDyadicDifference_def, adaptedDyadicExpectation_eq_setAverage_div hx,
    adaptedDyadicExpectation_eq_setAverage_div (mem_dyadicCube.2 <| by
      rw [dyadicIndex_add_one, mem_dyadicCube.1 hx])]

@[simp]
theorem adaptedDyadicExpectation_zero (b : (ι → ℝ) → 𝕜) (k : ℤ) (x : ι → ℝ) :
    adaptedDyadicExpectation b k 0 x = 0 := by
  simp [adaptedDyadicExpectation_def, dyadicExpectation_def]

@[simp]
theorem adaptedDyadicDifference_zero (b : (ι → ℝ) → 𝕜) (k : ℤ) (x : ι → ℝ) :
    adaptedDyadicDifference b k 0 x = 0 := by
  simp [adaptedDyadicDifference_def]

/-- If `b` is a nonzero constant, for instance `1`, the adapted dyadic expectation is the ordinary
one. -/
@[simp]
theorem adaptedDyadicExpectation_const_left {c : 𝕜} (hc : c ≠ 0) (k : ℤ) (f : (ι → ℝ) → 𝕜)
    (x : ι → ℝ) :
    adaptedDyadicExpectation (fun _ ↦ c) k f x = dyadicExpectation k f x := by
  simp only [adaptedDyadicExpectation_def, ← smul_eq_mul, dyadicExpectation_smul]
  by_cases h𝕜 : CompleteSpace 𝕜
  · rw [dyadicExpectation_const, smul_eq_mul, mul_div_cancel_left₀ _ hc]
  · simp [dyadicExpectation_def, setAverage_eq, integral_of_not_completeSpace h𝕜]

/-- If `b` is a nonzero constant, for instance `1`, the adapted dyadic difference is the ordinary
one. -/
@[simp]
theorem adaptedDyadicDifference_const_left {c : 𝕜} (hc : c ≠ 0) (k : ℤ) (f : (ι → ℝ) → 𝕜)
    (x : ι → ℝ) :
    adaptedDyadicDifference (fun _ ↦ c) k f x = dyadicDifference k f x := by
  rw [adaptedDyadicDifference_def, adaptedDyadicExpectation_const_left hc,
    adaptedDyadicExpectation_const_left hc, dyadicDifference_def]

@[simp]
theorem adaptedDyadicExpectation_const {b : (ι → ℝ) → 𝕜} {k : ℤ} {x : ι → ℝ}
    (h : dyadicExpectation k b x ≠ 0) (c : 𝕜) :
    adaptedDyadicExpectation b k (fun _ ↦ c) x = c := by
  have hmul : (fun y ↦ b y * c) = fun y ↦ c • b y := by
    funext y
    rw [mul_comm, smul_eq_mul]
  rw [adaptedDyadicExpectation_def, hmul, dyadicExpectation_smul, smul_eq_mul,
    mul_div_cancel_right₀ c h]

@[simp]
theorem adaptedDyadicDifference_const {b : (ι → ℝ) → 𝕜} {k : ℤ} {x : ι → ℝ}
    (h1 : dyadicExpectation k b x ≠ 0) (h2 : dyadicExpectation (k + 1) b x ≠ 0) (c : 𝕜) :
    adaptedDyadicDifference b k (fun _ ↦ c) x = 0 := by
  rw [adaptedDyadicDifference_def, adaptedDyadicExpectation_const h1,
    adaptedDyadicExpectation_const h2, sub_self]

theorem adaptedDyadicExpectation_const_mul (b : (ι → ℝ) → 𝕜) (k : ℤ) (c : 𝕜) (f : (ι → ℝ) → 𝕜)
    (x : ι → ℝ) :
    adaptedDyadicExpectation b k (fun y ↦ c * f y) x = c * adaptedDyadicExpectation b k f x := by
  have hmul : (fun y ↦ b y * (c * f y)) = fun y ↦ c • (b y * f y) := by
    funext y; simp only [smul_eq_mul]; ring
  rw [adaptedDyadicExpectation_def, adaptedDyadicExpectation_def, hmul, dyadicExpectation_smul,
    smul_eq_mul, mul_div_assoc]

theorem adaptedDyadicExpectation_neg (b : (ι → ℝ) → 𝕜) (k : ℤ) (f : (ι → ℝ) → 𝕜) (x : ι → ℝ) :
    adaptedDyadicExpectation b k (fun y ↦ -f y) x = -adaptedDyadicExpectation b k f x := by
  simpa only [neg_one_mul] using adaptedDyadicExpectation_const_mul b k (-1) f x

theorem adaptedDyadicDifference_const_mul (b : (ι → ℝ) → 𝕜) (k : ℤ) (c : 𝕜) (f : (ι → ℝ) → 𝕜)
    (x : ι → ℝ) :
    adaptedDyadicDifference b k (fun y ↦ c * f y) x = c * adaptedDyadicDifference b k f x := by
  rw [adaptedDyadicDifference_def, adaptedDyadicDifference_def,
    adaptedDyadicExpectation_const_mul, adaptedDyadicExpectation_const_mul, mul_sub]

theorem adaptedDyadicDifference_neg (b : (ι → ℝ) → 𝕜) (k : ℤ) (f : (ι → ℝ) → 𝕜) (x : ι → ℝ) :
    adaptedDyadicDifference b k (fun y ↦ -f y) x = -adaptedDyadicDifference b k f x := by
  simpa only [neg_one_mul] using adaptedDyadicDifference_const_mul b k (-1) f x

/-- `adaptedDyadicExpectation b k` is additive at `x` when `b * f` and `b * g` are integrable on
the level-`k` dyadic cube containing `x`. -/
theorem adaptedDyadicExpectation_add {b f g : (ι → ℝ) → 𝕜} {k : ℤ} {x : ι → ℝ}
    (hf : IntegrableOn (fun y ↦ b y * f y) (dyadicCube k (dyadicIndex k x)))
    (hg : IntegrableOn (fun y ↦ b y * g y) (dyadicCube k (dyadicIndex k x))) :
    adaptedDyadicExpectation b k (fun y ↦ f y + g y) x =
      adaptedDyadicExpectation b k f x + adaptedDyadicExpectation b k g x := by
  have hmul : (fun y ↦ b y * (f y + g y)) = fun y ↦ b y * f y + b y * g y := by funext y; ring
  rw [adaptedDyadicExpectation_def, adaptedDyadicExpectation_def, adaptedDyadicExpectation_def,
    hmul, dyadicExpectation_add hf hg, add_div]

/-- `adaptedDyadicExpectation b k` preserves differences at `x` when `b * f` and `b * g` are
integrable on the level-`k` dyadic cube containing `x`. -/
theorem adaptedDyadicExpectation_sub {b f g : (ι → ℝ) → 𝕜} {k : ℤ} {x : ι → ℝ}
    (hf : IntegrableOn (fun y ↦ b y * f y) (dyadicCube k (dyadicIndex k x)))
    (hg : IntegrableOn (fun y ↦ b y * g y) (dyadicCube k (dyadicIndex k x))) :
    adaptedDyadicExpectation b k (fun y ↦ f y - g y) x =
      adaptedDyadicExpectation b k f x - adaptedDyadicExpectation b k g x := by
  have hmul : (fun y ↦ b y * (f y - g y)) = fun y ↦ b y * f y - b y * g y := by funext y; ring
  rw [adaptedDyadicExpectation_def, adaptedDyadicExpectation_def, adaptedDyadicExpectation_def,
    hmul, dyadicExpectation_sub hf hg, sub_div]

/-- `adaptedDyadicDifference b k` is additive at `x` when `b * f` and `b * g` are integrable on
the level-`(k + 1)` dyadic cube containing `x`. -/
theorem adaptedDyadicDifference_add {b f g : (ι → ℝ) → 𝕜} {k : ℤ} {x : ι → ℝ}
    (hf : IntegrableOn (fun y ↦ b y * f y) (dyadicCube (k + 1) (dyadicIndex (k + 1) x)))
    (hg : IntegrableOn (fun y ↦ b y * g y) (dyadicCube (k + 1) (dyadicIndex (k + 1) x))) :
    adaptedDyadicDifference b k (fun y ↦ f y + g y) x =
      adaptedDyadicDifference b k f x + adaptedDyadicDifference b k g x := by
  have hsub := dyadicCube_subset_dyadicCube ((lt_add_one k).le) (mem_dyadicCube_dyadicIndex k x)
  rw [adaptedDyadicDifference_def, adaptedDyadicDifference_def, adaptedDyadicDifference_def,
    adaptedDyadicExpectation_add (hf.mono_set hsub) (hg.mono_set hsub),
    adaptedDyadicExpectation_add hf hg, add_sub_add_comm]

/-- `adaptedDyadicDifference b k` preserves differences at `x` when `b * f` and `b * g` are
integrable on the level-`(k + 1)` dyadic cube containing `x`. -/
theorem adaptedDyadicDifference_sub {b f g : (ι → ℝ) → 𝕜} {k : ℤ} {x : ι → ℝ}
    (hf : IntegrableOn (fun y ↦ b y * f y) (dyadicCube (k + 1) (dyadicIndex (k + 1) x)))
    (hg : IntegrableOn (fun y ↦ b y * g y) (dyadicCube (k + 1) (dyadicIndex (k + 1) x))) :
    adaptedDyadicDifference b k (fun y ↦ f y - g y) x =
      adaptedDyadicDifference b k f x - adaptedDyadicDifference b k g x := by
  have hsub := dyadicCube_subset_dyadicCube ((lt_add_one k).le) (mem_dyadicCube_dyadicIndex k x)
  rw [adaptedDyadicDifference_def, adaptedDyadicDifference_def, adaptedDyadicDifference_def,
    adaptedDyadicExpectation_sub (hf.mono_set hsub) (hg.mono_set hsub),
    adaptedDyadicExpectation_sub hf hg, sub_sub_sub_comm]

/-- `adaptedDyadicExpectation b k f` is strongly measurable, as a quotient of two strongly
measurable dyadic expectations. -/
@[fun_prop]
theorem stronglyMeasurable_adaptedDyadicExpectation (b : (ι → ℝ) → 𝕜) (k : ℤ)
    (f : (ι → ℝ) → 𝕜) : StronglyMeasurable (adaptedDyadicExpectation b k f) :=
  (stronglyMeasurable_dyadicExpectation k _).div (stronglyMeasurable_dyadicExpectation k b)

/-- `adaptedDyadicDifference b k f` is strongly measurable, as the difference of two strongly
measurable adapted dyadic expectations. -/
@[fun_prop]
theorem stronglyMeasurable_adaptedDyadicDifference (b : (ι → ℝ) → 𝕜) (k : ℤ)
    (f : (ι → ℝ) → 𝕜) : StronglyMeasurable (adaptedDyadicDifference b k f) :=
  (stronglyMeasurable_adaptedDyadicExpectation b k f).sub
    (stronglyMeasurable_adaptedDyadicExpectation b (k + 1) f)

/-- `adaptedDyadicExpectation b k f` is measurable, as a quotient of averages that factors through
the measurable level-`k` dyadic index. -/
@[fun_prop]
theorem measurable_adaptedDyadicExpectation [MeasurableSpace 𝕜] (b : (ι → ℝ) → 𝕜) (k : ℤ)
    (f : (ι → ℝ) → 𝕜) : Measurable (adaptedDyadicExpectation b k f) := by
  have h : adaptedDyadicExpectation b k f = (fun m : ι → ℤ ↦
      (⨍ y in dyadicCube k m, b y * f y) / ⨍ y in dyadicCube k m, b y) ∘ dyadicIndex k := by
    ext x
    exact adaptedDyadicExpectation_eq_setAverage_div (mem_dyadicCube_dyadicIndex k x) b f
  rw [h]
  exact (measurable_of_countable _).comp (measurable_dyadicIndex k)

/-- `adaptedDyadicDifference b k f` is measurable, as it factors through the level-`k` dyadic
index. -/
@[fun_prop]
theorem measurable_adaptedDyadicDifference [MeasurableSpace 𝕜] (b : (ι → ℝ) → 𝕜) (k : ℤ)
    (f : (ι → ℝ) → 𝕜) : Measurable (adaptedDyadicDifference b k f) := by
  have h : adaptedDyadicDifference b k f = (fun m : ι → ℤ ↦
      (⨍ y in dyadicCube k m, b y * f y) / (⨍ y in dyadicCube k m, b y) -
        (⨍ y in dyadicCube (k + 1) (fun i ↦ m i / 2), b y * f y) /
          ⨍ y in dyadicCube (k + 1) (fun i ↦ m i / 2), b y) ∘ dyadicIndex k := by
    ext x
    exact adaptedDyadicDifference_eq_setAverage_div_sub (mem_dyadicCube_dyadicIndex k x) b f
  rw [h]
  exact (measurable_of_countable _).comp (measurable_dyadicIndex k)

/-- **Algebraic splitting of `D_k^b f`.** Whenever `E_k b x ≠ 0` and `E_{k+1} b x ≠ 0`,
`D_k^b f x = D_k(b f) x / E_k b x - E_{k+1}(b f) x * D_k b x / (E_k b x * E_{k+1} b x)`. -/
theorem adaptedDyadicDifference_eq_dyadicDifference_div_sub {b : (ι → ℝ) → 𝕜} {k : ℤ} {x : ι → ℝ}
    (h1 : dyadicExpectation k b x ≠ 0) (h2 : dyadicExpectation (k + 1) b x ≠ 0)
    (f : (ι → ℝ) → 𝕜) :
    adaptedDyadicDifference b k f x =
      dyadicDifference k (fun y ↦ b y * f y) x / dyadicExpectation k b x -
        dyadicExpectation (k + 1) (fun y ↦ b y * f y) x * dyadicDifference k b x /
          (dyadicExpectation k b x * dyadicExpectation (k + 1) b x) := by
  simp only [adaptedDyadicDifference_def, adaptedDyadicExpectation_def, dyadicDifference_def]
  field_simp [h1, h2]
  ring


/-- **Pointwise bound for `‖D_k^b f‖²`.** If `0 < δ`, `δ ≤ ‖E_k b x‖` and `δ ≤ ‖E_{k+1} b x‖`, then
`‖D_k^b f x‖ ^ 2` is at most
`2 δ⁻² ‖D_k(b f) x‖ ^ 2 + 2 δ⁻⁴ ‖E_{k+1}(b f) x‖ ^ 2 ‖D_k b x‖ ^ 2`. -/
theorem norm_adaptedDyadicDifference_sq_le {b : (ι → ℝ) → 𝕜} {k : ℤ} {x : ι → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (h1 : δ ≤ ‖dyadicExpectation k b x‖) (h2 : δ ≤ ‖dyadicExpectation (k + 1) b x‖)
    (f : (ι → ℝ) → 𝕜) :
    ‖adaptedDyadicDifference b k f x‖ ^ 2 ≤
      2 * δ⁻¹ ^ 2 * ‖dyadicDifference k (fun y ↦ b y * f y) x‖ ^ 2 +
        2 * δ⁻¹ ^ 4 * (‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ ^ 2 *
          ‖dyadicDifference k b x‖ ^ 2) := by
  rw [adaptedDyadicDifference_eq_dyadicDifference_div_sub (norm_pos_iff.1 (hδ.trans_le h1))
    (norm_pos_iff.1 (hδ.trans_le h2)) f]
  set u := dyadicDifference k (fun y ↦ b y * f y) x
  set v := dyadicExpectation (k + 1) (fun y ↦ b y * f y) x * dyadicDifference k b x
  have hvn : ‖v‖ = ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ * ‖dyadicDifference k b x‖ :=
    norm_mul _ _
  have hu : ‖u / dyadicExpectation k b x‖ ≤ δ⁻¹ * ‖u‖ := by
    rw [norm_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ h1) (norm_nonneg _)
  have hv : ‖v / (dyadicExpectation k b x * dyadicExpectation (k + 1) b x)‖ ≤
      δ⁻¹ ^ 2 * ‖v‖ := by
    rw [norm_div, norm_mul (dyadicExpectation k b x), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [sq, ← mul_inv]
    exact inv_anti₀ (mul_pos hδ hδ) (mul_le_mul h1 h2 hδ.le (norm_nonneg _))
  calc _ ≤ 2 * (‖u / dyadicExpectation k b x‖ ^ 2 +
        ‖v / (dyadicExpectation k b x * dyadicExpectation (k + 1) b x)‖ ^ 2) := by
        simpa only [sub_zero] using norm_sub_sq_le_two_mul (u / dyadicExpectation k b x)
          (v / (dyadicExpectation k b x * dyadicExpectation (k + 1) b x)) 0
    _ ≤ 2 * ((δ⁻¹ * ‖u‖) ^ 2 + (δ⁻¹ ^ 2 * ‖v‖) ^ 2) := by gcongr
    _ = _ := by
        rw [hvn]
        ring

/-- **Pointwise bound for `‖D_k^b f‖ₑ²`**, the extended norm form of
`TauCeti.norm_adaptedDyadicDifference_sq_le`: if `0 < δ`, `δ ≤ ‖E_k b x‖` and
`δ ≤ ‖E_{k+1} b x‖`, then `‖D_k^b f x‖ₑ ^ 2` is at most
`2 δ⁻² ‖D_k(b f) x‖ₑ ^ 2 + 2 δ⁻⁴ ‖E_{k+1}(b f) x‖ₑ ^ 2 ‖D_k b x‖ₑ ^ 2`. -/
theorem eNorm_adaptedDyadicDifference_sq_le {b : (ι → ℝ) → 𝕜} {k : ℤ} {x : ι → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (h1 : δ ≤ ‖dyadicExpectation k b x‖) (h2 : δ ≤ ‖dyadicExpectation (k + 1) b x‖)
    (f : (ι → ℝ) → 𝕜) :
    ‖adaptedDyadicDifference b k f x‖ₑ ^ 2 ≤
      2 * ENNReal.ofReal δ⁻¹ ^ 2 * ‖dyadicDifference k (fun y ↦ b y * f y) x‖ₑ ^ 2 +
        2 * ENNReal.ofReal δ⁻¹ ^ 4 * (‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
          ‖dyadicDifference k b x‖ₑ ^ 2) := by
  simpa (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_pow,
    ENNReal.ofReal_ofNat, ofReal_norm] using
    ENNReal.ofReal_le_ofReal (norm_adaptedDyadicDifference_sq_le hδ h1 h2 f)

end TauCeti
