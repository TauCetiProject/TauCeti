/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Integral

/-!
# Dyadic conditional expectations and martingale differences

On `ℝⁿ = ι → ℝ` with Lebesgue measure, `dyadicCube k m` has side length `2 ^ k`, so increasing `k`
produces a coarser dyadic partition. The **level-`k` dyadic average** of `f : (ι → ℝ) → E` is

`dyadicExpectation k f x = ⨍ y in dyadicCube k (dyadicIndex k x), f y ∂volume`,

and the **level-`k` dyadic martingale difference** (finer child average minus coarser parent
average) is

`dyadicDifference k f x = dyadicExpectation k f x - dyadicExpectation (k + 1) f x`.

Under the reverse indexing convention where generation `j` has side length `2 ^ (-j)` and
`D_j = E_{j + 1} - E_j`, the generation-`j` expectation is `dyadicExpectation (-j)` and the
generation-`j` martingale difference is `dyadicDifference (-j - 1)`.

This file provides the foundational definitions and basic algebraic, locality, norm, and
measurability properties of `dyadicExpectation` and `dyadicDifference`, in preparation for dyadic
orthogonality, Carleson packing, and adapted square function bounds.

## Main declarations

* `TauCeti.dyadicExpectation`: the level-`k` dyadic average `E_k f` on cubes of side length `2 ^ k`.
* `TauCeti.dyadicDifference`: the level-`k` dyadic difference `D_k f = E_k f - E_{k+1} f`.
* `TauCeti.le_re_dyadicExpectation_of_accretive`, `TauCeti.le_norm_dyadicExpectation_of_accretive`:
  if `b` is integrable on the level-`k` dyadic cube containing `x` and `δ ≤ (b y).re` almost
  everywhere on it, then `δ ≤ (E_k b x).re` and `δ ≤ ‖E_k b x‖`.
* `TauCeti.dyadicExpectation_ne_zero_of_accretive`: under the same hypotheses, if moreover
  `0 < δ`, then `E_k b x ≠ 0`.

## Main results

* `TauCeti.dyadicExpectation_congr_fun`, `TauCeti.dyadicDifference_congr_fun`: the dyadic
  average of level `j` and the dyadic difference of level `k` at `x` depend only on the values of
  the function on the dyadic cube of level `j`, respectively `k + 1`, containing `x`.
* `TauCeti.dyadicExpectation_indicator_dyadicCube`,
  `TauCeti.dyadicDifference_indicator_dyadicCube`: on a cube of level `K`, the averages `E_j f` with
  `j ≤ K` and the differences `D_k f` with `k < K` depend only on the values of `f` on that cube.
* `TauCeti.aestronglyMeasurable_of_dyadicExpectation_ne_zero`: if the averages of `b` over the
  dyadic cubes of one level `k` are nonzero, then `b` is almost everywhere strongly measurable.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

section DyadicAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **level-`k` dyadic average** of `f : (ι → ℝ) → E`: at each point `x`, the Bochner
average of `f` over the dyadic cube `dyadicCube k (dyadicIndex k x)` of side length `2 ^ k`
containing `x` (so level `k + 1` is coarser than level `k`). -/
noncomputable def dyadicExpectation (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) : E :=
  ⨍ y in dyadicCube k (dyadicIndex k x), f y ∂volume

theorem dyadicExpectation_def (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicExpectation k f x = ⨍ y in dyadicCube k (dyadicIndex k x), f y ∂volume :=
  (rfl)

/-- On any dyadic cube `dyadicCube k m`, `dyadicExpectation k f` takes the constant value
`⨍ y in dyadicCube k m, f y ∂volume`. -/
theorem dyadicExpectation_eq_setAverage {k : ℤ} {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube k m) (f : (ι → ℝ) → E) :
    dyadicExpectation k f x = ⨍ y in dyadicCube k m, f y ∂volume := by
  rw [dyadicExpectation_def, mem_dyadicCube.1 hx]

@[simp]
theorem dyadicExpectation_zero (k : ℤ) (x : ι → ℝ) :
    dyadicExpectation k (0 : (ι → ℝ) → E) x = 0 := by
  simp [dyadicExpectation_def]

@[simp]
theorem dyadicExpectation_const [CompleteSpace E] (k : ℤ) (c : E) (x : ι → ℝ) :
    dyadicExpectation k (fun _ ↦ c) x = c := by
  rw [dyadicExpectation_def, setAverage_const (volume_dyadicCube_pos _ _).ne'
    (volume_dyadicCube_ne_top _ _)]

theorem dyadicExpectation_neg (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicExpectation k (fun y ↦ -f y) x = -dyadicExpectation k f x := by
  rw [dyadicExpectation_def, dyadicExpectation_def, average_fun_neg]

theorem dyadicExpectation_add {k : ℤ} {f g : (ι → ℝ) → E} {x : ι → ℝ}
    (hf : IntegrableOn f (dyadicCube k (dyadicIndex k x)))
    (hg : IntegrableOn g (dyadicCube k (dyadicIndex k x))) :
    dyadicExpectation k (fun y ↦ f y + g y) x =
      dyadicExpectation k f x + dyadicExpectation k g x := by
  rw [dyadicExpectation_def, dyadicExpectation_def, dyadicExpectation_def]
  exact setAverage_fun_add hf hg

theorem dyadicExpectation_sub {k : ℤ} {f g : (ι → ℝ) → E} {x : ι → ℝ}
    (hf : IntegrableOn f (dyadicCube k (dyadicIndex k x)))
    (hg : IntegrableOn g (dyadicCube k (dyadicIndex k x))) :
    dyadicExpectation k (fun y ↦ f y - g y) x =
      dyadicExpectation k f x - dyadicExpectation k g x := by
  rw [dyadicExpectation_def, dyadicExpectation_def, dyadicExpectation_def]
  exact setAverage_fun_sub hf hg

/-- `dyadicExpectation k` commutes with scalar multiplication by a normed division ring. -/
theorem dyadicExpectation_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (k : ℤ) (c : 𝕜) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicExpectation k (fun y ↦ c • f y) x = c • dyadicExpectation k f x := by
  rw [dyadicExpectation_def, dyadicExpectation_def, setAverage_eq, setAverage_eq, integral_smul,
    smul_comm]

/-- The level-`j` dyadic average at `x` depends only on the values of the function on the
level-`j` dyadic cube containing `x`. -/
theorem dyadicExpectation_congr_fun {j : ℤ} {x : ι → ℝ} {f g : (ι → ℝ) → E}
    (h : ∀ᵐ y, y ∈ dyadicCube j (dyadicIndex j x) → f y = g y) :
    dyadicExpectation j f x = dyadicExpectation j g x := by
  rw [dyadicExpectation_def, dyadicExpectation_def]
  exact setAverage_congr_fun (measurableSet_dyadicCube _ _) h

/-- At the points of a dyadic cube of level `K`, the averages of level `j ≤ K` ignore the values of
the function outside that cube. -/
theorem dyadicExpectation_indicator_dyadicCube {j K : ℤ} (hj : j ≤ K) {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube K m) (f : (ι → ℝ) → E) :
    dyadicExpectation j ((dyadicCube K m).indicator f) x = dyadicExpectation j f x := by
  have hsub := dyadicCube_subset_dyadicCube hj (mem_dyadicCube_dyadicIndex j x)
  rw [mem_dyadicCube.1 hx] at hsub
  exact dyadicExpectation_congr_fun (.of_forall fun y hy ↦ indicator_of_mem (hsub hy) f)

theorem enorm_dyadicExpectation_le_setLAverage (k : ℤ) (f : (ι → ℝ) → E) {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube k m) :
    ‖dyadicExpectation k f x‖ₑ ≤ ⨍⁻ y in dyadicCube k m, ‖f y‖ₑ ∂volume := by
  rw [dyadicExpectation_eq_setAverage hx]
  exact enorm_setAverage_le_setLAverage volume f (dyadicCube k m)

/-- The **level-`k` dyadic martingale difference** `D_k f = E_k f - E_{k+1} f`, subtracting the
coarser parent average (side length `2 ^ (k + 1)`) from the finer child average (side length
`2 ^ k`). Under the reverse indexing where generation `j` has side length `2 ^ (-j)` and
`D_j = E_{j + 1} - E_j`, the generation-`j` difference is `dyadicDifference (-j - 1)`. -/
noncomputable def dyadicDifference (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) : E :=
  dyadicExpectation k f x - dyadicExpectation (k + 1) f x

theorem dyadicDifference_def (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicDifference k f x = dyadicExpectation k f x - dyadicExpectation (k + 1) f x :=
  (rfl)

/-- On any dyadic cube `dyadicCube k m`, `dyadicDifference k f` is the constant difference
between the Bochner average of `f` on `dyadicCube k m` and on its level-`(k + 1)` parent
`dyadicCube (k + 1) (fun i ↦ m i / 2)`. -/
theorem dyadicDifference_eq_setAverage_sub {k : ℤ} {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube k m) (f : (ι → ℝ) → E) :
    dyadicDifference k f x =
      (⨍ y in dyadicCube k m, f y ∂volume) -
        ⨍ y in dyadicCube (k + 1) (fun i ↦ m i / 2), f y ∂volume := by
  rw [dyadicDifference_def, dyadicExpectation_eq_setAverage hx,
    dyadicExpectation_eq_setAverage (mem_dyadicCube.2 <| by
      rw [dyadicIndex_add_one, mem_dyadicCube.1 hx])]

@[simp]
theorem dyadicDifference_zero (k : ℤ) (x : ι → ℝ) :
    dyadicDifference k (0 : (ι → ℝ) → E) x = 0 := by
  simp [dyadicDifference_def]

@[simp]
theorem dyadicDifference_const (k : ℤ) (c : E) (x : ι → ℝ) :
    dyadicDifference k (fun _ ↦ c) x = 0 := by
  by_cases hE : CompleteSpace E
  · simp [dyadicDifference_def]
  · simp [dyadicDifference_def, dyadicExpectation_def, setAverage_eq,
      integral_of_not_completeSpace hE]

/-- In dimension zero every dyadic difference vanishes, as the only dyadic cube is the whole
space. -/
@[simp]
theorem dyadicDifference_eq_zero_of_isEmpty [IsEmpty ι] (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicDifference k f x = 0 := by
  simp [dyadicDifference_def, dyadicExpectation_def]

theorem dyadicDifference_neg (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicDifference k (fun y ↦ -f y) x = -dyadicDifference k f x := by
  rw [dyadicDifference_def, dyadicDifference_def, dyadicExpectation_neg, dyadicExpectation_neg,
    neg_sub_neg, neg_sub]

/-- `dyadicDifference k` is additive at `x` when both summands are integrable on the
level-`(k + 1)` dyadic cube containing `x`. -/
theorem dyadicDifference_add {k : ℤ} {f g : (ι → ℝ) → E} {x : ι → ℝ}
    (hf : IntegrableOn f (dyadicCube (k + 1) (dyadicIndex (k + 1) x)))
    (hg : IntegrableOn g (dyadicCube (k + 1) (dyadicIndex (k + 1) x))) :
    dyadicDifference k (fun y ↦ f y + g y) x =
      dyadicDifference k f x + dyadicDifference k g x := by
  have hsub := dyadicCube_subset_dyadicCube ((lt_add_one k).le) (mem_dyadicCube_dyadicIndex k x)
  rw [dyadicDifference_def, dyadicDifference_def, dyadicDifference_def,
    dyadicExpectation_add (hf.mono_set hsub) (hg.mono_set hsub),
    dyadicExpectation_add hf hg, add_sub_add_comm]

/-- `dyadicDifference k` preserves differences at `x` when both functions are integrable on
the level-`(k + 1)` dyadic cube containing `x`. -/
theorem dyadicDifference_sub {k : ℤ} {f g : (ι → ℝ) → E} {x : ι → ℝ}
    (hf : IntegrableOn f (dyadicCube (k + 1) (dyadicIndex (k + 1) x)))
    (hg : IntegrableOn g (dyadicCube (k + 1) (dyadicIndex (k + 1) x))) :
    dyadicDifference k (fun y ↦ f y - g y) x =
      dyadicDifference k f x - dyadicDifference k g x := by
  have hsub := dyadicCube_subset_dyadicCube ((lt_add_one k).le) (mem_dyadicCube_dyadicIndex k x)
  rw [dyadicDifference_def, dyadicDifference_def, dyadicDifference_def,
    dyadicExpectation_sub (hf.mono_set hsub) (hg.mono_set hsub),
    dyadicExpectation_sub hf hg, sub_sub_sub_comm]

theorem dyadicDifference_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (k : ℤ) (c : 𝕜) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicDifference k (fun y ↦ c • f y) x = c • dyadicDifference k f x := by
  rw [dyadicDifference_def, dyadicDifference_def, dyadicExpectation_smul, dyadicExpectation_smul,
    smul_sub]

/-- The level-`k` dyadic difference at `x` depends only on the values of the function on the
level-`(k + 1)` dyadic cube containing `x`. -/
theorem dyadicDifference_congr_fun {k : ℤ} {x : ι → ℝ} {f g : (ι → ℝ) → E}
    (h : ∀ᵐ y, y ∈ dyadicCube (k + 1) (dyadicIndex (k + 1) x) → f y = g y) :
    dyadicDifference k f x = dyadicDifference k g x := by
  have hsub := dyadicCube_subset_dyadicCube ((lt_add_one k).le) (mem_dyadicCube_dyadicIndex k x)
  rw [dyadicDifference_def, dyadicDifference_def,
    dyadicExpectation_congr_fun (h.mono fun y hy hyk ↦ hy (hsub hyk)),
    dyadicExpectation_congr_fun h]

/-- At the points of a dyadic cube of level `K`, the differences of level `k < K` ignore the values
of the function outside that cube. -/
theorem dyadicDifference_indicator_dyadicCube {k K : ℤ} (hk : k < K) {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube K m) (f : (ι → ℝ) → E) :
    dyadicDifference k ((dyadicCube K m).indicator f) x = dyadicDifference k f x := by
  have hsub := dyadicCube_subset_dyadicCube (Int.add_one_le_iff.2 hk)
    (mem_dyadicCube_dyadicIndex (k + 1) x)
  rw [mem_dyadicCube.1 hx] at hsub
  exact dyadicDifference_congr_fun (.of_forall fun y hy ↦ indicator_of_mem (hsub hy) f)

/-- `dyadicExpectation k f` is strongly measurable, as it factors through the measurable
level-`k` dyadic index into the countable discrete space `ι → ℤ`. -/
@[fun_prop]
theorem stronglyMeasurable_dyadicExpectation (k : ℤ) (f : (ι → ℝ) → E) :
    StronglyMeasurable (dyadicExpectation k f) :=
  (StronglyMeasurable.of_discrete
      (f := fun m : ι → ℤ ↦ ⨍ y in dyadicCube k m, f y ∂volume)).comp_measurable
    (measurable_dyadicIndex k)

/-- `dyadicDifference k f` is strongly measurable, as the difference of two strongly measurable
dyadic expectations. -/
@[fun_prop]
theorem stronglyMeasurable_dyadicDifference (k : ℤ) (f : (ι → ℝ) → E) :
    StronglyMeasurable (dyadicDifference k f) := by
  have h : dyadicDifference k f = fun x ↦
      dyadicExpectation k f x - dyadicExpectation (k + 1) f x :=
    funext (dyadicDifference_def k f)
  rw [h]
  exact (stronglyMeasurable_dyadicExpectation k f).sub
    (stronglyMeasurable_dyadicExpectation (k + 1) f)

/-- `dyadicExpectation k f` is measurable, as it factors through the measurable level-`k`
dyadic index. -/
@[fun_prop]
theorem measurable_dyadicExpectation [MeasurableSpace E]
    (k : ℤ) (f : (ι → ℝ) → E) : Measurable (dyadicExpectation k f) :=
  (measurable_of_countable fun m : ι → ℤ ↦ ⨍ y in dyadicCube k m, f y ∂volume).comp
    (measurable_dyadicIndex k)

/-- `dyadicDifference k f` is measurable, as it factors through the level-`k` dyadic index. -/
@[fun_prop]
theorem measurable_dyadicDifference [MeasurableSpace E]
    (k : ℤ) (f : (ι → ℝ) → E) : Measurable (dyadicDifference k f) := by
  have h : dyadicDifference k f = (fun m : ι → ℤ ↦
      (⨍ y in dyadicCube k m, f y ∂volume) -
        ⨍ y in dyadicCube (k + 1) (fun i ↦ m i / 2), f y ∂volume) ∘ dyadicIndex k := by
    ext x
    exact dyadicDifference_eq_setAverage_sub (mem_dyadicCube_dyadicIndex k x) f
  rw [h]
  exact (measurable_of_countable _).comp (measurable_dyadicIndex k)

/-- If the averages of `b` over the dyadic cubes of one level `k` are nonzero, then `b` is almost
everywhere strongly measurable. -/
theorem aestronglyMeasurable_of_dyadicExpectation_ne_zero (k : ℤ) {b : (ι → ℝ) → E}
    (hb : ∀ x, dyadicExpectation k b x ≠ 0) : AEStronglyMeasurable b volume := by
  have hunion : ⋃ m : ι → ℤ, dyadicCube k m = univ :=
    iUnion_eq_univ_iff.2 fun x ↦ ⟨_, mem_dyadicCube_dyadicIndex k x⟩
  rw [← Measure.restrict_univ (μ := volume), ← hunion, aestronglyMeasurable_iUnion_iff]
  intro m
  -- A nonzero average means that `b` is integrable on the cube.
  obtain ⟨x, hx⟩ := dyadicCube_nonempty k m
  have h := hb x
  rw [dyadicExpectation_eq_setAverage hx, setAverage_eq] at h
  exact (Integrable.of_integral_ne_zero (right_ne_zero_of_smul h)).aestronglyMeasurable

end DyadicAverage

section Accretive

variable {b : (ι → ℝ) → ℂ} {δ : ℝ} {k : ℤ} {x : ι → ℝ}

/-- If `b` is integrable on the level-`k` dyadic cube containing `x` and `δ ≤ (b y).re` almost
everywhere on it, then `δ ≤ (E_k b x).re`. -/
theorem le_re_dyadicExpectation_of_accretive
    (hb : IntegrableOn b (dyadicCube k (dyadicIndex k x)))
    (hb_re : ∀ᵐ y ∂volume.restrict (dyadicCube k (dyadicIndex k x)), δ ≤ (b y).re) :
    δ ≤ (dyadicExpectation k b x).re := by
  rw [dyadicExpectation_def]
  exact (convex_halfSpace_re_ge δ).set_average_mem
    (isClosed_le continuous_const Complex.continuous_re)
    (volume_dyadicCube_pos _ _).ne' (volume_dyadicCube_ne_top _ _) hb_re hb

/-- If `b` is integrable on the level-`k` dyadic cube containing `x` and `δ ≤ (b y).re` almost
everywhere on it, then `δ ≤ ‖E_k b x‖`. -/
theorem le_norm_dyadicExpectation_of_accretive
    (hb : IntegrableOn b (dyadicCube k (dyadicIndex k x)))
    (hb_re : ∀ᵐ y ∂volume.restrict (dyadicCube k (dyadicIndex k x)), δ ≤ (b y).re) :
    δ ≤ ‖dyadicExpectation k b x‖ :=
  (le_re_dyadicExpectation_of_accretive hb hb_re).trans (Complex.re_le_norm _)

/-- If `b` is integrable on the level-`k` dyadic cube containing `x` and `δ ≤ (b y).re` almost
everywhere on it, for some `0 < δ`, then `E_k b x ≠ 0`. -/
theorem dyadicExpectation_ne_zero_of_accretive (hδ : 0 < δ)
    (hb : IntegrableOn b (dyadicCube k (dyadicIndex k x)))
    (hb_re : ∀ᵐ y ∂volume.restrict (dyadicCube k (dyadicIndex k x)), δ ≤ (b y).re) :
    dyadicExpectation k b x ≠ 0 :=
  norm_ne_zero_iff.1 (hδ.trans_le (le_norm_dyadicExpectation_of_accretive hb hb_re)).ne'

end Accretive

end TauCeti
