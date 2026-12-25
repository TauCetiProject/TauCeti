/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Coordinate Stein constants of families of vectors

For a family of vectors `x : ι → E`, a coordinate Stein test selects finitely many distinct
indices `i 0, …, i (n - 1)`, in any order, together with scalar functions `a j` on a finite
probability space carrying a filtration `F`. It compares the `L¹` norm of the conditioned sum
`∑ j, 𝔼[a j | F j] • x (i j)` with the `L∞` norm of the unconditioned sum
`∑ j, a j • x (i j)`. The least constant over all such tests is the coordinate Stein constant
`TauCeti.coordinateSteinConstant`, which is infinite if no finite bound exists.

These constants measure how far conditional expectation fails to be contractive on the
coordinates of the family. For sign-invariant families they are bounded by the upper randomized
martingale constant of the space, so in Qiu's argument a lower bound on a coordinate Stein
constant is a lower bound on the UMD constant of the iterated mixed norms.

The main results are:

* `TauCeti.coordinateSteinBound_iff_coordinateSteinConstant_le`: a finite constant is admissible
  exactly when it is at least the optimal constant, so finite optimal constants are attained;
* `TauCeti.one_le_coordinateSteinConstant`: a family with a nonzero vector has constant at least
  one;
* `TauCeti.coordinateSteinConstant_eq_top_of_eq`: two distinct indices carrying the same nonzero
  vector force an infinite constant, because opposite coefficients cancel before conditioning but
  not after.

The tests use finite probability spaces with arbitrary atom masses, like the randomized bounds
`TauCeti.UMD.RandomBound`. No reduction from arbitrary probability spaces is asserted here.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Definition 3.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 315–317.
* The finite-model formulation of the tests and the attainment argument follow the unmerged
  Tau Ceti draft TauCeti#60635.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable (𝕜 : Type*) {ι E : Type*} [NormedField 𝕜] [NormedSpace ℝ 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] (x : ι → E)

/-- A coordinate Stein bound for the family `x`, tested on all finite probability filtrations
with arbitrary atom masses. A test selects distinct indices of the family in any order and
conditions the `j`-th scalar coefficient on the `j`-th level of the filtration; the `L¹` norm of
the conditioned sum is at most `C` times the `L∞` norm of the unconditioned sum. -/
def CoordinateSteinBound (C : ℝ≥0) : Prop :=
  ∀ (N : ℕ) (μ : Measure (Fin N)) [IsProbabilityMeasure μ]
    (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (n : ℕ)
    (i : Fin n ↪ ι) (a : Fin n → Fin N → 𝕜),
    eLpNorm (fun ω ↦ ∑ j, μ[a j | F j.val] ω • x (i j)) 1 μ ≤
      C * eLpNorm (fun ω ↦ ∑ j, a j ω • x (i j)) ∞ μ

/-- The least coordinate Stein bound of the family `x`, or infinity if no finite bound
exists. -/
def coordinateSteinConstant : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // CoordinateSteinBound 𝕜 x C}, (C.val : ℝ≥0∞)

variable {𝕜 x} {C D : ℝ≥0}

/-- The finite-probability tests defining a coordinate Stein bound. -/
theorem coordinateSteinBound_iff : CoordinateSteinBound 𝕜 x C ↔
    ∀ (N : ℕ) (μ : Measure (Fin N)) [IsProbabilityMeasure μ]
      (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (n : ℕ)
      (i : Fin n ↪ ι) (a : Fin n → Fin N → 𝕜),
      eLpNorm (fun ω ↦ ∑ j, μ[a j | F j.val] ω • x (i j)) 1 μ ≤
        C * eLpNorm (fun ω ↦ ∑ j, a j ω • x (i j)) ∞ μ := Iff.rfl

/-- The infimum defining the coordinate Stein constant. -/
theorem coordinateSteinConstant_def : coordinateSteinConstant 𝕜 x =
    ⨅ C : {C : ℝ≥0 // CoordinateSteinBound 𝕜 x C}, (C.val : ℝ≥0∞) := (rfl)

/-- Increasing the constant preserves a coordinate Stein bound. -/
theorem CoordinateSteinBound.mono (h : CoordinateSteinBound 𝕜 x C) (hCD : C ≤ D) :
    CoordinateSteinBound 𝕜 x D := by
  rw [coordinateSteinBound_iff] at h ⊢
  intro N μ _ F n i a
  exact (h N μ F n i a).trans (mul_le_mul_left (by exact_mod_cast hCD) _)

/-- Each admissible bound bounds the coordinate Stein constant from above. -/
theorem CoordinateSteinBound.coordinateSteinConstant_le (h : CoordinateSteinBound 𝕜 x C) :
    coordinateSteinConstant 𝕜 x ≤ C := by
  rw [coordinateSteinConstant_def]
  exact iInf_le_of_le ⟨C, h⟩ le_rfl

/-- Lower bounds on the coordinate Stein constant are exactly lower bounds on all admissible
finite constants. -/
theorem le_coordinateSteinConstant_iff {b : ℝ≥0∞} :
    b ≤ coordinateSteinConstant 𝕜 x ↔ ∀ C : ℝ≥0, CoordinateSteinBound 𝕜 x C → b ≤ C := by
  simp only [coordinateSteinConstant_def, le_iInf_iff, Subtype.forall]

/-- A finite constant is a coordinate Stein bound exactly when it is at least the coordinate
Stein constant. In particular, a finite coordinate Stein constant is attained. -/
theorem coordinateSteinBound_iff_coordinateSteinConstant_le :
    CoordinateSteinBound 𝕜 x C ↔ coordinateSteinConstant 𝕜 x ≤ C := by
  refine ⟨CoordinateSteinBound.coordinateSteinConstant_le, fun h ↦ ?_⟩
  rw [coordinateSteinConstant_def] at h
  have : Nonempty {D : ℝ≥0 // CoordinateSteinBound 𝕜 x D} :=
    ENNReal.iInf_coe_lt_top.mp (h.trans_lt ENNReal.coe_lt_top)
  rw [coordinateSteinBound_iff]
  intro N μ _ F n i a
  have hfinite : eLpNorm (fun ω ↦ ∑ j, a j ω • x (i j)) ∞ μ ≠ ∞ :=
    (eLpNorm_lt_top_of_finite .of_discrete).ne
  refine le_trans ?_ (mul_le_mul_left h _)
  rw [ENNReal.iInf_mul (by simp [hfinite])]
  exact le_iInf fun D ↦ coordinateSteinBound_iff.mp D.property N μ F n i a

/-- A finite coordinate Stein constant is itself a coordinate Stein bound. -/
theorem coordinateSteinBound_coordinateSteinConstant_toNNReal
    (h : coordinateSteinConstant 𝕜 x ≠ ∞) :
    CoordinateSteinBound 𝕜 x (coordinateSteinConstant 𝕜 x).toNNReal := by
  rw [coordinateSteinBound_iff_coordinateSteinConstant_le, ENNReal.coe_toNNReal h]

/-- The coordinate Stein constant is finite exactly when some finite coordinate Stein bound
exists. -/
theorem coordinateSteinConstant_ne_top_iff :
    coordinateSteinConstant 𝕜 x ≠ ∞ ↔ ∃ C : ℝ≥0, CoordinateSteinBound 𝕜 x C := by
  rw [coordinateSteinConstant_def, ← lt_top_iff_ne_top, ENNReal.iInf_coe_lt_top,
    nonempty_subtype]

/-- A coordinate Stein bound for a family with a nonzero vector is at least one: test that
vector alone with a constant coefficient. -/
theorem CoordinateSteinBound.one_le (h : CoordinateSteinBound 𝕜 x C) {k : ι} (hk : x k ≠ 0) :
    1 ≤ C := by
  let μ : Measure (Fin 1) := Measure.dirac 0
  have htest := coordinateSteinBound_iff.mp h 1 μ (Filtration.const ℕ ⊤ le_rfl) 1
    ⟨fun _ ↦ k, Function.injective_of_subsingleton _⟩ fun _ _ ↦ 1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Function.Embedding.coeFn_mk, condExp_const (Filtration.le _ _), one_smul] at htest
  rw [eLpNorm_const _ one_ne_zero (NeZero.ne μ),
    eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne μ)] at htest
  have hnorm : ‖x k‖ₑ ≠ 0 := eNorm_ne_zero.mpr hk
  have hle : 1 * ‖x k‖ₑ ≤ C * ‖x k‖ₑ := by simpa [μ] using htest
  exact_mod_cast (ENNReal.mul_le_mul_iff_left hnorm eNorm_ne_top).mp hle

/-- A family with a nonzero vector has coordinate Stein constant at least one. -/
theorem one_le_coordinateSteinConstant {k : ι} (hk : x k ≠ 0) :
    1 ≤ coordinateSteinConstant 𝕜 x :=
  le_coordinateSteinConstant_iff.mpr fun _ h ↦ by exact_mod_cast h.one_le hk

/-- Two distinct indices carrying the same nonzero vector admit no finite coordinate Stein
bound. With opposite coefficients the unconditioned sum vanishes, while conditioning only the
first coefficient on the trivial σ-algebra leaves a nonzero sum. -/
theorem not_coordinateSteinBound_of_eq {k l : ι} (hkl : k ≠ l) (hx : x k = x l)
    (hk : x k ≠ 0) : ¬ CoordinateSteinBound 𝕜 x C := by
  intro h
  let μ : Measure (Fin 2) := uniformOn Set.univ
  -- The first selected coordinate sees no information, the second sees everything.
  let F : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) :=
    { seq n := if n = 0 then ⊥ else inferInstance
      mono' n m hnm := by
        by_cases hn : n = 0
        · simp [hn]
        · simp [hn, show m ≠ 0 by omega]
      le' n := by split <;> simp }
  let i : Fin 2 ↪ ι := ⟨![k, l], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have hi0 : i 0 = k := rfl
  have hi1 : i 1 = l := rfl
  let g : Fin 2 → 𝕜 := fun ω ↦ if ω = 0 then 1 else 0
  have htest := coordinateSteinBound_iff.mp h 2 μ F 2 i ![g, -g]
  have hzero : (fun ω ↦ ∑ j, ![g, -g] j ω • x (i j)) = 0 := by
    funext ω
    simp [Fin.sum_univ_two, hi0, hi1, ← hx]
  -- Conditioning on the trivial σ-algebra gives a constant `c`.
  obtain ⟨c, hc⟩ : ∃ c : 𝕜, μ[g | F 0] = fun _ ↦ c := by
    have hF : F 0 = ⊥ := by simp [F]
    rw [← stronglyMeasurable_bot_iff, ← hF]
    exact stronglyMeasurable_condExp
  have hcond (ω : Fin 2) : ∑ j, μ[![g, -g] j | F j.val] ω • x (i j) = (c - g ω) • x k := by
    have h1 : μ[-g | F 1] = -g :=
      condExp_of_stronglyMeasurable (F.le 1) (by simpa [F] using .of_discrete)
        (Set.integrable_uniformOn _ _)
    simp [Fin.sum_univ_two, hi0, hi1, hc, h1, ← hx, sub_smul, ← sub_eq_add_neg]
  rw [hzero, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff one_ne_zero, Filter.EventuallyEq, ae_iff] at htest
  -- The conditioned sum vanishes at some point carrying positive mass, which is impossible.
  obtain ⟨ω, hω⟩ : ∃ ω : Fin 2, c - g ω ≠ 0 := by
    by_cases hc : c = 1
    · exact ⟨1, by simp [g, hc]⟩
    · exact ⟨0, by simpa [g, sub_eq_zero] using hc⟩
  refine Probability.uniformOn_univ_singleton_ne_zero ω (measure_mono_null ?_ htest)
  rintro _ rfl
  simp only [Set.mem_ofPred_eq, hcond, Pi.zero_apply, smul_eq_zero, hk, or_false]
  exact hω

/-- Two distinct indices carrying the same nonzero vector force an infinite coordinate Stein
constant. -/
theorem coordinateSteinConstant_eq_top_of_eq {k l : ι} (hkl : k ≠ l) (hx : x k = x l)
    (hk : x k ≠ 0) : coordinateSteinConstant 𝕜 x = ∞ := by
  by_contra hne
  obtain ⟨C, hC⟩ := coordinateSteinConstant_ne_top_iff.mp hne
  exact not_coordinateSteinBound_of_eq hkl hx hk hC

end TauCeti
