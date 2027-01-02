/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMeasure.Intensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Marked shot noise

At time `t`, `markedShotNoise` integrates `(s, m) ↦ g (t - s, m)` against a random measure
on time and marks. A zero response kernel or a zero driving measure gives the zero signal.

If each arrival time is translated by `-s`, the signal at time `t` equals the original
signal at time `t + s` (`markedShotNoise_map_sub_right`).

Suppose `N` is almost everywhere measurable with intensity `r • volume.prod ν` and `g` is
integrable against `volume.prod ν`. The signal is integrable at each time
(`AEMeasurable.integrable_markedShotNoise`). Its integral against the sample measure is
`r` times the integral of `g` against `volume.prod ν` (`AEMeasurable.integral_markedShotNoise`).
This is independent of time because `(s, m) ↦ (t - s, m)` preserves the product measure
(`measurePreserving_sub_left_mark`). For an s-finite `ν` and a separable response
`(s, m) ↦ k s • a m`, with a real `k` integrable and `a` integrable against `ν`, the integral
factors as `r • ((∫ k) • ∫ a dν)` (`AEMeasurable.integral_markedShotNoise_smul_prod`).

For the same reason the integral of a product of two reflected translates of `g`, at the times `s`
and `t`, depends only on `t - s` (`integral_sub_left_mark_mul_sub_left_mark`). So the
integral of the square of a linear combination of reflected translates of a square integrable real
`g` is a quadratic form in the coefficients (`integral_sq_sum_mul_sub_left_mark`).

The responses may take values in any real normed space. Mathlib takes the Bochner integral
to be zero for an incomplete target space and `volume.prod ν` to be zero when `ν` is not
s-finite.

For measurable `N` and a strongly measurable response `g` with values in `F`, the signal
is strongly measurable at each time (`StronglyMeasurable.markedShotNoise`). With the Borel
σ-algebra on `F`, the path map into `ℝ → F` is measurable for the product σ-algebra
(`Measurable.markedShotNoise_path`). If `F` is also second countable, measurability of
`g` suffices for measurability at each time (`Measurable.markedShotNoise`).

## References

* N. Campbell, *The study of discontinuous phenomena*, Proc. Cambridge Philos. Soc. 15
  (1909), 117–136.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Proposition 2.7,
  equation (15.20) and Example 15.14.
* For a general Poisson field with measurable kernel slices, see `integrable_shotNoise` and
  `integral_shotNoise` in `PaperLib/Probability/StochasticGeometry/MarkedThinning.lean`
  of `google-deepmind/formal-papers`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace TauCeti.Probability

variable {Ω E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The marked shot noise with response kernel `g` driven by the random measure `N`,
evaluated at time `t`. The integral is the Bochner integral against each realization of `N`. -/
noncomputable def markedShotNoise (g : ℝ × E → F) (N : Ω → Measure (ℝ × E)) (t : ℝ) : Ω → F :=
  fun ω ↦ ∫ p, g (t - p.1, p.2) ∂N ω

/-- The value at time `t` integrates the response at the elapsed time and mark. -/
theorem markedShotNoise_def (g : ℝ × E → F) (N : Ω → Measure (ℝ × E)) (t : ℝ) :
    markedShotNoise g N t = fun ω ↦ ∫ p, g (t - p.1, p.2) ∂N ω :=
  (rfl)

/-- A zero response kernel gives the zero signal for every driving measure. -/
@[simp] theorem markedShotNoise_zero_kernel (N : Ω → Measure (ℝ × E)) :
    markedShotNoise (0 : ℝ × E → F) N = 0 := by
  funext t ω
  simp [markedShotNoise_def]

/-- A zero driving measure gives the zero signal for every response kernel. -/
@[simp] theorem markedShotNoise_zero_measure (g : ℝ × E → F) :
    markedShotNoise g (0 : Ω → Measure (ℝ × E)) = 0 := by
  funext t ω
  simp [markedShotNoise_def]

-- Simplify before subtraction by zero erases the translation from the product map.
/-- Translating arrival times by `-s` shifts the observation time by `s`, even when the
response is not integrable against the realization. -/
@[simp↓] theorem markedShotNoise_map_sub_right (g : ℝ × E → F) (N : Ω → Measure (ℝ × E))
    (s t : ℝ) :
    markedShotNoise g (fun ω ↦ (N ω).map (Prod.map (· - s) id)) t =
      markedShotNoise g N (t + s) := by
  simp only [markedShotNoise_def,
    ((measurableEmbedding_subRight s).prodMap (.id (α := E))).integral_map,
    Prod.map_fst, Prod.map_snd, id_eq, sub_sub_eq_add_sub]

section Measurability

variable [MeasurableSpace Ω] {N : Ω → Measure (ℝ × E)} {g : ℝ × E → F}

/-- A measurable random measure and a strongly measurable response give strongly measurable
shot noise at each fixed time, without any integrability assumption. -/
@[fun_prop] theorem _root_.MeasureTheory.StronglyMeasurable.markedShotNoise
    (hg : StronglyMeasurable g) (hN : Measurable N) (t : ℝ) :
    StronglyMeasurable (markedShotNoise g N t) := by
  have hf := hg.comp_measurable ((measurable_fst.const_sub t).prodMk measurable_snd)
  simpa only [markedShotNoise_def, Function.comp_def, ProbabilityTheory.Kernel.coe_mk] using
    hf.integral_kernel (κ := ProbabilityTheory.Kernel.mk N hN)

variable [MeasurableSpace F] [BorelSpace F]

/-- In a second-countable real normed space with its Borel σ-algebra, a measurable
response and a measurable random measure give measurable shot noise at each time. -/
@[fun_prop] theorem _root_.Measurable.markedShotNoise [SecondCountableTopology F]
    (hN : Measurable N) (hg : Measurable g) (t : ℝ) : Measurable (markedShotNoise g N t) :=
  (hg.stronglyMeasurable.markedShotNoise hN t).measurable

/-- For a measurable random measure and a strongly measurable response, the shot-noise
path map is measurable for the product of the Borel σ-algebras on the response space. -/
theorem _root_.Measurable.markedShotNoise_path (hN : Measurable N) (hg : StronglyMeasurable g) :
    Measurable (fun ω t ↦ markedShotNoise g N t ω) :=
  Measurable.of_eval fun t ↦ (hg.markedShotNoise hN t).measurable

end Measurability

variable [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ × E)}
  {ν : Measure E} {r : ℝ≥0} {g : ℝ × E → F}

/-- The map `(s, m) ↦ (t - s, m)`, time reversal followed by translation by `t`, preserves the
product of Lebesgue measure and any mark measure. -/
theorem measurePreserving_sub_left_mark (ν : Measure E) (t : ℝ) :
    MeasurePreserving (fun p : ℝ × E ↦ (t - p.1, p.2)) (volume.prod ν) (volume.prod ν) :=
  (volume.measurePreserving_sub_left t).prodMap_of_sfinite_imp (.id ν) id

/-- The integral of the product of two reflected translates of `g`, at the times `s` and `t`, is
the integral of the product of `g` with its translate by `t - s`. -/
theorem integral_sub_left_mark_mul_sub_left_mark {R : Type*} [NonUnitalNormedRing R]
    [NormedSpace ℝ R] (g : ℝ × E → R) (s t : ℝ) :
    ∫ p, g (s - p.1, p.2) * g (t - p.1, p.2) ∂(volume.prod ν) =
      ∫ p, g p * g (p.1 + (t - s), p.2) ∂(volume.prod ν) := by
  -- The map `(a, m) ↦ (s - a, m)` is a measurable embedding, so no measurability of `g` is used.
  have he : MeasurableEmbedding fun p : ℝ × E ↦ (s - p.1, p.2) := by
    simpa only [Prod.map_def, id_eq] using
      (measurableEmbedding_subLeft s).prodMap (.id (α := E))
  have h := (measurePreserving_sub_left_mark ν s).integral_comp he
    fun p ↦ g p * g (p.1 + (t - s), p.2)
  simpa only [sub_add_sub_cancel'] using h

/-- The integral of the square of a linear combination `∑ⱼ uⱼ g (tⱼ - s, m)` of reflected translates
of a square integrable `g` is `∑ⱼ ∑ₖ uⱼ uₖ ∫ g (a, m) g (a + (tₖ - tⱼ), m)`. -/
theorem integral_sq_sum_mul_sub_left_mark {κ : Type*} [Fintype κ] {g : ℝ × E → ℝ}
    (hg : MemLp g 2 (volume.prod ν)) (t u : κ → ℝ) :
    ∫ p, (∑ j, u j * g (t j - p.1, p.2)) ^ 2 ∂(volume.prod ν) =
      ∑ j, ∑ k, u j * u k * ∫ p, g p * g (p.1 + (t k - t j), p.2) ∂(volume.prod ν) := by
  have hmem (j : κ) : MemLp (fun p : ℝ × E ↦ g (t j - p.1, p.2)) 2 (volume.prod ν) :=
    hg.comp_measurePreserving (measurePreserving_sub_left_mark ν (t j))
  -- The square is the quadratic form of the matrix `u uᵀ`.
  have key := integral_dotProduct_mulVec (μ := volume.prod ν) (Matrix.vecMulVec u u)
    (F := fun (p : ℝ × E) j ↦ g (t j - p.1, p.2)) (G := fun (p : ℝ × E) j ↦ g (t j - p.1, p.2))
    fun j k ↦ (hmem j).integrable_mul (hmem k)
  simp only [Matrix.vecMulVec_mulVec, Matrix.vecMulVec_apply,
    integral_sub_left_mark_mul_sub_left_mark] at key
  rw [← key]
  congr with p
  rw [op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm _ u, ← sq, dotProduct]

private theorem integrable_and_integral_markedShotNoise
    (hN : AEMeasurable N P) (hΛ : Measure.intensity P N = r • volume.prod ν)
    (hg : Integrable g (volume.prod ν)) (t : ℝ) :
    Integrable (markedShotNoise g N t) P ∧
      ∫ ω, markedShotNoise g N t ω ∂P = r • ∫ p, g p ∂(volume.prod ν) := by
  have hT := (measurePreserving_sub_left_mark ν t).hasLaw
  have hf := (hT.integrable_comp hg).smul_measure_nnreal (c := r)
  have heq := hT.integral_comp hg.aestronglyMeasurable
  simp only [Function.comp_def] at hf heq
  rw [← hΛ] at hf
  rw [markedShotNoise_def]
  refine ⟨Measure.integrable_integral_intensity hN hf, ?_⟩
  rw [← Measure.integral_intensity hN hf, hΛ, integral_smul_nnreal_measure]
  exact congrArg (r • ·) heq

/-- For an almost everywhere measurable random measure of intensity `r • volume.prod ν`,
a response integrable against `volume.prod ν` gives integrable marked shot noise at every time. -/
theorem _root_.AEMeasurable.integrable_markedShotNoise
    (hN : AEMeasurable N P) (hΛ : Measure.intensity P N = r • volume.prod ν)
    (hg : Integrable g (volume.prod ν)) (t : ℝ) :
    Integrable (markedShotNoise g N t) P :=
  (integrable_and_integral_markedShotNoise hN hΛ hg t).1

/-- Campbell's formula for marked shot noise. If `N` is almost everywhere measurable with
intensity `r • volume.prod ν` and `g` is integrable against `volume.prod ν`, the integral of the
signal against `P` is independent of the observation time. -/
theorem _root_.AEMeasurable.integral_markedShotNoise
    (hN : AEMeasurable N P) (hΛ : Measure.intensity P N = r • volume.prod ν)
    (hg : Integrable g (volume.prod ν)) (t : ℝ) :
    ∫ ω, markedShotNoise g N t ω ∂P = r • ∫ p, g p ∂(volume.prod ν) :=
  (integrable_and_integral_markedShotNoise hN hΛ hg t).2

/-- Campbell's formula for the separable response `(s, m) ↦ k s • a m`, a real time profile `k`
scaling the amplitude `a m` carried by the mark, which may take values in any real normed space.
If `N` is almost everywhere measurable with intensity `r • volume.prod ν` for an s-finite `ν`, `k`
is integrable and `a` is integrable against `ν`, the integral of the signal against `P` is
`r • ((∫ k) • ∫ a dν)` at every time. -/
theorem _root_.AEMeasurable.integral_markedShotNoise_smul_prod [SFinite ν] {k : ℝ → ℝ}
    {a : E → F} (hN : AEMeasurable N P) (hΛ : Measure.intensity P N = r • volume.prod ν)
    (hk : Integrable k) (ha : Integrable a ν) (t : ℝ) :
    ∫ ω, markedShotNoise (fun p ↦ k p.1 • a p.2) N t ω ∂P = r • ((∫ s, k s) • ∫ m, a m ∂ν) := by
  rw [hN.integral_markedShotNoise hΛ (hk.smul_prod ha) t, integral_prod_smul]

end TauCeti.Probability
