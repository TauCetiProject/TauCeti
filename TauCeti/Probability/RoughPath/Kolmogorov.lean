/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import TauCeti.Analysis.RoughPath.HolderRoughPath
import TauCeti.Analysis.RoughPath.StepTwoGroup
import TauCeti.Probability.Process.Kolmogorov.Chentsov

/-!
# The Kolmogorov criterion for rough paths

Let `X` be a process with values in `ℝ^d` and `XX` a two-parameter process with values in
`ℝ^d ⊗ ℝ^d`, related by Chen's relation. If the moments of the increments satisfy
`E ‖X t - X s‖ ^ q ≤ C (t - s) ^ (β q)` and `E ‖XX s t‖ ^ (q / 2) ≤ C (t - s) ^ (β q)` on `[0, T]`
with `β > 1 / q`, then `(X, XX)` has a modification whose sample paths are `α`-Hölder rough paths
for every `α ∈ (0, β - 1 / q)`. This is the criterion by which random rough paths, such as the
lifts of Brownian motion and of Gaussian processes, are constructed.

The proof regards `(X, XX)` as a process in the step-2 group `RoughPath.StepTwoGroup d` with its
homogeneous distance: there the two moment bounds become the single Kolmogorov condition of
exponents `q` and `β q`, and the Kolmogorov–Chentsov theorem applies.

## Main results

* `TauCeti.exists_modification_isHolderRoughPath`: the Kolmogorov criterion for rough paths.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, Theorem 3.1,
  p. 40.
* P. K. Friz and N. B. Victoir, *Multidimensional Stochastic Processes as Rough Paths*, Cambridge
  University Press, 2010, Theorem A.12, p. 583.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

open RoughPath

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {q β C T : ℝ}

/-- The `q`-th power of the homogeneous norm of `(a, A)` is at most
`2 ^ q (‖a‖ ^ q + ‖A‖ ^ (q / 2))`. -/
private theorem enorm_rpow_le (hq : 0 ≤ q) (g : StepTwoGroup d) :
    ‖g‖ₑ ^ q ≤ 2 ^ q * (‖g.level₁‖ₑ ^ q + ‖g.level₂‖ₑ ^ (q / 2)) := by
  have hle : ‖g‖ₑ ≤ ‖g.level₁‖ₑ + ‖g.level₂‖ₑ ^ (1 / 2 : ℝ) := by
    rw [← ofReal_norm', ← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_add (norm_nonneg _) (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal g.norm_le_add_sqrt
  have hsq : ‖g.level₂‖ₑ ^ (q / 2) = (‖g.level₂‖ₑ ^ (1 / 2 : ℝ)) ^ q := by
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  rw [hsq]
  exact (ENNReal.rpow_le_rpow hle hq).trans
    (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hq)

/-- The two moment bounds of the Kolmogorov criterion give a moment bound for the homogeneous
distance of the associated path in the step-2 group. -/
private theorem lintegral_edist_stepTwoPath_le (hq : 0 ≤ q)
    {X : ℝ → Ω → Vec d} {XX : ℝ → ℝ → Ω → Ten2 d} {s t : ℝ}
    (hXm : AEMeasurable (fun ω ↦ X t ω - X s ω) P)
    (hchen : ∀ᵐ ω ∂P, XX 0 t ω = XX 0 s ω + XX s t ω + outer (X s ω - X 0 ω) (X t ω - X s ω))
    (hX : ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal (C * (t - s) ^ (β * q)))
    (hXX : ∫⁻ ω, ‖XX s t ω‖ₑ ^ (q / 2) ∂P ≤ ENNReal.ofReal (C * (t - s) ^ (β * q))) :
    ∫⁻ ω, edist (stepTwoPath (X · ω) (XX · · ω) s) (stepTwoPath (X · ω) (XX · · ω) t) ^ q ∂P ≤
      2 ^ q * (2 * ENNReal.ofReal (C * (t - s) ^ (β * q))) := by
  calc ∫⁻ ω, edist (stepTwoPath (X · ω) (XX · · ω) s) (stepTwoPath (X · ω) (XX · · ω) t) ^ q ∂P
      ≤ ∫⁻ ω, 2 ^ q * (‖X t ω - X s ω‖ₑ ^ q + ‖XX s t ω‖ₑ ^ (q / 2)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hchen] with ω hω
        rw [eDist_eq_eNorm_inv_mul, inv_stepTwoPath_mul_stepTwoPath (X := (X · ω)) hω]
        exact enorm_rpow_le hq _
    _ = 2 ^ q * (∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ q ∂P + ∫⁻ ω, ‖XX s t ω‖ₑ ^ (q / 2) ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq (by simp)),
          lintegral_add_left' (hXm.eNorm.pow_const q)]
    _ ≤ _ := by
        rw [two_mul (ENNReal.ofReal _)]
        gcongr

/-- Stopping the associated path in the step-2 group at time `T` gives a process on `ℝ≥0` that
satisfies the Kolmogorov condition with exponents `q` and `β q`. -/
private theorem isAEKolmogorovProcess_stepTwoPath (hq : 0 < q) (hβ : 0 < β) (hT : 0 ≤ T)
    {X : ℝ → Ω → Vec d} {XX : ℝ → ℝ → Ω → Ten2 d}
    (hXm : ∀ t ∈ Icc 0 T, AEMeasurable (X t) P)
    (hXXm : ∀ t ∈ Icc 0 T, AEMeasurable (XX 0 t) P)
    (hchen : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
      XX s t ω = XX s u ω + XX u t ω + outer (X u ω - X s ω) (X t ω - X u ω))
    (hX : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal (C * (t - s) ^ (β * q)))
    (hXX : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ∫⁻ ω, ‖XX s t ω‖ₑ ^ (q / 2) ∂P ≤ ENNReal.ofReal (C * (t - s) ^ (β * q))) :
    IsAEKolmogorovProcess
      (fun (t : ℝ≥0) ω ↦ stepTwoPath (X · ω) (XX · · ω) (min (t : ℝ) T)) P q (β * q)
      (2 ^ q * (2 * C.toNNReal)) := by
  borelize (StepTwoGroup d)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hmem (t : ℝ≥0) : min (t : ℝ) T ∈ Icc 0 T := ⟨le_min t.coe_nonneg hT, min_le_right _ _⟩
  have hm (t : ℝ≥0) :
      AEMeasurable (fun ω ↦ stepTwoPath (X · ω) (XX · · ω) (min (t : ℝ) T)) P := by
    have h := (hXXm _ (hmem t)).add (continuous_outer.measurable.comp_aemeasurable
      ((hXm 0 h0).prodMk ((hXm _ (hmem t)).sub (hXm 0 h0))))
    simp only [stepTwoPath_def]
    exact StepTwoGroup.continuous_mk.measurable.comp_aemeasurable ((hXm _ (hmem t)).prodMk h)
  refine ⟨fun t ↦ (hm t).mk _, .mk_of_secondCountableTopology (fun t ↦ (hm t).measurable_mk)
    (fun s t ↦ ?_) hq (by positivity), fun t ↦ (hm t).ae_eq_mk⟩
  wlog hst : s ≤ t generalizing s t
  · simpa only [edist_comm] using this t s (le_of_not_ge hst)
  have hst' : min (s : ℝ) T ≤ min (t : ℝ) T := min_le_min_right T (by exact_mod_cast hst)
  have hsub : min (t : ℝ) T - min (s : ℝ) T ≤ t - s := by
    have : (s : ℝ) ≤ t := by exact_mod_cast hst
    rcases min_cases (t : ℝ) T with h | h <;> rcases min_cases (s : ℝ) T with h' | h' <;> linarith
  calc ∫⁻ ω, edist ((hm s).mk _ ω) ((hm t).mk _ ω) ^ q ∂P
      = ∫⁻ ω, edist (stepTwoPath (X · ω) (XX · · ω) (min (s : ℝ) T))
          (stepTwoPath (X · ω) (XX · · ω) (min (t : ℝ) T)) ^ q ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [(hm s).ae_eq_mk, (hm t).ae_eq_mk] with ω h₁ h₂
        rw [h₁, h₂]
    _ ≤ 2 ^ q * (2 * ENNReal.ofReal (C * (min (t : ℝ) T - min (s : ℝ) T) ^ (β * q))) :=
        lintegral_edist_stepTwoPath_le hq.le ((hXm _ (hmem t)).sub (hXm _ (hmem s)))
          (hchen 0 h0 _ (hmem s) _ (hmem t)) (hX _ _ (hmem s).1 hst' (hmem t).2)
          (hXX _ _ (hmem s).1 hst' (hmem t).2)
    _ ≤ 2 ^ q * (2 * (C.toNNReal * edist s t ^ (β * q))) := by
        gcongr
        rw [ENNReal.ofReal_mul' (Real.rpow_nonneg (sub_nonneg.2 hst') _), edist_comm, edist_dist,
          NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst)),
          ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst)) (by positivity)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (sub_nonneg.2 hst') hsub (by positivity))) _
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hq.le]
        simp only [ENNReal.coe_ofNat, mul_assoc]

/-- **The Kolmogorov criterion for rough paths** (Friz–Hairer, Theorem 3.1). Let `X` and `XX`
satisfy Chen's relation on `[0, T]`, almost surely for each triple of times, and
`E ‖X t - X s‖ ^ q ≤ C (t - s) ^ (β q)`, `E ‖XX s t‖ ^ (q / 2) ≤ C (t - s) ^ (β q)` for
`0 ≤ s ≤ t ≤ T`, where `q > 0` and `β > 1 / q`. Then there are measurable modifications `X'` of `X`
and `XX'` of `XX` on `[0, T]` such that every sample path of `(X', XX')` is an `α`-Hölder rough
path on `[0, T]`, simultaneously for all `α ∈ (0, β - 1 / q)`.

The measure need not be finite. Only almost everywhere measurability of `X t` and `XX 0 t` is
assumed, for `t ∈ [0, T]`; almost everywhere measurability of `XX s t` for each pair `s, t ∈ [0, T]`
then follows from Chen's relation. -/
theorem exists_modification_isHolderRoughPath (hq : 0 < q) (hβ : 1 / q < β)
    {X : ℝ → Ω → Vec d} {XX : ℝ → ℝ → Ω → Ten2 d}
    (hXm : ∀ t ∈ Icc 0 T, AEMeasurable (X t) P)
    (hXXm : ∀ t ∈ Icc 0 T, AEMeasurable (XX 0 t) P)
    (hchen : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
      XX s t ω = XX s u ω + XX u t ω + outer (X u ω - X s ω) (X t ω - X u ω))
    (hX : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal (C * (t - s) ^ (β * q)))
    (hXX : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ∫⁻ ω, ‖XX s t ω‖ₑ ^ (q / 2) ∂P ≤ ENNReal.ofReal (C * (t - s) ^ (β * q))) :
    ∃ (X' : ℝ → Ω → Vec d) (XX' : ℝ → ℝ → Ω → Ten2 d),
      (∀ t, Measurable (X' t)) ∧ (∀ s t, Measurable (XX' s t)) ∧
      (∀ t ∈ Icc 0 T, X' t =ᵐ[P] X t) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, XX' s t =ᵐ[P] XX s t) ∧
      ∀ ω α, 0 < α → α < β - 1 / q →
        IsHolderRoughPath α T (fun t ↦ X' t ω) (fun s t ↦ XX' s t ω) := by
  rcases lt_or_ge T 0 with hT | hT
  · have hempty (t : ℝ) (ht : t ∈ Icc 0 T) : False := (ht.1.trans ht.2).not_gt hT
    exact ⟨0, 0, fun _ ↦ measurable_const, fun _ _ ↦ measurable_const,
      fun t ht ↦ (hempty t ht).elim, fun s hs ↦ (hempty s hs).elim, fun _ _ _ _ ↦
      ⟨fun s hs ↦ (hempty s hs).elim, ⟨0, fun s hs ↦ (hempty s hs).elim⟩,
        ⟨0, fun s hs ↦ (hempty s hs).elim⟩⟩⟩
  borelize (StepTwoGroup d)
  have hβ₀ : 0 < β := (one_div_pos.2 hq).trans hβ
  have hβq : 1 < β * q := (div_lt_iff₀ hq).1 hβ
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  obtain ⟨Z, hZm, -, hZ, hZh⟩ := (isAEKolmogorovProcess_stepTwoPath hq hβ₀ hT hXm hXXm hchen hX
    hXX).exists_continuous_modification hβq
  -- On `[0, T]` the process `Z` is a modification of the path associated with `(X, XX)`.
  have hZ' (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ ω ∂P, Z t.toNNReal ω = stepTwoPath (X · ω) (XX · · ω) t := by
    filter_upwards [hZ t.toNNReal] with ω hω
    rw [hω, Real.coe_toNNReal t ht.1, min_eq_left ht.2]
  refine ⟨fun t ω ↦ (Z t.toNNReal ω).level₁,
    fun s t ω ↦ ((Z s.toNNReal ω)⁻¹ * Z t.toNNReal ω).level₂,
    fun t ↦ StepTwoGroup.continuous_level₁.measurable.comp (hZm _), fun s t ↦ ?_,
    fun t ht ↦ ?_, fun s hs t ht ↦ ?_, fun ω α hα hαβ ↦ ?_⟩
  · simp only [StepTwoGroup.level₂_inv_mul]
    have h₁ (t : ℝ) : Measurable fun ω ↦ (Z t.toNNReal ω).level₁ :=
      StepTwoGroup.continuous_level₁.measurable.comp (hZm _)
    have h₂ (t : ℝ) : Measurable fun ω ↦ (Z t.toNNReal ω).level₂ :=
      StepTwoGroup.continuous_level₂.measurable.comp (hZm _)
    exact ((h₂ t).sub (h₂ s)).sub
      (continuous_outer.measurable.comp ((h₁ s).prodMk ((h₁ t).sub (h₁ s))))
  · filter_upwards [hZ' t ht] with ω hω
    rw [hω, level₁_stepTwoPath]
  · filter_upwards [hZ' s hs, hZ' t ht, hchen 0 h0 s hs t ht] with ω h₁ h₂ h₃
    rw [h₁, h₂, inv_stepTwoPath_mul_stepTwoPath (X := (X · ω)) h₃]
  · have hαq : ((α.toNNReal : ℝ≥0) : ℝ) < (β * q - 1) / q := by
      rwa [Real.coe_toNNReal α hα.le, sub_div, mul_div_cancel_right₀ _ hq.ne']
    obtain ⟨K, hK⟩ := hZh ω α.toNNReal hαq T.toNNReal
    refine isHolderRoughPath_of_dist_le (Z := fun t ↦ Z t.toNNReal ω) (C := K)
      fun s hs t ht ↦ ?_
    have h := hK.dist_le (Real.toNNReal_le_toNNReal hs.2) (Real.toNNReal_le_toNNReal ht.2)
    rwa [NNReal.dist_eq, Real.coe_toNNReal s hs.1, Real.coe_toNNReal t ht.1,
      Real.coe_toNNReal α hα.le, abs_sub_comm] at h

end TauCeti
