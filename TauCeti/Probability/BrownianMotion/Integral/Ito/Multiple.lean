/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.Probability.BrownianMotion.Integral.Ito.Formula
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.TimeIntegral

/-!
# Multiple Itô integrals

A list of indices specifies successive integrations of a real process, in order from the
innermost to the outermost integral. The index zero means Lebesgue integration in time,
and a successor index selects a Brownian coordinate. At a stochastic step one uses a
predictable representative of the preceding process on each finite time horizon.

Strongly progressive processes with almost surely continuous paths admit multiple integrals
with the same regularity. The integrals are unique up to indistinguishability. Only the
coordinates selected by the list need to be filtered Brownian motions. These coordinates
may be dependent.

## References

* P. E. Kloeden and E. Platen, *Numerical Solution of Stochastic Differential Equations*,
  Springer, 1992, §5.2 and §10.3, (3.6).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ} {g I J : ℝ≥0 → Ω → ℝ} {α : List (Fin (m + 1))}

/-- `IsMultipleItoIntegral ℱ P W g α I` means that `I` is the multiple integral of `g` with
multi-index `α`. The last index gives the outermost integration: zero selects time integration
over `(0,t]`, and `j.succ` selects Itô integration against `W j`. -/
inductive IsMultipleItoIntegral (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (g : ℝ≥0 → Ω → ℝ) :
    List (Fin (m + 1)) → (ℝ≥0 → Ω → ℝ) → Prop
  | nil {I : ℝ≥0 → Ω → ℝ} (hI : I ≡ᵐ[P] g) : IsMultipleItoIntegral ℱ P W g [] I
  | time {α : List (Fin (m + 1))} {K I : ℝ≥0 → Ω → ℝ} (hK : IsMultipleItoIntegral ℱ P W g α K)
      (hInt : ∀ᵐ ω ∂P, ∀ T, Integrable (K · ω) (timeMeasure T))
      (hI : I ≡ᵐ[P] fun t ω ↦ ∫ s, K s ω ∂timeMeasure t) :
      IsMultipleItoIntegral ℱ P W g (α ++ [0]) I
  | noise {α : List (Fin (m + 1))} {K H I : ℝ≥0 → Ω → ℝ} (j : Fin m)
      (hK : IsMultipleItoIntegral ℱ P W g α K)
      (hH : ∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P] Function.uncurry K)
      (hI : IsItoIntegral ℱ P (W j) H I) :
      IsMultipleItoIntegral ℱ P W g (α ++ [j.succ]) I

namespace IsMultipleItoIntegral

/-- The empty multi-index leaves the integrand unchanged up to indistinguishability. -/
@[simp] theorem nil_iff : IsMultipleItoIntegral ℱ P W g [] I ↔ I ≡ᵐ[P] g := by
  refine ⟨fun h ↦ ?_, .nil⟩
  generalize he : ([] : List (Fin (m + 1))) = β at h
  cases h with
  | nil hI => exact hI
  | time => simp at he
  | noise => simp at he

/-- A final time index means the accumulated time integral of a locally integrable preceding
multiple integral. -/
theorem append_zero_iff :
    IsMultipleItoIntegral ℱ P W g (α ++ [0]) I ↔
      ∃ K, IsMultipleItoIntegral ℱ P W g α K ∧
        (∀ᵐ ω ∂P, ∀ T, Integrable (K · ω) (timeMeasure T)) ∧
        (I ≡ᵐ[P] fun t ω ↦ ∫ s, K s ω ∂timeMeasure t) := by
  constructor
  · intro h
    generalize he : α ++ [0] = β at h
    cases h with
    | nil => simp at he
    | time hK hInt hI =>
      obtain ⟨rfl, _⟩ := List.append_singleton_inj.mp he
      exact ⟨_, hK, hInt, hI⟩
    | noise j =>
      have hj := (List.append_singleton_inj.mp he).2
      exact (Fin.succ_ne_zero j hj.symm).elim
  · rintro ⟨K, hK, hInt, hI⟩
    exact .time hK hInt hI

/-- A final noise index means Itô integration of a predictable representative of the preceding
multiple integral. -/
theorem append_succ_iff (j : Fin m) :
    IsMultipleItoIntegral ℱ P W g (α ++ [j.succ]) I ↔
      ∃ K H, IsMultipleItoIntegral ℱ P W g α K ∧
        (∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P] Function.uncurry K) ∧
        IsItoIntegral ℱ P (W j) H I := by
  constructor
  · intro h
    generalize he : α ++ [j.succ] = β at h
    cases h with
    | nil => simp at he
    | time =>
      exact (Fin.succ_ne_zero j (List.append_singleton_inj.mp he).2).elim
    | noise k hK hH hI =>
      obtain ⟨rfl, hj⟩ := List.append_singleton_inj.mp he
      obtain rfl := Fin.succ_injective _ hj
      exact ⟨_, _, hK, hH, hI⟩
  · rintro ⟨K, H, hK, hH, hI⟩
    exact .noise j hK hH hI

/-- Indistinguishable versions of a multiple integral satisfy the same specification. -/
theorem congr (hI : IsMultipleItoIntegral ℱ P W g α I) (hIJ : I ≡ᵐ[P] J) :
    IsMultipleItoIntegral ℱ P W g α J := by
  cases hI with
  | nil h => exact .nil (hIJ.symm.trans h)
  | time hK hInt h => exact .time hK hInt (hIJ.symm.trans h)
  | noise j hK hH h => exact .noise j hK hH (h.congr hIJ)

/-- A multiple integral has almost surely continuous paths when the original integrand does. -/
theorem ae_continuous (hI : IsMultipleItoIntegral ℱ P W g α I)
    (hg : ∀ᵐ ω ∂P, Continuous (g · ω)) : ∀ᵐ ω ∂P, Continuous (I · ω) := by
  cases hI with
  | nil h =>
    filter_upwards [h, hg] with ω hω hc
    exact hc.congr (fun t ↦ (hω t).symm)
  | time hK hInt h =>
    filter_upwards [hInt, h] with ω hIntω hω
    simp only [timeMeasure_eq_nnvolume_restrict] at hIntω hω
    exact (continuous_integral_Ioc hIntω).congr (fun t ↦ (hω t).symm)
  | noise j hK hH h => exact h.ae_continuous

end IsMultipleItoIntegral

/-- A strongly progressive integrand with almost surely continuous paths has a strongly
progressive, almost surely continuous multiple Itô integral. Each coordinate used in the
multi-index is a filtered pre-Brownian motion with almost surely continuous paths. -/
theorem exists_isMultipleItoIntegral
    (hW : ∀ j : Fin m, j.succ ∈ α → IsFilteredPreBrownianReal ℱ (W j) P)
    (hWc : ∀ j : Fin m, j.succ ∈ α → ∀ᵐ ω ∂P, Continuous (W j · ω))
    (hg : IsStronglyProgressive ℱ g) (hgc : ∀ᵐ ω ∂P, Continuous (g · ω)) :
    ∃ I, IsMultipleItoIntegral ℱ P W g α I ∧ IsStronglyProgressive ℱ I ∧
      ∀ᵐ ω ∂P, Continuous (I · ω) := by
  induction α using List.reverseRecOn with
  | nil => exact ⟨g, .nil .rfl, hg, hgc⟩
  | append_singleton α k ih =>
    obtain ⟨K, hK, hKp, hKc⟩ := ih
      (fun j hj ↦ hW j (List.mem_append_left _ hj))
      (fun j hj ↦ hWc j (List.mem_append_left _ hj))
    cases k using Fin.cases with
    | zero =>
      have hInt : ∀ᵐ ω ∂P, ∀ T, Integrable (K · ω) (timeMeasure T) :=
        hKc.mono fun ω hω T ↦ (hω.memLp_timeMeasure 1 T).integrable le_rfl
      have hI : IsMultipleItoIntegral ℱ P W g (α ++ [0])
          (fun t ω ↦ ∫ s, K s ω ∂timeMeasure t) := .time hK hInt .rfl
      exact ⟨_, hI, by simpa only [timeMeasure_eq_nnvolume_restrict] using
        hKp.integral_Ioc nnvolume 0, hI.ae_continuous hgc⟩
    | succ j =>
      have hj : j.succ ∈ α ++ [j.succ] := List.mem_append_right _ (by simp)
      obtain ⟨H, I, _, hH, hI, hIp, _⟩ :=
        (hW j hj).exists_isItoIntegral_of_isStronglyProgressive (hWc j hj) hKp
          (hKc.mono fun ω hω T ↦ hω.memLp_timeMeasure 2 T)
      exact ⟨I, .noise j hK hH hI, hIp, hI.ae_continuous⟩

/-- Multiple Itô integrals of the same process and multi-index are indistinguishable against
filtered pre-Brownian coordinates. -/
theorem isMultipleItoIntegral_unique
    (hW : ∀ j : Fin m, j.succ ∈ α → IsFilteredPreBrownianReal ℱ (W j) P)
    (hI : IsMultipleItoIntegral ℱ P W g α I) (hJ : IsMultipleItoIntegral ℱ P W g α J) :
    I ≡ᵐ[P] J := by
  induction α using List.reverseRecOn generalizing I J with
  | nil =>
    exact (IsMultipleItoIntegral.nil_iff.mp hI).trans (IsMultipleItoIntegral.nil_iff.mp hJ).symm
  | append_singleton α k ih =>
    have hW' : ∀ j : Fin m, j.succ ∈ α → IsFilteredPreBrownianReal ℱ (W j) P :=
      fun j hj ↦ hW j (List.mem_append_left _ hj)
    cases k using Fin.cases with
    | zero =>
      obtain ⟨K, hK, _, hIK⟩ := IsMultipleItoIntegral.append_zero_iff.mp hI
      obtain ⟨L, hL, _, hJL⟩ := IsMultipleItoIntegral.append_zero_iff.mp hJ
      filter_upwards [hIK, hJL, ih hW' hK hL] with ω h₁ h₂ h₃ t
      simp only [h₁, h₂, h₃]
    | succ j =>
      obtain ⟨K, H, hK, hHK, hIH⟩ := (IsMultipleItoIntegral.append_succ_iff j).mp hI
      obtain ⟨L, G, hL, hGL, hJG⟩ := (IsMultipleItoIntegral.append_succ_iff j).mp hJ
      refine hIH.indist_of_ae_eq (hW j (List.mem_append_right _ (by simp))) (fun T ↦ ?_) hJG
      exact (hHK T).trans (((ih hW' hK hL).ae_eq_uncurry (timeMeasure T)).trans (hGL T).symm)

/-- A single time integration of the constant one gives elapsed time. -/
theorem isMultipleItoIntegral_singleton_zero_one :
    IsMultipleItoIntegral ℱ P W (fun _ _ ↦ 1) [0] (fun t _ ↦ (t : ℝ)) := by
  refine .time (α := []) (.nil .rfl) (ae_of_all _ fun _ _ ↦ integrable_const _) ?_
  exact ae_of_all _ fun _ t ↦ by simp [Measure.real]

/-- Integrating the constant one against a single continuous coordinate starting at zero
gives that coordinate. -/
theorem isMultipleItoIntegral_singleton_succ_one (j : Fin m)
    (hW₀ : W j 0 =ᵐ[P] 0) (hWc : ∀ᵐ ω ∂P, Continuous (W j · ω)) :
    IsMultipleItoIntegral ℱ P W (fun _ _ ↦ 1) [j.succ] (W j) := by
  refine .noise (α := []) j (.nil .rfl) (fun _ ↦ .rfl) ?_
  simpa only [one_mul] using
    IsItoIntegral.const hWc hW₀
      (stronglyMeasurable_const (b := (1 : ℝ)))

/-- The double Itô integral of one against the same coordinate is half of the compensated
Brownian square. The identity holds simultaneously at all times. -/
theorem isMultipleItoIntegral_repeated (j : Fin m)
    (hW : IsFilteredPreBrownianReal ℱ (W j) P)
    (hWc : ∀ᵐ ω ∂P, Continuous (W j · ω))
    (hI : IsMultipleItoIntegral ℱ P W (fun _ _ ↦ 1) [j.succ, j.succ] I) :
    I ≡ᵐ[P] fun t ω ↦ ((W j t ω) ^ 2 - t) / 2 := by
  refine isMultipleItoIntegral_unique ?_ hI ?_
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hk
    obtain rfl := Fin.succ_injective _ hk
    exact hW
  obtain ⟨B, hBpred, hB, hBf, hBW⟩ :=
    hW.exists_isStronglyPredictable_isBrownianReal_indist hWc
  have hdiff : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := by fun_prop
  have hd : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by
    ext x
    simp
  obtain ⟨K, hK, _, _, hKformula⟩ := hBf.exists_isItoIntegral_ito_formula hB.cont hdiff
    (by simpa only [hd] using hBpred.const_mul 2)
  have hK' : IsItoIntegral ℱ P (W j) B ((1 / 2 : ℝ) • K) := by
    rw [hd] at hK
    convert (hK.smul (1 / 2 : ℝ)).congr_integrator hBW.ae_eq_eval using 1
    ext t ω
    simp
  have hsingle := isMultipleItoIntegral_singleton_succ_one (ℱ := ℱ) j
    hW.eval_zero_ae_eq_zero hWc
  refine .noise (α := [j.succ]) j hsingle
    (fun T ↦ hBW.ae_eq_uncurry (timeMeasure T)) (hK'.congr ?_)
  filter_upwards [hKformula, hBW] with ω hKω hBWω t
  have hh := hKω t
  simp [Measure.real, hBWω] at hh
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

end TauCeti.Probability
