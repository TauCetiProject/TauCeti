/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Integral.Ito.Square
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.TimeIntegral

/-!
# Multiple Itô integrals

Let `W j`, `j : Fin m`, be real processes. A multi-index is a list `α : List (Fin (m + 1))`, whose
component `0` stands for integration in time and whose component `j.succ` stands for integration
against `W j`. The multiple Itô integral `I_α[g]` of a process `g` over `(0, t]` is defined by
recursion on the last component of `α`, which is the outermost integration:

* `I_[][g] t = g t`;
* `I_(α ++ [0])[g] t = ∫_(0,t] I_α[g] s ds`;
* `I_(α ++ [j.succ])[g] t = ∫_(0,t] I_α[g] s dW j s`, an Itô integral.

Like the Itô integral, a multiple Itô integral is determined only up to indistinguishability, so
it is described by a predicate `IsMultipleItoIntegral ℱ P W g α J`. The integrand of an Itô
integral has to be predictable; at each noise step the integral of `α` may be replaced by a
predictable process that agrees with it almost everywhere on each `(0, T] × Ω`.

For a nonempty multi-index the outermost integration produces continuous paths, so every multiple
Itô integral of a nonempty multi-index has almost surely continuous paths. If `g` is strongly
progressive with almost surely continuous paths and the processes `W j` are pre-Brownian motions
relative to the filtration with almost surely continuous paths, then `I_α[g]` exists for every `α`
and may be chosen strongly progressive. Such a version is again an admissible integrand: its paths
are locally integrable in time, and it has a predictable representative with an Itô integral.

## Main definitions

* `TauCeti.Probability.IsMultipleItoIntegral ℱ P W g α J`: `J` is a version of `I_α[g]`.

## Main results

* `TauCeti.Probability.isMultipleItoIntegral_concat_zero_iff`,
  `TauCeti.Probability.isMultipleItoIntegral_concat_succ_iff`: the last integration step.
* `TauCeti.Probability.isMultipleItoIntegral_unique`,
  `TauCeti.Probability.IsMultipleItoIntegral.congr`: the multiple integral is determined exactly
  up to indistinguishability.
* `TauCeti.Probability.IsMultipleItoIntegral.ae_continuous_of_ne_nil`,
  `TauCeti.Probability.IsMultipleItoIntegral.ae_continuous`: almost sure path continuity.
* `TauCeti.Probability.exists_isMultipleItoIntegral`: existence of a strongly progressive multiple
  Itô integral with almost surely continuous paths.
* `TauCeti.Probability.isMultipleItoIntegral_one_zero_iff`: `I_(0)[1] t = t`.
* `TauCeti.Probability.isMultipleItoIntegral_one_succ_iff`: `I_(j)[1] t = W j t`.
* `TauCeti.Probability.isMultipleItoIntegral_repeated`:
  `I_(j,j)[1] t = (W j t ^ 2 - t) / 2`.

## References

* P. E. Kloeden, E. Platen, *Numerical Solution of Stochastic Differential Equations*, Springer,
  1992, §5.2, (2.1)–(2.6), pp. 167–168, and (3.6), p. 347.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.D, for the existence of the Itô integral used at each noise step.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ}
  {W : Fin m → ℝ≥0 → Ω → ℝ} {g J J' : ℝ≥0 → Ω → ℝ} {α : List (Fin (m + 1))} {j : Fin m}

/-- `IsMultipleItoIntegral ℱ P W g α J` says that `J` is a version of the **multiple Itô integral**
`I_α[g]` against the processes `W j`, where the component `0` of the multi-index `α` is integration
in time and the component `j.succ` is integration against `W j`. For the empty multi-index, `J` is
`g`. For `α ++ [0]`, `J t = ∫_(0,t] K s ds`, where `K` is an integral of `α` with almost surely
locally integrable paths. For `α ++ [j.succ]`, `J` is an Itô integral against `W j` of a
predictable process that agrees with an integral `K` of `α` almost everywhere on each
`(0, T] × Ω`. Equalities of processes hold for all times outside one null set. -/
inductive IsMultipleItoIntegral (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (g : ℝ≥0 → Ω → ℝ) :
    List (Fin (m + 1)) → (ℝ≥0 → Ω → ℝ) → Prop
  /-- The integral for the empty multi-index is `g`. -/
  | nil (J : ℝ≥0 → Ω → ℝ) (hJ : J ≡ᵐ[P] g) : IsMultipleItoIntegral ℱ P W g [] J
  /-- The component `0` is integration in time. -/
  | time (α : List (Fin (m + 1))) (K J : ℝ≥0 → Ω → ℝ) (hK : IsMultipleItoIntegral ℱ P W g α K)
      (hint : ∀ᵐ ω ∂P, ∀ T, Integrable (fun s ↦ K s ω) (timeMeasure T))
      (hJ : J ≡ᵐ[P] fun t ω ↦ ∫ s, K s ω ∂timeMeasure t) :
      IsMultipleItoIntegral ℱ P W g (α ++ [0]) J
  /-- The component `j.succ` is Itô integration against `W j`. -/
  | noise (α : List (Fin (m + 1))) (j : Fin m) (K H J : ℝ≥0 → Ω → ℝ)
      (hK : IsMultipleItoIntegral ℱ P W g α K)
      (hH : ∀ T, Function.uncurry K =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
      (hJ : IsItoIntegral ℱ P (W j) H J) :
      IsMultipleItoIntegral ℱ P W g (α ++ [j.succ]) J

/-! ### The recursion -/

/-- The multiple Itô integral for the empty multi-index is the integrand. -/
@[simp]
theorem isMultipleItoIntegral_nil_iff : IsMultipleItoIntegral ℱ P W g [] J ↔ J ≡ᵐ[P] g := by
  refine ⟨fun h ↦ ?_, .nil J⟩
  generalize hβ : ([] : List (Fin (m + 1))) = β at h
  cases h with
  | nil _ hJ => exact hJ
  | time => simp at hβ
  | noise => simp at hβ

/-- A multiple Itô integral for `α ++ [0]` is a time integral of one for `α`. -/
theorem isMultipleItoIntegral_concat_zero_iff :
    IsMultipleItoIntegral ℱ P W g (α ++ [0]) J ↔ ∃ K, IsMultipleItoIntegral ℱ P W g α K ∧
      (∀ᵐ ω ∂P, ∀ T, Integrable (fun s ↦ K s ω) (timeMeasure T)) ∧
      J ≡ᵐ[P] fun t ω ↦ ∫ s, K s ω ∂timeMeasure t := by
  refine ⟨fun h ↦ ?_, fun ⟨K, hK, hint, hJ⟩ ↦ .time α K J hK hint hJ⟩
  generalize hβ : α ++ [0] = β at h
  cases h with
  | nil => simp at hβ
  | time α' K _ hK hint hJ =>
    obtain ⟨rfl, -⟩ := List.append_singleton_inj.1 hβ
    exact ⟨K, hK, hint, hJ⟩
  | noise α' j => exact absurd (List.append_singleton_inj.1 hβ).2.symm (Fin.succ_ne_zero j)

/-- A multiple Itô integral for `α ++ [j.succ]` is an Itô integral against `W j` of a predictable
process that agrees with one for `α` almost everywhere on each `(0, T] × Ω`. -/
theorem isMultipleItoIntegral_concat_succ_iff :
    IsMultipleItoIntegral ℱ P W g (α ++ [j.succ]) J ↔ ∃ K H, IsMultipleItoIntegral ℱ P W g α K ∧
      (∀ T, Function.uncurry K =ᵐ[(timeMeasure T).prod P] Function.uncurry H) ∧
      IsItoIntegral ℱ P (W j) H J := by
  refine ⟨fun h ↦ ?_, fun ⟨K, H, hK, hH, hJ⟩ ↦ .noise α j K H J hK hH hJ⟩
  generalize hβ : α ++ [j.succ] = β at h
  cases h with
  | nil => simp at hβ
  | time => exact absurd (List.append_singleton_inj.1 hβ).2 (Fin.succ_ne_zero j)
  | noise α' j' K H _ hK hH hJ =>
    obtain ⟨rfl, hj⟩ := List.append_singleton_inj.1 hβ
    obtain rfl := Fin.succ_injective _ hj
    exact ⟨K, H, hK, hH, hJ⟩

/-! ### Uniqueness up to indistinguishability -/

/-- A multiple Itô integral may be replaced by any indistinguishable process. -/
theorem IsMultipleItoIntegral.congr (hJ : IsMultipleItoIntegral ℱ P W g α J) (h : J ≡ᵐ[P] J') :
    IsMultipleItoIntegral ℱ P W g α J' := by
  cases hJ with
  | nil _ hJ => exact .nil _ (h.symm.trans hJ)
  | time α K _ hK hint hJ => exact .time α K _ hK hint (h.symm.trans hJ)
  | noise α j K H _ hK hH hJ => exact .noise α j K H _ hK hH (hJ.congr h)

/-- **Uniqueness of multiple Itô integrals.** If `W j` is a pre-Brownian motion relative to the
filtration for every `j` whose component `j.succ` occurs in `α`, then two multiple Itô integrals
of `g` for `α` are indistinguishable. -/
theorem isMultipleItoIntegral_unique (hW : ∀ j, j.succ ∈ α → IsFilteredPreBrownianReal ℱ (W j) P)
    (hJ : IsMultipleItoIntegral ℱ P W g α J) (hJ' : IsMultipleItoIntegral ℱ P W g α J') :
    J ≡ᵐ[P] J' := by
  induction hJ generalizing J' with
  | nil J hJ => exact hJ.trans (isMultipleItoIntegral_nil_iff.1 hJ').symm
  | time α K J _ _ hJ ih =>
    obtain ⟨K', hK', -, hJ'⟩ := isMultipleItoIntegral_concat_zero_iff.1 hJ'
    filter_upwards [hJ, hJ', ih (fun j hj ↦ hW j (by simp [hj])) hK'] with ω h h' hKK' t
    simp only [h t, h' t, hKK']
  | noise α j K H J _ hH hJ ih =>
    obtain ⟨K', H', hK', hH', hJ'⟩ := isMultipleItoIntegral_concat_succ_iff.1 hJ'
    have hKK' := ih (fun j hj ↦ hW j (by simp [hj])) hK'
    exact IsItoIntegral.indist_of_ae_eq (hW j (by simp))
      (fun T ↦ (hH T).symm.trans ((hKK'.uncurry_ae_eq_prod _).trans (hH' T))) hJ hJ'

/-- The multiple Itô integrals of `g` for `α` are the processes indistinguishable from any one of
them. -/
theorem isMultipleItoIntegral_iff_indist
    (hW : ∀ j, j.succ ∈ α → IsFilteredPreBrownianReal ℱ (W j) P)
    (hJ : IsMultipleItoIntegral ℱ P W g α J) :
    IsMultipleItoIntegral ℱ P W g α J' ↔ J ≡ᵐ[P] J' :=
  ⟨isMultipleItoIntegral_unique hW hJ, hJ.congr⟩

/-! ### Integrals of the constant `1` -/

/-- The time integral of `1` is `I_(0)[1] t = t`. -/
theorem isMultipleItoIntegral_one_zero_iff :
    IsMultipleItoIntegral ℱ P W (fun _ _ ↦ 1) [0] J ↔ J ≡ᵐ[P] fun t _ ↦ (t : ℝ) := by
  have hI : IsMultipleItoIntegral ℱ P W (fun _ _ ↦ 1) [0] fun t _ ↦ (t : ℝ) :=
    .time [] (fun _ _ ↦ 1) _ (.nil _ .rfl) (.of_forall fun _ _ ↦ integrable_const 1)
      (.of_forall fun _ t ↦ by simp [Measure.real])
  rw [isMultipleItoIntegral_iff_indist (fun j hj ↦ by simp at hj) hI]
  exact ⟨.symm, .symm⟩

/-- The single Itô integral of `1` against `W j` is `I_(j)[1] t = W j t`. -/
theorem isMultipleItoIntegral_one_succ_iff (hW : IsFilteredPreBrownianReal ℱ (W j) P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W j · ω)) :
    IsMultipleItoIntegral ℱ P W (fun _ _ ↦ 1) [j.succ] J ↔ J ≡ᵐ[P] W j := by
  have hI : IsMultipleItoIntegral ℱ P W (fun _ _ ↦ 1) [j.succ] (W j) :=
    .noise [] j (fun _ _ ↦ 1) (fun _ _ ↦ 1) _ (.nil _ .rfl) (fun _ ↦ .rfl) (by
      simpa only [one_mul] using
        IsItoIntegral.const (ξ := fun _ ↦ 1) hcont hW.eval_zero_ae_eq_zero stronglyMeasurable_const)
  rw [isMultipleItoIntegral_iff_indist (fun i hi ↦ ?_) hI]
  · exact ⟨.symm, .symm⟩
  · obtain rfl : i = j := by simpa using hi
    exact hW

/-- **The repeated index.** The double Itô integral of `1` against `W j` is
`I_(j,j)[1] t = (W j t ^ 2 - t) / 2`. -/
theorem isMultipleItoIntegral_repeated (hW : IsFilteredPreBrownianReal ℱ (W j) P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W j · ω)) :
    IsMultipleItoIntegral ℱ P W (fun _ _ ↦ 1) [j.succ, j.succ] J ↔
      J ≡ᵐ[P] fun t ω ↦ (W j t ω ^ 2 - t) / 2 := by
  -- `H` is a predictable version of `W j`, the integral for `[j.succ]`
  obtain ⟨H, hH, -, -, hHW⟩ := hW.exists_isStronglyPredictable_isBrownianReal_indist hcont
  have hHW' (T : ℝ≥0) : Function.uncurry H =ᵐ[(timeMeasure T).prod P] Function.uncurry (W j) :=
    hHW.uncurry_ae_eq_prod _
  have hI : IsMultipleItoIntegral ℱ P W (fun _ _ ↦ 1) [j.succ, j.succ]
      fun t ω ↦ (W j t ω ^ 2 - t) / 2 :=
    .noise [j.succ] j (W j) H _ ((isMultipleItoIntegral_one_succ_iff hW hcont).2 .rfl)
      (fun T ↦ (hHW' T).symm) ((hW.isItoIntegral_iff_indist_sq_sub hcont hH hHW').2 .rfl)
  rw [isMultipleItoIntegral_iff_indist (fun i hi ↦ ?_) hI]
  · exact ⟨.symm, .symm⟩
  · obtain rfl : i = j := by simpa using hi
    exact hW

/-! ### Path continuity and existence -/

/-- A multiple Itô integral for a nonempty multi-index has almost surely continuous paths, whatever
the integrand `g`: its outermost integration is either a time integral of a process with almost
surely locally integrable paths or an Itô integral. -/
theorem IsMultipleItoIntegral.ae_continuous_of_ne_nil (hJ : IsMultipleItoIntegral ℱ P W g α J)
    (hα : α ≠ []) : ∀ᵐ ω ∂P, Continuous (J · ω) := by
  cases hJ with
  | nil => exact absurd rfl hα
  | time α K J _ hint hJ =>
    filter_upwards [hint, hJ] with ω hω hJω
    rw [show (J · ω) = fun t ↦ ∫ s, K s ω ∂timeMeasure t from funext hJω]
    exact continuous_integral_timeMeasure hω
  | noise α j K H J _ _ hJ => exact hJ.ae_continuous

/-- A multiple Itô integral of an integrand with almost surely continuous paths has almost surely
continuous paths. -/
theorem IsMultipleItoIntegral.ae_continuous (hJ : IsMultipleItoIntegral ℱ P W g α J)
    (hg : ∀ᵐ ω ∂P, Continuous (g · ω)) : ∀ᵐ ω ∂P, Continuous (J · ω) := by
  rcases eq_or_ne α [] with rfl | hα
  · filter_upwards [isMultipleItoIntegral_nil_iff.1 hJ, hg] with ω hJω hgω
    rwa [show (J · ω) = (g · ω) from funext hJω]
  · exact hJ.ae_continuous_of_ne_nil hα

/-- **Existence of multiple Itô integrals.** Let `g` be strongly progressive with almost surely
continuous paths, and let `W j` be a pre-Brownian motion relative to the filtration with almost
surely continuous paths for every `j` whose component `j.succ` occurs in `α`. Then `g` has a
multiple Itô integral for `α` that is strongly progressive and has almost surely continuous
paths. -/
theorem exists_isMultipleItoIntegral
    (hW : ∀ j, j.succ ∈ α → IsFilteredPreBrownianReal ℱ (W j) P)
    (hWc : ∀ j, j.succ ∈ α → ∀ᵐ ω ∂P, Continuous (W j · ω))
    (hg : IsStronglyProgressive ℱ g) (hgc : ∀ᵐ ω ∂P, Continuous (g · ω)) :
    ∃ J, IsMultipleItoIntegral ℱ P W g α J ∧ IsStronglyProgressive ℱ J ∧
      ∀ᵐ ω ∂P, Continuous (J · ω) := by
  induction α using List.reverseRecOn with
  | nil => exact ⟨g, .nil g .rfl, hg, hgc⟩
  | append_singleton α k ih =>
    obtain ⟨K, hK, hKprog, hKc⟩ := ih (fun j hj ↦ hW j (List.mem_append_left _ hj))
      (fun j hj ↦ hWc j (List.mem_append_left _ hj))
    induction k using Fin.cases with
    | zero =>
      have hJ : IsMultipleItoIntegral ℱ P W g (α ++ [0]) fun t ω ↦ ∫ s, K s ω ∂timeMeasure t :=
        .time α K _ hK (hKc.mono fun ω hω T ↦
          memLp_one_iff_integrable.1 (hω.memLp_timeMeasure 1 T)) .rfl
      refine ⟨_, hJ, ?_, hJ.ae_continuous_of_ne_nil (by simp)⟩
      simpa only [timeMeasure_eq_nnvolume_restrict] using hKprog.integral_Ioc nnvolume 0
    | succ j =>
      have hj : j.succ ∈ α ++ [j.succ] := List.mem_append_right _ (List.mem_singleton_self _)
      obtain ⟨H, I, -, hH, hI, hIprog, -⟩ :=
        (hW j hj).exists_isItoIntegral_of_isStronglyProgressive (hWc j hj) hKprog
          (hKc.mono fun ω hω T ↦ hω.memLp_timeMeasure 2 T)
      exact ⟨I, .noise α j K H I hK (fun T ↦ (hH T).symm) hI, hIprog, hI.ae_continuous⟩

end TauCeti.Probability
