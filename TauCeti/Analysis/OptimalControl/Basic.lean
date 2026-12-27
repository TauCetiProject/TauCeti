/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Piecewise

/-!
# Finite-horizon optimal control problems

A `TauCeti.ControlProblem n m` is a set `U` of control values in `ℝᵐ`, dynamics
`f : ℝⁿ → ℝᵐ → ℝⁿ`, a running cost `L : ℝⁿ → ℝᵐ → ℝ`, a terminal cost `g : ℝⁿ → ℝ` and a terminal
time `T`, where `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`. A control is a measurable function
`α : ℝ → ℝᵐ` with values in `U`. Its trajectory from the initial time `t` and the initial state `x`
is a solution in Carathéodory's sense: a curve `y`, continuous on `[t, T]`, with
`y s = x + ∫ r in t..s, f (y r) (α r)` for every `s ∈ [t, T]`. Nothing is asked of `y` outside
`[t, T]`. An admissible pair also asks that `s ↦ f (y s) (α s)` and `s ↦ L (y s) (α s)` be
integrable on `[t, T]`, since Mathlib's integral of a function that is not integrable is `0`. The
cost of a pair is `∫ s in t..T, L (y s) (α s) + g (y T)`.

## Main definitions

* `TauCeti.ControlProblem`: a finite-horizon optimal control problem.
* `TauCeti.ControlProblem.IsAdmissiblePair`: a control together with its trajectory.
* `TauCeti.ControlProblem.cost` and `TauCeti.ControlProblem.costs`: the cost of a pair, and the set
  of costs of the admissible pairs from `(t, x)`.

## Main results

* `TauCeti.ControlProblem.IsAdmissiblePair.apply_initial`: a trajectory starts at its initial
  state, and `TauCeti.ControlProblem.IsAdmissiblePair.cost_terminal`: from the terminal time every
  admissible pair costs `g x`.
* `TauCeti.ControlProblem.IsAdmissiblePair.congr_control`: changing a control outside `(t, T]`
  or on a null set, keeping it measurable with values in `U`, does not affect admissibility.
* `TauCeti.ControlProblem.IsAdmissiblePair.restrict`: an admissible pair from `(t, x)` is
  admissible from `(τ, y τ)` for every `τ ≥ t`, and
  `TauCeti.ControlProblem.IsAdmissiblePair.cost_eq_integral_add_cost` splits its cost at `τ`.
* `TauCeti.ControlProblem.IsAdmissiblePair.piecewise`: following an admissible pair `(α, y)` from
  `(t, x)` before `τ` and an admissible pair `(β, z)` from `(τ, y τ)` from `τ` on gives an
  admissible pair from `(t, x)`; `TauCeti.ControlProblem.IsAdmissiblePair.cost_piecewise` computes
  its cost.

## Provenance

Adapted to the terminal-value convention from PDEAtlas (https://github.com/lean-dojo/PDEAtlas),
commit `69b65dd`, `PDE/Hyperbolic/HamiltonJacobi/Control/{Response,Restart}.lean`,
Apache-2.0.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §3.3.1 and §5.1.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- A finite-horizon optimal control problem: a set `U` of control values in `ℝᵐ`, dynamics
`f : ℝⁿ → ℝᵐ → ℝⁿ`, a running cost `L`, a terminal cost `g` and a terminal time `T`. -/
structure ControlProblem (n m : ℕ) where
  /-- The set of control values. -/
  U : Set (EuclideanSpace ℝ (Fin m))
  /-- The dynamics `y' = f(y, u)`. -/
  f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  /-- The running cost. -/
  L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ
  /-- The terminal cost. -/
  g : EuclideanSpace ℝ (Fin n) → ℝ
  /-- The terminal time. -/
  T : ℝ

namespace ControlProblem

variable {n m : ℕ} (P : ControlProblem n m)

/-- An admissible pair from the initial time `t` and the initial state `x`: a measurable control
`α` with values in `U` and a trajectory `y`, continuous on `[t, T]`, along which the velocity
`f(y, α)` and the running cost `L(y, α)` are integrable on `[t, T]`, and which satisfies
`y s = x + ∫ r in t..s, f (y r) (α r)` for every `s ∈ [t, T]`. -/
structure IsAdmissiblePair (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (α : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop where
  measurable : Measurable α
  mem : ∀ s, α s ∈ P.U
  continuousOn : ContinuousOn y (Icc t P.T)
  integrableOn_f : IntegrableOn (fun s ↦ P.f (y s) (α s)) (Icc t P.T)
  integrableOn_L : IntegrableOn (fun s ↦ P.L (y s) (α s)) (Icc t P.T)
  eq_integral : ∀ s ∈ Icc t P.T, y s = x + ∫ r in t..s, P.f (y r) (α r)

/-- The cost of a control `α` and a trajectory `y` from the initial time `t`:
`∫ s in t..T, L (y s) (α s) + g (y T)`. -/
noncomputable def cost (t : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∫ s in t..P.T, P.L (y s) (α s)) + P.g (y P.T)

/-- The set of costs of the admissible pairs from `(t, x)`. -/
def costs (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {c | ∃ α y, P.IsAdmissiblePair t x α y ∧ P.cost t α y = c}

variable {P} {t τ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {α β : ℝ → EuclideanSpace ℝ (Fin m)}
  {y z : ℝ → EuclideanSpace ℝ (Fin n)}

/-- Unfold the cost into its running and terminal parts. -/
theorem cost_def : P.cost t α y = (∫ s in t..P.T, P.L (y s) (α s)) + P.g (y P.T) := (rfl)

/-- A cost is attainable exactly when an admissible pair has that cost. -/
theorem mem_costs {c : ℝ} : c ∈ P.costs t x ↔ ∃ α y, P.IsAdmissiblePair t x α y ∧
    P.cost t α y = c := Iff.rfl

@[simp] theorem cost_self (α : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    P.cost P.T α y = P.g (y P.T) := by
  simp [cost]

namespace IsAdmissiblePair

/-- The cost of an admissible pair belongs to the set of attainable costs. -/
theorem cost_mem_costs (h : P.IsAdmissiblePair t x α y) : P.cost t α y ∈ P.costs t x :=
  ⟨α, y, h, rfl⟩

/-- A trajectory starts at its initial state. -/
theorem apply_initial (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T) : y t = x := by
  simpa using h.eq_integral t ⟨le_rfl, ht⟩

/-- From the terminal time, every admissible pair from `x` costs `g x`. -/
theorem cost_terminal (h : P.IsAdmissiblePair P.T x α y) : P.cost P.T α y = P.g x := by
  rw [cost_self, h.apply_initial le_rfl]

/-- The velocity along an admissible pair is integrable on subintervals of `[t, T]`. -/
theorem intervalIntegrable_f (h : P.IsAdmissiblePair t x α y) {a b : ℝ} (ha : a ∈ Icc t P.T)
    (hb : b ∈ Icc t P.T) : IntervalIntegrable (fun s ↦ P.f (y s) (α s)) volume a b :=
  (h.integrableOn_f.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- The running cost along an admissible pair is integrable on subintervals of `[t, T]`. -/
theorem intervalIntegrable_L (h : P.IsAdmissiblePair t x α y) {a b : ℝ} (ha : a ∈ Icc t P.T)
    (hb : b ∈ Icc t P.T) : IntervalIntegrable (fun s ↦ P.L (y s) (α s)) volume a b :=
  (h.integrableOn_L.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- An admissible pair from `(t, x)` is admissible from `(τ, y τ)` for every `τ ≥ t`. -/
theorem restrict (h : P.IsAdmissiblePair t x α y) (htτ : t ≤ τ) :
    P.IsAdmissiblePair τ (y τ) α y where
  measurable := h.measurable
  mem := h.mem
  continuousOn := h.continuousOn.mono (Icc_subset_Icc_left htτ)
  integrableOn_f := h.integrableOn_f.mono_set (Icc_subset_Icc_left htτ)
  integrableOn_L := h.integrableOn_L.mono_set (Icc_subset_Icc_left htτ)
  eq_integral s hs := by
    have hτ : τ ∈ Icc t P.T := ⟨htτ, hs.1.trans hs.2⟩
    have hs' : s ∈ Icc t P.T := ⟨htτ.trans hs.1, hs.2⟩
    rw [h.eq_integral s hs', h.eq_integral τ hτ, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        (h.intervalIntegrable_f ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ) (h.intervalIntegrable_f hτ hs')]

/-- An admissible pair stays admissible when its control is replaced by a measurable control with
values in `U` that agrees with it almost everywhere on `(t, T]`. -/
theorem congr_control (h : P.IsAdmissiblePair t x α y) (hβ : Measurable β) (hβU : ∀ s, β s ∈ P.U)
    (hαβ : α =ᵐ[volume.restrict (Ioc t P.T)] β) : P.IsAdmissiblePair t x β y where
  measurable := hβ
  mem := hβU
  continuousOn := h.continuousOn
  integrableOn_f := (integrableOn_Icc_iff_integrableOn_Ioc eNorm_ne_top).2 <|
    ((integrableOn_Icc_iff_integrableOn_Ioc eNorm_ne_top).1 h.integrableOn_f).congr
      (hαβ.mono fun s hs ↦ by simp only [hs])
  integrableOn_L := (integrableOn_Icc_iff_integrableOn_Ioc eNorm_ne_top).2 <|
    ((integrableOn_Icc_iff_integrableOn_Ioc eNorm_ne_top).1 h.integrableOn_L).congr
      (hαβ.mono fun s hs ↦ by simp only [hs])
  eq_integral s hs := by
    rw [h.eq_integral s hs]
    refine congrArg _ (intervalIntegral.integral_congr_ae_restrict ?_)
    rw [uIoc_of_le hs.1]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hs.2) hαβ]
      with r hr using by rw [hr]

/-- The cost of an admissible pair from `t` is its running cost on `[t, τ]` plus its cost from
`τ`. -/
theorem cost_eq_integral_add_cost (h : P.IsAdmissiblePair t x α y) (htτ : t ≤ τ)
    (hτ : τ ≤ P.T) :
    P.cost t α y = (∫ s in t..τ, P.L (y s) (α s)) + P.cost τ α y := by
  have ht : t ∈ Icc t P.T := ⟨le_rfl, htτ.trans hτ⟩
  have hT : P.T ∈ Icc t P.T := ⟨htτ.trans hτ, le_rfl⟩
  rw [cost, cost, ← add_assoc, intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable_L ht ⟨htτ, hτ⟩) (h.intervalIntegrable_L ⟨htτ, hτ⟩ hT)]

/-- Following an admissible pair `(α, y)` from `(t, x)` before `τ ≥ t` and an admissible pair
`(β, z)` from `(τ, y τ)` from `τ` on gives an admissible pair from `(t, x)`. -/
theorem piecewise (h₁ : P.IsAdmissiblePair t x α y) (h₂ : P.IsAdmissiblePair τ (y τ) β z)
    (htτ : t ≤ τ) : P.IsAdmissiblePair t x ((Iio τ).piecewise α β) ((Iio τ).piecewise y z) := by
  have hf := integrableOn_piecewise_Iio h₁.integrableOn_f h₂.integrableOn_f
  have hL := integrableOn_piecewise_Iio h₁.integrableOn_L h₂.integrableOn_L
  have heq := (Iio τ).piecewise_op₂ y z α β (fun _ ↦ P.f)
  rw [heq] at hf
  rw [(Iio τ).piecewise_op₂ y z α β (fun _ ↦ P.L)] at hL
  refine ⟨Measurable.piecewise (measurableSet_Iio (a := τ)) h₁.measurable h₂.measurable,
    fun s ↦ ?_, ?_, hf, hL,
    fun s hs ↦ ?_⟩
  · by_cases hs : s ∈ Iio τ
    · simpa [piecewise_eq_of_mem _ _ _ hs] using h₁.mem s
    · simpa [piecewise_eq_of_notMem _ _ _ hs] using h₂.mem s
  · rcases le_or_gt τ P.T with hτ | hτ
    · rw [← Icc_union_Icc_eq_Icc htτ hτ]
      refine ContinuousOn.union_of_isClosed ((h₁.continuousOn.mono
        (Icc_subset_Icc_right hτ)).congr fun s hs ↦ ?_) (h₂.continuousOn.congr fun s hs ↦ ?_)
        isClosed_Icc isClosed_Icc
      · rcases hs.2.lt_or_eq with hs' | rfl
        · exact piecewise_eq_of_mem _ _ _ hs'
        · exact (piecewise_eq_of_notMem _ _ _ (lt_irrefl s)).trans (h₂.apply_initial hτ)
      · exact piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hs.1)
    · exact h₁.continuousOn.congr fun s hs ↦ piecewise_eq_of_mem _ _ _ (hs.2.trans_lt hτ)
  rcases lt_or_ge s τ with hsτ | hτs
  · rw [piecewise_eq_of_mem _ _ _ hsτ, h₁.eq_integral s hs]
    exact congrArg _ (intervalIntegral.integral_congr_Ioo_of_le hs.1 fun r hr ↦ by
      simp [piecewise_eq_of_mem (Iio τ) _ _ (hr.2.trans hsτ)])
  · have hτ' : τ ∈ Icc t P.T := ⟨htτ, hτs.trans hs.2⟩
    have hi {a b : ℝ} (ha : a ∈ Icc t P.T) (hb : b ∈ Icc t P.T) :=
      (hf.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable (μ := volume)
    rw [piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hτs), h₂.eq_integral s ⟨hτs, hs.2⟩,
      h₁.eq_integral τ hτ', ← intervalIntegral.integral_add_adjacent_intervals
      (hi ⟨le_rfl, htτ.trans hτ'.2⟩ hτ') (hi hτ' hs), ← heq,
      integral_piecewise_Iio_left htτ, integral_piecewise_Iio_right hτs, add_assoc]

/-- The cost of the concatenation of `(α, y)` before `τ` and `(β, z)` from `τ` on is the running
cost of `(α, y)` on `[t, τ]` plus the cost of `(β, z)` from `τ`. -/
theorem cost_piecewise (h₁ : P.IsAdmissiblePair t x α y) (h₂ : P.IsAdmissiblePair τ (y τ) β z)
    (htτ : t ≤ τ) (hτ : τ ≤ P.T) :
    P.cost t ((Iio τ).piecewise α β) ((Iio τ).piecewise y z) =
      (∫ s in t..τ, P.L (y s) (α s)) + P.cost τ β z := by
  rw [(h₁.piecewise h₂ htτ).cost_eq_integral_add_cost htτ hτ,
    cost_def, cost_def, ← (Iio τ).piecewise_op₂ y z α β (fun _ ↦ P.L),
    integral_piecewise_Iio_left htτ, integral_piecewise_Iio_right hτ,
    piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hτ)]

end IsAdmissiblePair

end ControlProblem

end TauCeti
