/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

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
* `TauCeti.ControlProblem.IsAdmissiblePair.restrict`: an admissible pair from `(t, x)` is
  admissible from `(τ, y τ)` for every `τ ≥ t`, and
  `TauCeti.ControlProblem.IsAdmissiblePair.cost_eq_integral_add_cost` splits its cost at `τ`.
* `TauCeti.ControlProblem.IsAdmissiblePair.piecewise`: following an admissible pair `(α, y)` from
  `(t, x)` before `τ` and an admissible pair `(β, z)` from `(τ, y τ)` from `τ` on gives an
  admissible pair from `(t, x)`; `TauCeti.ControlProblem.IsAdmissiblePair.cost_piecewise` computes
  its cost.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §3.3.1 and §5.1.
-/

@[expose] public section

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

theorem cost_self (α : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    P.cost P.T α y = P.g (y P.T) := by
  simp [cost]

section Piecewise

variable {E : Type*} (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → E)

private theorem eqOn_piecewise_Iio :
    EqOn (fun s ↦ G (y s) (α s)) (fun s ↦ G ((Iio τ).piecewise y z s) ((Iio τ).piecewise α β s))
      (Iio τ) := fun s hs ↦ by
  simp [piecewise_eq_of_mem _ _ _ hs]

private theorem eqOn_piecewise_Ici :
    EqOn (fun s ↦ G (z s) (β s)) (fun s ↦ G ((Iio τ).piecewise y z s) ((Iio τ).piecewise α β s))
      (Ici τ) := fun s hs ↦ by
  simp [piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hs)]

private theorem integral_piecewise_left [NormedAddCommGroup E] [NormedSpace ℝ E] (htτ : t ≤ τ) :
    ∫ s in t..τ, G ((Iio τ).piecewise y z s) ((Iio τ).piecewise α β s) =
      ∫ s in t..τ, G (y s) (α s) := by
  refine (intervalIntegral.integral_congr_ae ?_).symm
  filter_upwards [Measure.ae_ne volume τ] with s hs hs'
  exact eqOn_piecewise_Iio G (lt_of_le_of_ne ((uIoc_of_le htτ).subset hs').2 hs)

private theorem integral_piecewise_right [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℝ}
    (hτs : τ ≤ s) :
    ∫ r in τ..s, G ((Iio τ).piecewise y z r) ((Iio τ).piecewise α β r) =
      ∫ r in τ..s, G (z r) (β r) :=
  (intervalIntegral.integral_congr
    ((eqOn_piecewise_Ici G).mono fun _ hr ↦ ((uIcc_of_le hτs).subset hr).1)).symm

private theorem integrableOn_piecewise [NormedAddCommGroup E] {T : ℝ}
    (h₁ : IntegrableOn (fun s ↦ G (y s) (α s)) (Icc t T))
    (h₂ : IntegrableOn (fun s ↦ G (z s) (β s)) (Icc τ T)) :
    IntegrableOn (fun s ↦ G ((Iio τ).piecewise y z s) ((Iio τ).piecewise α β s)) (Icc t T) := by
  rw [← inter_union_sdiff (Icc t T) (Iio τ)]
  exact ((h₁.mono_set inter_subset_left).congr_fun ((eqOn_piecewise_Iio G).mono inter_subset_right)
    (measurableSet_Icc.inter measurableSet_Iio)).union
    ((h₂.mono_set fun s (hs : s ∈ Icc t T \ Iio τ) ↦ ⟨notMem_Iio.1 hs.2, hs.1.2⟩).congr_fun
      ((eqOn_piecewise_Ici G).mono fun _ hs ↦ notMem_Iio.1 hs.2)
      (measurableSet_Icc.diff measurableSet_Iio))

end Piecewise

namespace IsAdmissiblePair

theorem cost_mem_costs (h : P.IsAdmissiblePair t x α y) : P.cost t α y ∈ P.costs t x :=
  ⟨α, y, h, rfl⟩

/-- A trajectory starts at its initial state. -/
theorem apply_initial (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T) : y t = x := by
  simpa using h.eq_integral t ⟨le_rfl, ht⟩

/-- From the terminal time, every admissible pair from `x` costs `g x`. -/
theorem cost_terminal (h : P.IsAdmissiblePair P.T x α y) : P.cost P.T α y = P.g x := by
  rw [cost_self, h.apply_initial le_rfl]

theorem intervalIntegrable_f (h : P.IsAdmissiblePair t x α y) {a b : ℝ} (ha : a ∈ Icc t P.T)
    (hb : b ∈ Icc t P.T) : IntervalIntegrable (fun s ↦ P.f (y s) (α s)) volume a b :=
  (h.integrableOn_f.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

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
  have hf := integrableOn_piecewise P.f h₁.integrableOn_f h₂.integrableOn_f
  refine ⟨Measurable.piecewise (measurableSet_Iio (a := τ)) h₁.measurable h₂.measurable,
    fun s ↦ ?_, ?_, hf, integrableOn_piecewise P.L h₁.integrableOn_L h₂.integrableOn_L,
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
    exact congrArg _ (intervalIntegral.integral_congr ((eqOn_piecewise_Iio P.f).mono
      fun _ hr ↦ ((uIcc_of_le hs.1).subset hr).2.trans_lt hsτ))
  · have hτ' : τ ∈ Icc t P.T := ⟨htτ, hτs.trans hs.2⟩
    have hi {a b : ℝ} (ha : a ∈ Icc t P.T) (hb : b ∈ Icc t P.T) :=
      (hf.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable (μ := volume)
    rw [piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hτs), h₂.eq_integral s ⟨hτs, hs.2⟩,
      h₁.eq_integral τ hτ', ← intervalIntegral.integral_add_adjacent_intervals
      (hi ⟨le_rfl, htτ.trans hτ'.2⟩ hτ') (hi hτ' hs), integral_piecewise_left P.f htτ,
      integral_piecewise_right P.f hτs, add_assoc]

/-- The cost of the concatenation of `(α, y)` before `τ` and `(β, z)` from `τ` on is the running
cost of `(α, y)` on `[t, τ]` plus the cost of `(β, z)` from `τ`. -/
theorem cost_piecewise (h₁ : P.IsAdmissiblePair t x α y) (h₂ : P.IsAdmissiblePair τ (y τ) β z)
    (htτ : t ≤ τ) (hτ : τ ≤ P.T) :
    P.cost t ((Iio τ).piecewise α β) ((Iio τ).piecewise y z) =
      (∫ s in t..τ, P.L (y s) (α s)) + P.cost τ β z := by
  rw [(h₁.piecewise h₂ htτ).cost_eq_integral_add_cost htτ hτ, integral_piecewise_left P.L htτ,
    cost, cost, integral_piecewise_right P.L hτ, piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hτ)]

end IsAdmissiblePair

end ControlProblem

end TauCeti
