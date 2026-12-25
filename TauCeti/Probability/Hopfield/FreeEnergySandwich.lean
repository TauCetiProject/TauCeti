/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Order.Filter.Extr
public import TauCeti.Probability.Hopfield.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Free-energy sandwich and thermodynamic limit for the Hopfield model

For a family of binary patterns `ξ : κ → ι → Bool` on a finite set `ι` of `N` sites, the empirical
distribution of column types `η = (ξ μ i)_μ` is `columnFreq ξ`. Each column type `η` has spin
vector `spinVec η ∈ EuclideanSpace ℝ κ`, generating the cumulant
`overlapCumulant ν t = ∑ η, ν η * log (cosh ⟪t, spinVec η⟫_ℝ)` and the variational pressure
functional `pressureFunctional ν β m = log 2 + overlapCumulant ν (β • m) - β * ‖m‖ ^ 2 / 2`.

This module establishes the finite-volume free-energy sandwich and the resulting thermodynamic limit
for the Hopfield partition function `hopfieldPartition ξ β`:

* **Product identity (`TauCeti.Hopfield.sum_exp_card_mul_inner_overlap`)**:
  `∑ x, exp (N * ⟪t, overlap ξ x⟫_ℝ) = ∏ i, 2 * cosh ⟪t, spinVec (fun μ ↦ ξ μ i)⟫_ℝ`,
  whose normalized logarithm for nonempty `ι` is `log 2 + overlapCumulant (columnFreq ξ) t`
  (`TauCeti.Hopfield.log_sum_exp_card_mul_inner_overlap_div`).
* **Lower bound (`TauCeti.Hopfield.pressureFunctional_columnFreq_le_log_div`)**: for nonempty `ι`,
  `β ≥ 0`, and every `m`, `pressureFunctional (columnFreq ξ) β m ≤ log (hopfieldPartition ξ β) / N`.
* **Upper bound (`TauCeti.Hopfield.exists_log_hopfieldPartition_div_le`)**: for every real `β`,
  some `m` in the cube `[-1, 1]^κ` satisfies
  `log (hopfieldPartition ξ β) / N ≤ pressureFunctional (columnFreq ξ) β m + card κ * log (N + 1) / N`.
* **Stationarity, maximizers, and stability (`TauCeti.Hopfield.eq_sum_smul_spinVec_of_isLocalExtr`,
  `TauCeti.Hopfield.exists_isMaxOn_pressureFunctional_cube`,
  `TauCeti.Hopfield.abs_pressureFunctional_sub_le`)**: for `β ≠ 0`, every local extremum of
  `pressureFunctional ν β` solves the mean-field equation
  `m = ∑ η, (ν η * tanh ⟪β • m, spinVec η⟫_ℝ) • spinVec η`, with `|m μ| ≤ ∑ η, |ν η|`; for `β ≥ 0`,
  a global maximizer exists, and lies in `[-1, 1]^κ` whenever `∑ η, |ν η| ≤ 1`.
* **Thermodynamic limit (`TauCeti.Hopfield.tendsto_log_hopfieldPartition_div`,
  `TauCeti.Hopfield.tendsto_log_hopfieldPartition_div_of_tendsto_card`)**: when the column-type
  frequencies converge to `ν` and `β ≥ 0`,
  `log (hopfieldPartition (ξ N) β) / N → ⨆ m, pressureFunctional ν β m`.

## References

* A. Bovier and V. Gayrard, *Hopfield models as generalized random mean field models*,
  arXiv:cond-mat/9607103, Section 3.1, (3.1)–(3.2).
-/

noncomputable section

public section

open Filter Finset Real Topology
open scoped InnerProductSpace

namespace TauCeti.Hopfield

/-! ### Column-type frequencies and the pressure functional -/

section Functional

variable {ι κ : Type*}

/-- At infinite temperature (`β = 0`), every spin configuration has unit Boltzmann weight, so the
partition function is `2 ^ N`. -/
@[simp]
theorem hopfieldPartition_zero [Fintype ι] [Fintype κ] [DecidableEq ι] (ξ : κ → ι → Bool) :
    hopfieldPartition ξ 0 = (2 : ℝ) ^ Fintype.card ι := by
  rw [hopfieldPartition_def]
  simp [Fintype.card_bool]

/-- The empirical frequency `#{i | (ξ μ i)_μ = η} / N` of the column type `η` among the sites `ι`;
it is `0` when there are no sites. -/
def columnFreq [Fintype ι] [Fintype κ] (ξ : κ → ι → Bool) (η : κ → Bool) : ℝ :=
  ((univ.filter fun i ↦ (fun μ ↦ ξ μ i) = η).card : ℝ) / Fintype.card ι

theorem columnFreq_def [Fintype ι] [Fintype κ] (ξ : κ → ι → Bool) (η : κ → Bool) :
    columnFreq ξ η = ((univ.filter fun i ↦ (fun μ ↦ ξ μ i) = η).card : ℝ) / Fintype.card ι :=
  (rfl)

theorem columnFreq_nonneg [Fintype ι] [Fintype κ] (ξ : κ → ι → Bool) (η : κ → Bool) :
    0 ≤ columnFreq ξ η := by
  rw [columnFreq_def]
  positivity

/-- Averaging a function of column types against `columnFreq ξ` equals averaging it over sites. -/
theorem sum_columnFreq_mul [Fintype ι] [Fintype κ] [DecidableEq κ] (ξ : κ → ι → Bool)
    (g : (κ → Bool) → ℝ) :
    ∑ η, columnFreq ξ η * g η = (∑ i : ι, g fun μ ↦ ξ μ i) / Fintype.card ι := by
  simp only [columnFreq_def, div_mul_eq_mul_div, ← sum_div]
  congr 1
  rw [← Finset.sum_fiberwise (s := univ) (g := fun i : ι ↦ fun μ ↦ ξ μ i)
    (f := fun i : ι ↦ g fun μ ↦ ξ μ i)]
  refine sum_congr rfl fun η _ ↦ ?_
  rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).right], sum_const, nsmul_eq_mul]

/-- The empirical column-type frequencies sum to `1` on a nonempty set of sites. -/
theorem sum_columnFreq [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] (ξ : κ → ι → Bool) :
    ∑ η, columnFreq ξ η = 1 := by
  have h := sum_columnFreq_mul ξ (fun _ ↦ (1 : ℝ))
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h
  rw [h, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The spin vector `s(η) ∈ EuclideanSpace ℝ κ` of a column type `η : κ → Bool`, with entries
`spin η μ ∈ {±1}`. -/
def spinVec (η : κ → Bool) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (spin η)

@[simp]
theorem spinVec_apply (η : κ → Bool) (μ : κ) : spinVec η μ = spin η μ :=
  (rfl)

theorem norm_spinVec_sq [Fintype κ] (η : κ → Bool) : ‖spinVec η‖ ^ 2 = Fintype.card κ := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [spinVec_apply]

theorem norm_spinVec [Fintype κ] (η : κ → Bool) : ‖spinVec η‖ = √(Fintype.card κ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_spinVec_sq]

/-- The cumulant generating functional `Λ_ν(t) = ∑ η, ν η * log (cosh ⟪t, spinVec η⟫_ℝ)` for
weights `ν` on column types. -/
def overlapCumulant [Fintype κ] [DecidableEq κ] (ν : (κ → Bool) → ℝ)
    (t : EuclideanSpace ℝ κ) : ℝ :=
  ∑ η, ν η * log (cosh ⟪t, spinVec η⟫_ℝ)

theorem overlapCumulant_def [Fintype κ] [DecidableEq κ] (ν : (κ → Bool) → ℝ)
    (t : EuclideanSpace ℝ κ) :
    overlapCumulant ν t = ∑ η, ν η * log (cosh ⟪t, spinVec η⟫_ℝ) :=
  (rfl)

@[simp]
theorem overlapCumulant_zero [Fintype κ] [DecidableEq κ] (ν : (κ → Bool) → ℝ) :
    overlapCumulant ν 0 = 0 := by
  simp [overlapCumulant_def]

@[fun_prop]
theorem continuous_overlapCumulant [Fintype κ] [DecidableEq κ] (ν : (κ → Bool) → ℝ) :
    Continuous (overlapCumulant ν) := by
  rw [funext (overlapCumulant_def ν)]
  refine continuous_finsetSum _ fun η _ ↦ continuous_const.mul ?_
  refine Continuous.log (continuous_cosh.comp (continuous_id.inner continuous_const)) ?_
  intro t
  exact (cosh_pos _).ne'

/-- The variational pressure functional `Φ_ν(m) = log 2 + Λ_ν(β m) - β ‖m‖² / 2` of the Hopfield
model with column-type weights `ν` at inverse temperature `β`. -/
def pressureFunctional [Fintype κ] [DecidableEq κ] (ν : (κ → Bool) → ℝ) (β : ℝ)
    (m : EuclideanSpace ℝ κ) : ℝ :=
  log 2 + overlapCumulant ν (β • m) - β * ‖m‖ ^ 2 / 2

theorem pressureFunctional_def [Fintype κ] [DecidableEq κ] (ν : (κ → Bool) → ℝ) (β : ℝ)
    (m : EuclideanSpace ℝ κ) :
    pressureFunctional ν β m = log 2 + overlapCumulant ν (β • m) - β * ‖m‖ ^ 2 / 2 :=
  (rfl)

@[simp]
theorem pressureFunctional_zero_right [Fintype κ] [DecidableEq κ] (ν : (κ → Bool) → ℝ) (β : ℝ) :
    pressureFunctional ν β 0 = log 2 := by
  simp [pressureFunctional_def]

@[simp]
theorem pressureFunctional_zero_left [Fintype κ] [DecidableEq κ] (ν : (κ → Bool) → ℝ)
    (m : EuclideanSpace ℝ κ) :
    pressureFunctional ν 0 m = log 2 := by
  simp [pressureFunctional_def]

@[fun_prop]
theorem continuous_pressureFunctional [Fintype κ] [DecidableEq κ] (ν : (κ → Bool) → ℝ) (β : ℝ) :
    Continuous (pressureFunctional ν β) := by
  rw [funext (pressureFunctional_def ν β)]
  fun_prop

end Functional

/-! ### Product identity and finite-volume free-energy sandwich -/

section Sandwich

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem card_mul_inner_overlap (ξ : κ → ι → Bool) (t : EuclideanSpace ℝ κ)
    (x : ι → Bool) :
    (Fintype.card ι : ℝ) * ⟪t, overlap ξ x⟫_ℝ =
      ∑ i : ι, spin x i * ⟪t, spinVec fun μ ↦ ξ μ i⟫_ℝ := by
  by_cases hι : IsEmpty ι
  · simp [Fintype.card_eq_zero]
  have : Nonempty ι := not_isEmpty_iff.mp hι
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, overlap_apply, spinOverlap_def,
    dotProduct, spinVec_apply, spin_eq_boolSign, mul_sum]
  calc ∑ μ : κ, (Fintype.card ι : ℝ) *
          ((∑ i : ι, boolSign (ξ μ i) * boolSign (x i)) / Fintype.card ι * t μ)
      = ∑ μ : κ, ∑ i : ι, boolSign (x i) * (boolSign (ξ μ i) * t μ) := by
          refine sum_congr rfl fun μ _ ↦ ?_
          rw [← mul_assoc, mul_div_cancel₀ _ hN, sum_mul]
          exact sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : ι, ∑ μ : κ, boolSign (x i) * (boolSign (ξ μ i) * t μ) := sum_comm

/-- **Product identity for the tilted overlap sum.** Summing `exp (N * ⟪t, overlap ξ x⟫_ℝ)` over
all spin configurations factors across sites into `∏ i, 2 * cosh ⟪t, spinVec (fun μ ↦ ξ μ i)⟫_ℝ`.
Holds without nonemptiness assumptions on sites or patterns. -/
theorem sum_exp_card_mul_inner_overlap [DecidableEq ι] (ξ : κ → ι → Bool)
    (t : EuclideanSpace ℝ κ) :
    ∑ x : ι → Bool, exp ((Fintype.card ι : ℝ) * ⟪t, overlap ξ x⟫_ℝ) =
      ∏ i : ι, (2 * cosh ⟪t, spinVec fun μ ↦ ξ μ i⟫_ℝ) := by
  simp_rw [card_mul_inner_overlap, exp_sum, spin_eq_boolSign]
  calc ∑ x : ι → Bool, ∏ i : ι, exp (boolSign (x i) * ⟪t, spinVec fun μ ↦ ξ μ i⟫_ℝ)
      = ∏ i : ι, ∑ b : Bool, exp (boolSign b * ⟪t, spinVec fun μ ↦ ξ μ i⟫_ℝ) :=
        (Fintype.prod_sum fun i b ↦ exp (boolSign b * ⟪t, spinVec fun μ ↦ ξ μ i⟫_ℝ)).symm
    _ = ∏ i : ι, (2 * cosh ⟪t, spinVec fun μ ↦ ξ μ i⟫_ℝ) := by
        refine prod_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_bool, cosh_eq]
        simp only [boolSign_true, boolSign_false, neg_one_mul, one_mul]
        ring

/-- **Normalized log-cumulant identity.** On a nonempty set of sites, the normalized logarithm of
the tilted overlap sum equals `log 2 + overlapCumulant (columnFreq ξ) t`. -/
theorem log_sum_exp_card_mul_inner_overlap_div [DecidableEq ι] [Nonempty ι] [DecidableEq κ]
    (ξ : κ → ι → Bool) (t : EuclideanSpace ℝ κ) :
    log (∑ x : ι → Bool, exp ((Fintype.card ι : ℝ) * ⟪t, overlap ξ x⟫_ℝ)) / Fintype.card ι =
      log 2 + overlapCumulant (columnFreq ξ) t := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_exp_card_mul_inner_overlap, log_prod fun i _ ↦ by positivity]
  simp_rw [log_mul two_ne_zero (cosh_pos _).ne', sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hN, overlapCumulant_def]
  rw [sum_columnFreq_mul]

private theorem exp_card_mul_pressureFunctional [DecidableEq ι] [Nonempty ι] [DecidableEq κ]
    (ξ : κ → ι → Bool) (β : ℝ) (m : EuclideanSpace ℝ κ) :
    exp ((Fintype.card ι : ℝ) * pressureFunctional (columnFreq ξ) β m) =
      exp (-(β * Fintype.card ι * ‖m‖ ^ 2 / 2)) *
        ∑ x : ι → Bool, exp ((Fintype.card ι : ℝ) * ⟪β • m, overlap ξ x⟫_ℝ) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS : 0 < ∑ x : ι → Bool, exp ((Fintype.card ι : ℝ) * ⟪β • m, overlap ξ x⟫_ℝ) :=
    sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  have hlog := log_sum_exp_card_mul_inner_overlap_div ξ (β • m)
  rw [div_eq_iff hN] at hlog
  rw [← exp_log hS, ← exp_add, pressureFunctional_def]
  congr 1
  linarith

/-- **Lower half of the free-energy sandwich.** For a nonempty set of sites, `β ≥ 0`, and every
`m ∈ EuclideanSpace ℝ κ`, `pressureFunctional (columnFreq ξ) β m ≤ log (hopfieldPartition ξ β) / N`.
-/
theorem pressureFunctional_columnFreq_le_log_div [DecidableEq ι] [Nonempty ι] [DecidableEq κ]
    (ξ : κ → ι → Bool) {β : ℝ} (hβ : 0 ≤ β) (m : EuclideanSpace ℝ κ) :
    pressureFunctional (columnFreq ξ) β m ≤ log (hopfieldPartition ξ β) / Fintype.card ι := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : exp ((Fintype.card ι : ℝ) * pressureFunctional (columnFreq ξ) β m) ≤
      hopfieldPartition ξ β := by
    rw [exp_card_mul_pressureFunctional, mul_sum, hopfieldPartition_def]
    refine sum_le_sum fun x _ ↦ ?_
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have hsq : 0 ≤ ‖overlap ξ x - m‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_comm] at hsq
    rw [real_inner_smul_left]
    nlinarith [mul_nonneg hβ hN.le]
  have hlog := log_le_log (exp_pos _) hexp
  rw [log_exp] at hlog
  rw [le_div_iff₀ hN, mul_comm]
  exact hlog

private theorem card_image_overlap_le [DecidableEq ι] [DecidableEq (EuclideanSpace ℝ κ)]
    (ξ : κ → ι → Bool) :
    (univ.image (overlap ξ)).card ≤ (Fintype.card ι + 1) ^ Fintype.card κ := by
  classical
  let f : (κ → Fin (Fintype.card ι + 1)) → EuclideanSpace ℝ κ := fun k ↦
    WithLp.toLp 2 fun μ ↦ ((Fintype.card ι : ℝ) - 2 * (k μ : ℕ)) / Fintype.card ι
  have hsub : univ.image (overlap ξ) ⊆ univ.image f := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨fun μ ↦ ⟨hammingDist (ξ μ) x,
      Nat.lt_succ_of_le hammingDist_le_card_fintype⟩, mem_univ _, ?_⟩
    ext μ
    simp [f, overlap_apply, spinOverlap_def, spin_dotProduct_spin]
  calc (univ.image (overlap ξ)).card ≤ (univ.image f).card := card_le_card hsub
    _ ≤ (univ : Finset (κ → Fin (Fintype.card ι + 1))).card := card_image_le
    _ = (Fintype.card ι + 1) ^ Fintype.card κ := by simp

private theorem sum_filter_overlap_le_exp_pressureFunctional [DecidableEq ι] [Nonempty ι]
    [DecidableEq κ] [DecidableEq (EuclideanSpace ℝ κ)] (ξ : κ → ι → Bool) (β : ℝ)
    (y : EuclideanSpace ℝ κ) :
    ∑ x ∈ univ.filter fun x ↦ overlap ξ x = y,
        exp (β * Fintype.card ι * ‖overlap ξ x‖ ^ 2 / 2) ≤
      exp ((Fintype.card ι : ℝ) * pressureFunctional (columnFreq ξ) β y) := by
  rw [exp_card_mul_pressureFunctional, mul_sum]
  calc ∑ x ∈ univ.filter fun x ↦ overlap ξ x = y,
          exp (β * Fintype.card ι * ‖overlap ξ x‖ ^ 2 / 2)
      = ∑ x ∈ univ.filter fun x ↦ overlap ξ x = y,
          exp (-(β * Fintype.card ι * ‖y‖ ^ 2 / 2)) *
            exp ((Fintype.card ι : ℝ) * ⟪β • y, overlap ξ x⟫_ℝ) := by
          refine sum_congr rfl fun x hx ↦ ?_
          have hxy : overlap ξ x = y := (mem_filter.mp hx).right
          rw [hxy, ← exp_add, real_inner_smul_left, real_inner_self_eq_norm_sq]
          congr 1
          ring
    _ ≤ ∑ x : ι → Bool, exp (-(β * Fintype.card ι * ‖y‖ ^ 2 / 2)) *
          exp ((Fintype.card ι : ℝ) * ⟪β • y, overlap ξ x⟫_ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity

/-- **Upper half of the free-energy sandwich.** For every real `β`, some point `m` in the cube
`[-1, 1]^κ` satisfies
`log (hopfieldPartition ξ β) / N ≤ pressureFunctional (columnFreq ξ) β m + card κ * log (N + 1) / N`.
No sign assumption on `β` and no nonemptiness assumption on sites are required. -/
theorem exists_log_hopfieldPartition_div_le [DecidableEq ι] [DecidableEq κ]
    (ξ : κ → ι → Bool) (β : ℝ) :
    ∃ m : EuclideanSpace ℝ κ, (∀ μ, |m μ| ≤ 1) ∧
      log (hopfieldPartition ξ β) / Fintype.card ι ≤
        pressureFunctional (columnFreq ξ) β m +
          Fintype.card κ * log (Fintype.card ι + 1) / Fintype.card ι := by
  by_cases hι : IsEmpty ι
  · refine ⟨0, fun _ ↦ by simp, ?_⟩
    simp [Fintype.card_eq_zero, log_nonneg one_le_two]
  have : Nonempty ι := not_isEmpty_iff.mp hι
  classical
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set S : Finset (EuclideanSpace ℝ κ) := univ.image (overlap ξ)
  have hSne : S.Nonempty := ⟨overlap ξ fun _ ↦ false, mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨m, hmS, hmax⟩ := exists_max_image S (pressureFunctional (columnFreq ξ) β) hSne
  obtain ⟨x₀, _, rfl⟩ := mem_image.mp hmS
  refine ⟨overlap ξ x₀, fun μ ↦ by rw [overlap_apply]; exact abs_spinOverlap_le_one (ξ μ) x₀, ?_⟩
  have hZ : hopfieldPartition ξ β ≤
      ((Fintype.card ι + 1 : ℝ) ^ Fintype.card κ) *
        exp ((Fintype.card ι : ℝ) * pressureFunctional (columnFreq ξ) β (overlap ξ x₀)) := by
    rw [hopfieldPartition_def, ← Finset.sum_fiberwise_of_maps_to
      (g := overlap ξ) (fun x _ ↦ mem_image_of_mem _ (mem_univ x))]
    calc ∑ y ∈ S, ∑ x ∈ univ.filter fun x ↦ overlap ξ x = y,
            exp (β * Fintype.card ι * ‖overlap ξ x‖ ^ 2 / 2)
        ≤ ∑ y ∈ S, exp ((Fintype.card ι : ℝ) * pressureFunctional (columnFreq ξ) β y) :=
          sum_le_sum fun y _ ↦ sum_filter_overlap_le_exp_pressureFunctional ξ β y
      _ ≤ ∑ _y ∈ S, exp ((Fintype.card ι : ℝ) *
            pressureFunctional (columnFreq ξ) β (overlap ξ x₀)) :=
          sum_le_sum fun y hy ↦ exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hmax y hy) hN.le)
      _ = (S.card : ℝ) *
            exp ((Fintype.card ι : ℝ) * pressureFunctional (columnFreq ξ) β (overlap ξ x₀)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card ι + 1 : ℝ) ^ Fintype.card κ) *
            exp ((Fintype.card ι : ℝ) * pressureFunctional (columnFreq ξ) β (overlap ξ x₀)) := by
          gcongr
          exact_mod_cast card_image_overlap_le ξ
  have hlog := log_le_log (hopfieldPartition_pos ξ β) hZ
  rw [log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp] at hlog
  rw [div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
  linarith

end Sandwich

/-! ### Stationarity, maximizers, and uniform stability of `pressureFunctional` -/

section Variational

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem hasDerivAt_overlapCumulant_line (ν : (κ → Bool) → ℝ) (β : ℝ)
    (m v : EuclideanSpace ℝ κ) :
    HasDerivAt (fun s : ℝ ↦ overlapCumulant ν (β • (m + s • v)))
      (∑ η, ν η * (tanh ⟪β • m, spinVec η⟫_ℝ * (β * ⟪v, spinVec η⟫_ℝ))) 0 := by
  have heq : (fun s : ℝ ↦ overlapCumulant ν (β • (m + s • v))) =
      fun s ↦ ∑ η, ν η * log (cosh (⟪β • m, spinVec η⟫_ℝ + s * (β * ⟪v, spinVec η⟫_ℝ))) := by
    ext s
    simp only [overlapCumulant_def]
    refine sum_congr rfl fun η _ ↦ ?_
    congr 3
    rw [smul_add, inner_add_left, smul_smul, real_inner_smul_left, real_inner_smul_left]
    ring
  rw [heq]
  refine HasDerivAt.fun_sum fun η _ ↦ ?_
  have hlin : HasDerivAt (fun s : ℝ ↦ ⟪β • m, spinVec η⟫_ℝ + s * (β * ⟪v, spinVec η⟫_ℝ))
      (β * ⟪v, spinVec η⟫_ℝ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (β * ⟪v, spinVec η⟫_ℝ)).const_add
      ⟪β • m, spinVec η⟫_ℝ
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ log (cosh (⟪β • m, spinVec η⟫_ℝ + s * (β * ⟪v, spinVec η⟫_ℝ))))
      (tanh ⟪β • m, spinVec η⟫_ℝ * (β * ⟪v, spinVec η⟫_ℝ)) 0 := by
    have h := (hasDerivAt_log_cosh (⟪β • m, spinVec η⟫_ℝ + 0 * (β * ⟪v, spinVec η⟫_ℝ))).comp
      (0 : ℝ) hlin
    simpa [Function.comp_def] using h
  exact hcomp.const_mul (ν η)

private theorem hasDerivAt_pressureFunctional_line (ν : (κ → Bool) → ℝ) (β : ℝ)
    (m v : EuclideanSpace ℝ κ) :
    HasDerivAt (fun s : ℝ ↦ pressureFunctional ν β (m + s • v))
      (β * ⟪v, (∑ η, (ν η * tanh ⟪β • m, spinVec η⟫_ℝ) • spinVec η) - m⟫_ℝ) 0 := by
  have hquad : HasDerivAt (fun s : ℝ ↦ β * ‖m + s • v‖ ^ 2 / 2) (β * ⟪v, m⟫_ℝ) 0 := by
    have heq : (fun s : ℝ ↦ β * ‖m + s • v‖ ^ 2 / 2) =
        fun s ↦ β * (‖m‖ ^ 2 + 2 * s * ⟪v, m⟫_ℝ + s ^ 2 * ‖v‖ ^ 2) / 2 := by
      ext s
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [heq]
    have h1 := ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const ⟪v, m⟫_ℝ).const_add
      (‖m‖ ^ 2)).fun_add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2))
    convert (h1.const_mul β).div_const 2 using 1
    simp
    ring
  have htot := ((hasDerivAt_overlapCumulant_line ν β m v).const_add (log 2)).fun_sub hquad
  simp_rw [pressureFunctional_def]
  convert htot using 1
  rw [inner_sub_right, inner_sum, mul_sub, mul_sum]
  congr 1
  refine sum_congr rfl fun η _ ↦ ?_
  rw [real_inner_smul_right]
  ring

/-- **Mean-field stationarity equation.** For `β ≠ 0`, every local extremum `m` of
`pressureFunctional ν β` satisfies `m = ∑ η, (ν η * tanh ⟪β • m, spinVec η⟫_ℝ) • spinVec η`. -/
theorem eq_sum_smul_spinVec_of_isLocalExtr {ν : (κ → Bool) → ℝ} {β : ℝ} (hβ : β ≠ 0)
    {m : EuclideanSpace ℝ κ} (hm : IsLocalExtr (pressureFunctional ν β) m) :
    m = ∑ η, (ν η * tanh ⟪β • m, spinVec η⟫_ℝ) • spinVec η := by
  set w : EuclideanSpace ℝ κ := ∑ η, (ν η * tanh ⟪β • m, spinVec η⟫_ℝ) • spinVec η
  have htend : Tendsto (fun s : ℝ ↦ m + s • (w - m)) (𝓝 (0 : ℝ)) (𝓝 m) := by
    have hc : Continuous fun s : ℝ ↦ m + s • (w - m) := by fun_prop
    simpa using hc.tendsto 0
  have hloc : IsLocalExtr (fun s : ℝ ↦ pressureFunctional ν β (m + s • (w - m))) 0 := by
    rcases hm with hmin | hmax
    · exact Or.inl (by simpa [IsLocalMin, IsMinFilter] using htend.eventually hmin)
    · exact Or.inr (by simpa [IsLocalMax, IsMaxFilter] using htend.eventually hmax)
  have hzero := hloc.hasDerivAt_eq_zero (hasDerivAt_pressureFunctional_line ν β m (w - m))
  have hinner : ⟪w - m, w - m⟫_ℝ = 0 := (mul_eq_zero.mp hzero).resolve_left hβ
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hinner)).symm

/-- For `β ≠ 0`, every coordinate of a local extremum of `pressureFunctional ν β` is bounded in
absolute value by `∑ η, |ν η|`. -/
theorem abs_le_sum_abs_of_isLocalExtr_pressureFunctional {ν : (κ → Bool) → ℝ}
    {β : ℝ} (hβ : β ≠ 0) {m : EuclideanSpace ℝ κ}
    (hm : IsLocalExtr (pressureFunctional ν β) m) (μ : κ) :
    |m μ| ≤ ∑ η, |ν η| := by
  rw [eq_sum_smul_spinVec_of_isLocalExtr hβ hm]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    spinVec_apply]
  calc |∑ η, ν η * tanh ⟪β • m, spinVec η⟫_ℝ * spin η μ|
      ≤ ∑ η, |ν η * tanh ⟪β • m, spinVec η⟫_ℝ * spin η μ| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ η, |ν η| := by
        refine sum_le_sum fun η _ ↦ ?_
        rw [abs_mul, abs_mul, abs_spin, mul_one]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (abs_le.mpr ⟨(neg_one_lt_tanh _).le, (tanh_lt_one _).le⟩)

private theorem overlapCumulant_le_norm (ν : (κ → Bool) → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (m : EuclideanSpace ℝ κ) :
    overlapCumulant ν (β • m) ≤ (∑ η, |ν η|) * √(Fintype.card κ) * β * ‖m‖ := by
  rw [overlapCumulant_def]
  calc ∑ η, ν η * log (cosh ⟪β • m, spinVec η⟫_ℝ)
      ≤ ∑ η, |ν η| * (√(Fintype.card κ) * β * ‖m‖) := by
        refine sum_le_sum fun η _ ↦ ?_
        have hlog0 : 0 ≤ log (cosh ⟪β • m, spinVec η⟫_ℝ) := log_nonneg (one_le_cosh _)
        calc ν η * log (cosh ⟪β • m, spinVec η⟫_ℝ)
            ≤ |ν η| * log (cosh ⟪β • m, spinVec η⟫_ℝ) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hlog0
          _ ≤ |ν η| * |⟪β • m, spinVec η⟫_ℝ| :=
              mul_le_mul_of_nonneg_left (log_cosh_le_abs _) (abs_nonneg _)
          _ ≤ |ν η| * (‖β • m‖ * ‖spinVec η‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _ = |ν η| * (√(Fintype.card κ) * β * ‖m‖) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ, norm_spinVec]
              ring
    _ = (∑ η, |ν η|) * √(Fintype.card κ) * β * ‖m‖ := by rw [← sum_mul]; ring

/-- For `β ≥ 0`, `pressureFunctional ν β` attains a global maximum on `EuclideanSpace ℝ κ`, for any
weights `ν`. -/
theorem exists_isMaxOn_pressureFunctional (ν : (κ → Bool) → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ m : EuclideanSpace ℝ κ, IsMaxOn (pressureFunctional ν β) Set.univ m := by
  rcases hβ.eq_or_lt with rfl | hβpos
  · exact ⟨0, fun m _ ↦ by simp⟩
  set C : ℝ := (∑ η, |ν η|) * √(Fintype.card κ)
  have hC : 0 ≤ C := mul_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) (sqrt_nonneg _)
  have h0ball : (0 : EuclideanSpace ℝ κ) ∈ Metric.closedBall 0 (2 * C) := by
    simp [Metric.mem_closedBall, mul_nonneg zero_le_two hC]
  obtain ⟨m₀, _, hm₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ κ) (2 * C)).exists_isMaxOn
    ⟨0, h0ball⟩ (continuous_pressureFunctional ν β).continuousOn
  refine ⟨m₀, fun m _ ↦ ?_⟩
  by_cases hm : ‖m‖ ≤ 2 * C
  · exact hm₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hm)
  · have hle : pressureFunctional ν β m ≤ pressureFunctional ν β 0 := by
      rw [pressureFunctional_zero_right, pressureFunctional_def]
      have hcum := overlapCumulant_le_norm ν hβpos.le m
      have hgt : 2 * C < ‖m‖ := not_le.mp hm
      nlinarith [mul_pos hβpos (lt_of_le_of_lt (mul_nonneg zero_le_two hC) hgt)]
    exact hle.trans (hm₀ h0ball)

/-- For `β ≥ 0` and weights `ν` with `∑ η, |ν η| ≤ 1`, `pressureFunctional ν β` attains its global
maximum at a point of the cube `[-1, 1]^κ`. -/
theorem exists_isMaxOn_pressureFunctional_cube {ν : (κ → Bool) → ℝ}
    (hν : ∑ η, |ν η| ≤ 1) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ m : EuclideanSpace ℝ κ, (∀ μ, |m μ| ≤ 1) ∧ IsMaxOn (pressureFunctional ν β) Set.univ m := by
  rcases hβ.eq_or_lt with rfl | hβpos
  · exact ⟨0, fun _ ↦ by simp, fun m _ ↦ by simp⟩
  obtain ⟨m, hm⟩ := exists_isMaxOn_pressureFunctional ν hβpos.le
  refine ⟨m, fun μ ↦ ?_, hm⟩
  exact (abs_le_sum_abs_of_isLocalExtr_pressureFunctional hβpos.ne'
    (Or.inr (hm.isLocalMax Filter.univ_mem)) μ).trans hν

/-- **Lipschitz stability of `pressureFunctional` in the column weights.** Changing `ν₁` to `ν₂`
changes `pressureFunctional · β m` by at most `|β| * √(card κ) * ‖m‖ * ∑ η, |ν₁ η - ν₂ η|`,
giving uniform convergence on every bounded subset of `EuclideanSpace ℝ κ`. -/
theorem abs_pressureFunctional_sub_le (ν₁ ν₂ : (κ → Bool) → ℝ) (β : ℝ)
    (m : EuclideanSpace ℝ κ) :
    |pressureFunctional ν₁ β m - pressureFunctional ν₂ β m| ≤
      |β| * √(Fintype.card κ) * ‖m‖ * ∑ η, |ν₁ η - ν₂ η| := by
  have hdiff : pressureFunctional ν₁ β m - pressureFunctional ν₂ β m =
      ∑ η, (ν₁ η - ν₂ η) * log (cosh ⟪β • m, spinVec η⟫_ℝ) := by
    simp only [pressureFunctional_def, overlapCumulant_def, sub_mul, sum_sub_distrib]
    ring
  rw [hdiff, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun η _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (log_nonneg (one_le_cosh _)), mul_comm (|β| * _ * _)]
  refine mul_le_mul_of_nonneg_left ((log_cosh_le_abs _).trans ?_) (abs_nonneg _)
  calc |⟪β • m, spinVec η⟫_ℝ|
      ≤ ‖β • m‖ * ‖spinVec η‖ := abs_real_inner_le_norm _ _
    _ = |β| * √(Fintype.card κ) * ‖m‖ := by
        rw [norm_smul, Real.norm_eq_abs, norm_spinVec]
        ring

end Variational

/-! ### The thermodynamic limit of the free energy -/

section Limit

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem tendsto_log_add_one_div_atTop_local :
    Tendsto (fun y : ℝ ↦ log (y + 1) / y) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
  refine h.congr fun y ↦ ?_
  simp only [Function.comp_apply, id, pow_one, one_mul]
  ring_nf

private theorem tendsto_pressureFunctional_eval {α : Type*} {l : Filter α}
    {ι : α → Type*} [∀ a, Fintype (ι a)] (ξ : ∀ a, κ → ι a → Bool) (ν : (κ → Bool) → ℝ)
    (hν : ∀ η, Tendsto (fun a ↦ columnFreq (ξ a) η) l (𝓝 (ν η)))
    (β : ℝ) (m : EuclideanSpace ℝ κ) :
    Tendsto (fun a ↦ pressureFunctional (columnFreq (ξ a)) β m) l
      (𝓝 (pressureFunctional ν β m)) := by
  simp only [pressureFunctional_def, overlapCumulant_def]
  exact (tendsto_const_nhds.add (tendsto_finsetSum univ fun η _ ↦
    (hν η).mul_const _)).sub tendsto_const_nhds

private theorem sum_abs_eq_one_of_tendsto_columnFreq {α : Type*} {l : Filter α} [l.NeBot]
    {ι : α → Type*} [∀ a, Fintype (ι a)]
    (hcard : Tendsto (fun a ↦ Fintype.card (ι a)) l atTop)
    (ξ : ∀ a, κ → ι a → Bool) (ν : (κ → Bool) → ℝ)
    (hν : ∀ η, Tendsto (fun a ↦ columnFreq (ξ a) η) l (𝓝 (ν η))) :
    ∑ η, |ν η| = 1 := by
  have hν0 : ∀ η, 0 ≤ ν η := fun η ↦ ge_of_tendsto' (hν η) fun a ↦ columnFreq_nonneg _ _
  have hsum := tendsto_finsetSum (univ : Finset (κ → Bool)) fun η _ ↦ hν η
  have h1 : Tendsto (fun a ↦ ∑ η, columnFreq (ξ a) η) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcard.eventually (eventually_ge_atTop 1)] with a ha
    have : Nonempty (ι a) := Fintype.card_pos_iff.mp ha
    exact (sum_columnFreq (ξ a)).symm
  rw [sum_congr rfl fun η _ ↦ abs_of_nonneg (hν0 η)]
  exact tendsto_nhds_unique hsum h1

private theorem tendsto_log_hopfieldPartition_div_zero {α : Type*} {l : Filter α}
    {ι : α → Type*} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (hcard : Tendsto (fun a ↦ Fintype.card (ι a)) l atTop)
    (ξ : ∀ a, κ → ι a → Bool) (ν : (κ → Bool) → ℝ) :
    Tendsto (fun a ↦ log (hopfieldPartition (ξ a) 0) / Fintype.card (ι a)) l
      (𝓝 (⨆ m, pressureFunctional ν 0 m)) := by
  simp only [pressureFunctional_zero_left, ciSup_const]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hcard.eventually (eventually_ge_atTop 1)] with a ha
  have hN : (Fintype.card (ι a) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp ha)
  rw [hopfieldPartition_zero, log_pow, mul_div_cancel_left₀ _ hN]

omit [DecidableEq κ] in
private theorem norm_le_sqrt_card_of_abs_le_one {m : EuclideanSpace ℝ κ}
    (hm : ∀ μ, |m μ| ≤ 1) : ‖m‖ ≤ √(Fintype.card κ) := by
  rw [← sqrt_sq (norm_nonneg m)]
  refine sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ μ : κ, m μ ^ 2 ≤ ∑ _μ : κ, (1 : ℝ) :=
        sum_le_sum fun μ _ ↦ by nlinarith [hm μ, abs_nonneg (m μ), sq_abs (m μ)]
    _ = Fintype.card κ := by simp

private theorem pressureFunctional_sub_le_of_abs_le_one (ν₁ ν₂ : (κ → Bool) → ℝ) (β : ℝ)
    {m : EuclideanSpace ℝ κ} (hm : ∀ μ, |m μ| ≤ 1) :
    pressureFunctional ν₁ β m - pressureFunctional ν₂ β m ≤
      |β| * Fintype.card κ * ∑ η, |ν₁ η - ν₂ η| := by
  have hstab := (abs_le.mp (abs_pressureFunctional_sub_le ν₁ ν₂ β m)).right
  have hmnorm : |β| * √(Fintype.card κ) * ‖m‖ ≤ |β| * Fintype.card κ := by
    calc |β| * √(Fintype.card κ) * ‖m‖
        ≤ |β| * √(Fintype.card κ) * √(Fintype.card κ) :=
          mul_le_mul_of_nonneg_left (norm_le_sqrt_card_of_abs_le_one hm) (by positivity)
      _ = |β| * Fintype.card κ := by rw [mul_assoc, mul_self_sqrt (Nat.cast_nonneg _)]
  have hsum : 0 ≤ ∑ η, |ν₁ η - ν₂ η| := sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith

private theorem tendsto_log_hopfieldPartition_div_pos {α : Type*} {l : Filter α} [l.NeBot]
    {ι : α → Type*} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (hcard : Tendsto (fun a ↦ Fintype.card (ι a)) l atTop)
    (ξ : ∀ a, κ → ι a → Bool) (ν : (κ → Bool) → ℝ)
    (hν : ∀ η, Tendsto (fun a ↦ columnFreq (ξ a) η) l (𝓝 (ν η)))
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun a ↦ log (hopfieldPartition (ξ a) β) / Fintype.card (ι a)) l
      (𝓝 (⨆ m, pressureFunctional ν β m)) := by
  have hν1 : ∑ η, |ν η| = 1 := sum_abs_eq_one_of_tendsto_columnFreq hcard ξ ν hν
  obtain ⟨m₀, _, hm₀max⟩ := exists_isMaxOn_pressureFunctional_cube hν1.le hβ.le
  have hsup : (⨆ m, pressureFunctional ν β m) = pressureFunctional ν β m₀ :=
    le_antisymm (ciSup_le fun m ↦ hm₀max trivial)
      (le_ciSup (f := pressureFunctional ν β)
        ⟨pressureFunctional ν β m₀, Set.forall_mem_range.mpr fun m ↦ hm₀max trivial⟩ m₀)
  rw [hsup]
  have herr : Tendsto (fun a ↦ |β| * Fintype.card κ * ∑ η, |columnFreq (ξ a) η - ν η|) l (𝓝 0) := by
    have hs : Tendsto (fun a ↦ ∑ η, |columnFreq (ξ a) η - ν η|) l (𝓝 0) := by
      simpa using tendsto_finsetSum (univ : Finset (κ → Bool)) fun η _ ↦
        ((hν η).sub (tendsto_const_nhds (x := ν η))).abs
    simpa using hs.const_mul (|β| * Fintype.card κ)
  have hlog : Tendsto
      (fun a ↦ (Fintype.card κ : ℝ) * log (Fintype.card (ι a) + 1) / Fintype.card (ι a)) l
      (𝓝 0) := by
    have h := (tendsto_log_add_one_div_atTop_local.comp
      (tendsto_natCast_atTop_atTop.comp hcard)).const_mul (Fintype.card κ : ℝ)
    simpa [Function.comp_def, mul_div_assoc] using h
  have hup : Tendsto (fun a ↦ pressureFunctional ν β m₀ +
      (|β| * Fintype.card κ * ∑ η, |columnFreq (ξ a) η - ν η|) +
      Fintype.card κ * log (Fintype.card (ι a) + 1) / Fintype.card (ι a)) l
      (𝓝 (pressureFunctional ν β m₀)) := by
    simpa using (tendsto_const_nhds.add herr).add hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_pressureFunctional_eval ξ ν hν β m₀) hup ?_ ?_
  · filter_upwards [hcard.eventually (eventually_ge_atTop 1)] with a ha
    have : Nonempty (ι a) := Fintype.card_pos_iff.mp ha
    exact pressureFunctional_columnFreq_le_log_div (ξ a) hβ.le m₀
  · refine Eventually.of_forall fun a ↦ ?_
    obtain ⟨m, hmcube, hle⟩ := exists_log_hopfieldPartition_div_le (ξ a) β
    linarith [pressureFunctional_sub_le_of_abs_le_one (columnFreq (ξ a)) ν β hmcube,
      isMaxOn_iff.mp hm₀max m (Set.mem_univ m)]

/-- **Thermodynamic limit of the free energy (general site families).** Along any filter `l` where
the site count `Fintype.card (ι a)` tends to infinity and the column-type frequencies converge to
`ν`, for every `β ≥ 0` the normalized log partition function converges to
`⨆ m, pressureFunctional ν β m`. -/
theorem tendsto_log_hopfieldPartition_div_of_tendsto_card {α : Type*} {l : Filter α}
    {ι : α → Type*} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (hcard : Tendsto (fun a ↦ Fintype.card (ι a)) l atTop)
    (ξ : ∀ a, κ → ι a → Bool) (ν : (κ → Bool) → ℝ)
    (hν : ∀ η, Tendsto (fun a ↦ columnFreq (ξ a) η) l (𝓝 (ν η)))
    {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun a ↦ log (hopfieldPartition (ξ a) β) / Fintype.card (ι a)) l
      (𝓝 (⨆ m, pressureFunctional ν β m)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  rcases hβ.eq_or_lt with rfl | hβpos
  · exact tendsto_log_hopfieldPartition_div_zero hcard ξ ν
  · exact tendsto_log_hopfieldPartition_div_pos hcard ξ ν hν hβpos

/-- **Thermodynamic limit of the Hopfield free energy.** If the column-type frequencies of patterns
`ξ N` on `Fin N` converge to `ν` for every column type `η`, then for every `β ≥ 0`,
`log (hopfieldPartition (ξ N) β) / N → ⨆ m, pressureFunctional ν β m`. -/
theorem tendsto_log_hopfieldPartition_div (ξ : ∀ N : ℕ, κ → Fin N → Bool)
    (ν : (κ → Bool) → ℝ) (hν : ∀ η, Tendsto (fun N ↦ columnFreq (ξ N) η) atTop (𝓝 (ν η)))
    {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun N : ℕ ↦ log (hopfieldPartition (ξ N) β) / N) atTop
      (𝓝 (⨆ m, pressureFunctional ν β m)) := by
  have hcard : Tendsto (fun N : ℕ ↦ Fintype.card (Fin N)) atTop atTop := by
    simp only [Fintype.card_fin]
    exact tendsto_id
  simpa [Fintype.card_fin] using
    tendsto_log_hopfieldPartition_div_of_tendsto_card hcard ξ ν hν hβ

end Limit

/-! ### Concrete checks and sharpness examples -/

section Examples

private theorem hopfieldPartition_fin_one (ξ : Fin 1 → Fin 1 → Bool) (β : ℝ) :
    hopfieldPartition ξ β = 2 * exp (β / 2) := by
  rw [hopfieldPartition_def]
  have hnorm (x : Fin 1 → Bool) : ‖overlap ξ x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [overlap_apply, spinOverlap_def, dotProduct, mul_pow]
  simp only [Fintype.card_fin, Nat.cast_one, mul_one, hnorm, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, pow_one, Nat.cast_ofNat]

private theorem iSup_pressureFunctional_neg_one_eq_zero {ν : (Fin 1 → Bool) → ℝ}
    (hν0 : ∀ η, 0 ≤ ν η) :
    (⨆ m : EuclideanSpace ℝ (Fin 1), pressureFunctional ν (-1) m) = 0 := by
  refine Real.iSup_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
  let r : ℝ := max 0 (2 * (|B| + 1))
  let m : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ r
  have hle : pressureFunctional ν (-1) m ≤ B := hB ⟨m, rfl⟩
  have hnorm : ‖m‖ ^ 2 = r ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [m]
  have hcum : 0 ≤ overlapCumulant ν ((-1 : ℝ) • m) :=
    sum_nonneg fun η _ ↦ mul_nonneg (hν0 η) (log_nonneg (one_le_cosh _))
  rw [pressureFunctional_def, hnorm] at hle
  have hr : 0 ≤ r := le_max_left _ _
  have hB' : 2 * (|B| + 1) ≤ r := le_max_right _ _
  nlinarith [le_abs_self B, log_nonneg one_le_two]

private theorem log_two_sub_half_le_log_hopfieldPartition_neg_one_div
    {N : ℕ} (hN : 1 ≤ N) (ξ : Fin 1 → Fin N → Bool) :
    log 2 - 1 / 2 ≤ log (hopfieldPartition ξ (-1)) / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hZ : (2 : ℝ) ^ N * exp (-(N / 2)) ≤ hopfieldPartition ξ (-1) := by
    rw [hopfieldPartition_def]
    have hterm (x : Fin N → Bool) :
        exp (-(N / 2)) ≤ exp ((-1 : ℝ) * Fintype.card (Fin N) * ‖overlap ξ x‖ ^ 2 / 2) := by
      refine exp_le_exp.mpr ?_
      have hnorm : ‖overlap ξ x‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [Fin.sum_univ_one, overlap_apply]
        nlinarith [abs_spinOverlap_le_one (ξ 0) x, abs_nonneg (spinOverlap (ξ 0) x),
          sq_abs (spinOverlap (ξ 0) x)]
      rw [Fintype.card_fin]
      nlinarith
    calc (2 : ℝ) ^ N * exp (-(N / 2))
        = ∑ _x : Fin N → Bool, exp (-(N / 2)) := by simp [Fintype.card_bool]
      _ ≤ ∑ x : Fin N → Bool, exp ((-1 : ℝ) * Fintype.card (Fin N) * ‖overlap ξ x‖ ^ 2 / 2) :=
          sum_le_sum fun x _ ↦ hterm x
  have hlog := log_le_log (by positivity) hZ
  rw [log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp] at hlog
  rw [le_div_iff₀ hN']
  linarith

/-- Concrete check (`N = 1`, `P = 1`): `Z_1 = 2 exp (β / 2)`, so `(1 / 1) log Z_1 = log 2 + β / 2`,
and the upper bound at `m = 1` reduces to `log 2 + β / 2 ≤ 2 * log 2 + log (cosh β) - β / 2`. -/
example (ξ : Fin 1 → Fin 1 → Bool) (β : ℝ) :
    log (hopfieldPartition ξ β) / Fintype.card (Fin 1) = log 2 + β / 2 ∧
      log (hopfieldPartition ξ β) / Fintype.card (Fin 1) ≤
        log 2 + log (cosh β) - β / 2 + log 2 := by
  have hval : log (hopfieldPartition ξ β) / Fintype.card (Fin 1) = log 2 + β / 2 := by
    rw [hopfieldPartition_fin_one, Fintype.card_fin, Nat.cast_one, div_one,
      log_mul two_ne_zero (exp_pos _).ne', log_exp]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hlog := log_le_log (exp_pos β) (exp_le_two_mul_cosh β)
  rw [log_exp, log_mul two_ne_zero (cosh_pos β).ne'] at hlog
  linarith

/-- Concrete check (`β = 0`, `N ≥ 1`): both sides of the lower bound equal `log 2`. -/
example {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ξ : κ → ι → Bool) (m : EuclideanSpace ℝ κ) :
    log (hopfieldPartition ξ 0) / Fintype.card ι = log 2 ∧
      pressureFunctional (columnFreq ξ) 0 m = log 2 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨by rw [hopfieldPartition_zero, log_pow, mul_div_cancel_left₀ _ hN],
    pressureFunctional_zero_left _ _⟩

/-- Sharpness of `[Nonempty ι]` in `pressureFunctional_columnFreq_le_log_div`: on empty sites,
`Z = 1` gives `log Z / 0 = 0 < log 2 = pressureFunctional (columnFreq ξ) β 0`. -/
example (ξ : Fin 1 → Fin 0 → Bool) (β : ℝ) :
    log (hopfieldPartition ξ β) / Fintype.card (Fin 0) <
      pressureFunctional (columnFreq ξ) β 0 := by
  simp [log_pos one_lt_two]

/-- Sharpness of `0 ≤ β` in `pressureFunctional_columnFreq_le_log_div`: at `N = 1`, `P = 1`,
`β = -1`, `log Z_1 / 1 = log 2 - 1 / 2 < log 2 = pressureFunctional (columnFreq ξ) (-1) 0`. -/
example (ξ : Fin 1 → Fin 1 → Bool) :
    log (hopfieldPartition ξ (-1)) / Fintype.card (Fin 1) <
      pressureFunctional (columnFreq ξ) (-1) 0 := by
  rw [hopfieldPartition_fin_one, Fintype.card_fin, Nat.cast_one, div_one,
    log_mul two_ne_zero (exp_pos _).ne', log_exp, pressureFunctional_zero_right]
  linarith

/-- Sharpness of `0 ≤ β` in `tendsto_log_hopfieldPartition_div`: at `P = 1`, `β = -1`,
`pressureFunctional ν (-1)` is unbounded above so `⨆ m, pressureFunctional ν (-1) m = 0`, whereas
`log (hopfieldPartition (ξ N) (-1)) / N ≥ log 2 - 1 / 2 > 0` for every `N ≥ 1`. -/
example :
    ∃ (ξ : ∀ N : ℕ, Fin 1 → Fin N → Bool) (ν : (Fin 1 → Bool) → ℝ),
      (∀ η, Tendsto (fun N ↦ columnFreq (ξ N) η) atTop (𝓝 (ν η))) ∧
        ¬ Tendsto (fun N : ℕ ↦ log (hopfieldPartition (ξ N) (-1)) / N) atTop
          (𝓝 (⨆ m, pressureFunctional ν (-1) m)) := by
  let ξ : ∀ N : ℕ, Fin 1 → Fin N → Bool := fun _ _ _ ↦ false
  let ν : (Fin 1 → Bool) → ℝ := fun η ↦ if η = fun _ ↦ false then 1 else 0
  refine ⟨ξ, ν, fun η ↦ tendsto_const_nhds.congr' ?_, fun htend ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
    by_cases hη : η = fun _ ↦ false
    · subst hη; simp [ξ, ν, columnFreq_def, hN']
    · have hne : (fun _ : Fin 1 ↦ false) ≠ η := Ne.symm hη
      simp [ξ, ν, columnFreq_def, hη, hne]
  · have hν0 : ∀ η, 0 ≤ ν η := fun η ↦ by by_cases hη : η = fun _ ↦ false <;> simp [ν, hη]
    rw [iSup_pressureFunctional_neg_one_eq_zero hν0] at htend
    have hhalf : (1 / 2 : ℝ) < log 2 := by
      have h := add_one_lt_exp (by norm_num : (-(1 / 2) : ℝ) ≠ 0)
      rw [exp_neg] at h
      have hexp : exp (1 / 2) < 2 := by
        rw [lt_inv_comm₀ (by norm_num) (exp_pos _)] at h
        linarith
      linarith [log_lt_log (exp_pos _) hexp, log_exp (1 / 2)]
    have hge : ∀ᶠ N : ℕ in atTop, log 2 - 1 / 2 ≤ log (hopfieldPartition (ξ N) (-1)) / N := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact log_two_sub_half_le_log_hopfieldPartition_neg_one_div hN (ξ N)
    linarith [ge_of_tendsto htend hge]

/-- Sharpness of `β ≠ 0` in `eq_sum_smul_spinVec_of_isLocalExtr`: at `β = 0`, `m = 1` is a local
extremum of `pressureFunctional ν 0`, while the mean-field right-hand side is `0 ≠ 1`. -/
example (ν : (Fin 1 → Bool) → ℝ) :
    let m : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    IsLocalExtr (pressureFunctional ν 0) m ∧
      m ≠ ∑ η, (ν η * tanh ⟪(0 : ℝ) • m, spinVec η⟫_ℝ) • spinVec η := by
  intro m
  refine ⟨Or.inr (Filter.Eventually.of_forall fun x ↦ by simp), fun heq ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  simp [m] at h0

/-- Sharpness of `0 ≤ β` in `exists_isMaxOn_pressureFunctional`: at `P = 1`, `ν = 0`, `β = -1`,
`pressureFunctional 0 (-1) m = log 2 + ‖m‖ ^ 2 / 2` has no global maximizer. -/
example :
    ¬ ∃ m : EuclideanSpace ℝ (Fin 1), IsMaxOn (pressureFunctional (fun _ ↦ 0) (-1)) Set.univ m := by
  rintro ⟨m, hm⟩
  let m' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ ‖m‖ + 1
  have hle : pressureFunctional (fun _ ↦ 0) (-1) m' ≤ pressureFunctional (fun _ ↦ 0) (-1) m :=
    isMaxOn_iff.mp hm m' (Set.mem_univ m')
  have hnorm : ‖m'‖ ^ 2 = (‖m‖ + 1) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [m']
  simp only [pressureFunctional_def, overlapCumulant_def, zero_mul, sum_const_zero, add_zero,
    hnorm] at hle
  nlinarith [norm_nonneg m]

/-- Sharpness of `hcard` in `tendsto_log_hopfieldPartition_div_of_tendsto_card`: for constant
`N = 1` sites and `β = 1`, the column frequencies converge, yet `log Z_1 / 1 = log 2 + 1 / 2` does
not converge to `⨆ m, pressureFunctional ν 1 m = log 2`. -/
example :
    let ξ : ∀ _n : ℕ, Fin 1 → Fin 1 → Bool := fun _ _ _ ↦ false
    let ν : (Fin 1 → Bool) → ℝ := columnFreq (ξ 0)
    (∀ η, Tendsto (fun n ↦ columnFreq (ξ n) η) atTop (𝓝 (ν η))) ∧
      ¬ Tendsto (fun n ↦ log (hopfieldPartition (ξ n) 1) / Fintype.card (Fin 1)) atTop
        (𝓝 (⨆ m, pressureFunctional ν 1 m)) := by
  intro ξ ν
  refine ⟨fun η ↦ tendsto_const_nhds, fun htend ↦ ?_⟩
  have hle (m : EuclideanSpace ℝ (Fin 1)) : pressureFunctional ν 1 m ≤ log 2 := by
    have hcum : overlapCumulant ν ((1 : ℝ) • m) = log (cosh (m 0)) := by
      rw [overlapCumulant_def, one_smul, sum_columnFreq_mul]
      simp [ξ, PiLp.inner_apply, spinVec_apply]
    have hnorm : ‖m‖ ^ 2 = (m 0) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp
    rw [pressureFunctional_def, hcum, hnorm, one_mul]
    have hc := log_le_log (cosh_pos (m 0)) (cosh_le_exp_half_sq (m 0))
    rw [log_exp] at hc
    linarith
  have hsup : (⨆ m, pressureFunctional ν 1 m) = log 2 :=
    le_antisymm (ciSup_le hle) (by
      simpa [pressureFunctional_zero_right] using
        le_ciSup (f := pressureFunctional ν 1) ⟨log 2, Set.forall_mem_range.mpr hle⟩ 0)
  have hconst : Tendsto (fun n ↦ log (hopfieldPartition (ξ n) 1) / Fintype.card (Fin 1))
      atTop (𝓝 (log 2 + 1 / 2)) := by
    have heq (n : ℕ) : log (hopfieldPartition (ξ n) 1) / Fintype.card (Fin 1) = log 2 + 1 / 2 := by
      rw [hopfieldPartition_fin_one, Fintype.card_fin, Nat.cast_one, div_one,
        log_mul two_ne_zero (exp_pos _).ne', log_exp]
    simp_rw [heq]
    exact tendsto_const_nhds
  rw [hsup] at htend
  linarith [tendsto_nhds_unique hconst htend]

end Examples

end TauCeti.Hopfield
