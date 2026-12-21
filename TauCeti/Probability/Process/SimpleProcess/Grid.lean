/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.SimpleStrategy.Basic
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Data.Finsupp.Single

/-!
# Simple processes on a grid

For a nondecreasing grid `τ 0 ≤ τ 1 ≤ ⋯ ≤ τ n` of times and heights `a j` known at time `τ j` and
bounded, `SimpleProcess.ofGridSeq τ n a` is the simple process with value `0` at `⊥` and height
`a j` on the interval `(τ j, τ (j + 1)]` for `j < n`:

`ofGridSeq τ n a t ω = ∑_{j < n} 1_{(τ j, τ (j + 1)]}(t) a j ω`  (`ofGridSeq_apply`),

whose elementary integral against a process `X` is

`(ofGridSeq τ n a ●[B] X) t ω = ∑_{j < n} B (a j ω) (X (min (τ (j + 1)) t) ω - X (min (τ j) t) ω)`
(`integral_ofGridSeq_apply`).

Repeated grid times are allowed: a repeated pair `(τ j, τ (j + 1))` adds its heights, and an empty
interval `(τ j, τ j]` contributes nothing to the process nor to the integral. For real heights,
these are the holding `TauCeti.Finance.simpleHolding τ n a` and the gains
`TauCeti.Finance.simpleGains τ n a X` of a simple trading strategy (`coe_ofGridSeq`,
`integral_ofGridSeq`), so that the results on simple strategies apply to the simple processes
built on a grid, and conversely.

The file also states the elementary integral of the simple processes `ofNat W n` on `ℕ` with
real heights against a real process, in the form of the discrete martingale transforms of
`MeasureTheory.Submartingale.sum_mul_sub'`: at time `t` it is
`∑_{k < min n t} W (k + 1) (X (k + 1) - X k)` (`integral_real_ofNat_apply`).

## Main definitions

* `TauCeti.SimpleProcess.ofGridSeq τ n a`: the simple process with height `a j` on
  `(τ j, τ (j + 1)]` for `j < n`.

## Main statements

* `TauCeti.SimpleProcess.ofGridSeq_apply`, `TauCeti.SimpleProcess.integral_ofGridSeq_apply`: the
  process and the elementary integral of `ofGridSeq τ n a`.
* `TauCeti.SimpleProcess.coe_ofGridSeq`, `TauCeti.SimpleProcess.integral_ofGridSeq`: for real
  heights, they are the simple holding and the simple gains of `TauCeti.Finance`.
* `TauCeti.SimpleProcess.integral_real_ofNat`, `integral_real_ofNat_apply`,
  `integral_real_ofNat_apply_self`: on `ℕ`, the elementary integral of `ofNat W n` against a real
  process is the discrete martingale transform.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace SimpleProcess

section Grid

variable {ι Ω E : Type*} [Preorder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Filtration ι mΩ}

/-- The simple process with value `0` at `⊥` and height `a j` on `(τ j, τ (j + 1)]` for `j < n`,
for a grid `τ` nondecreasing up to `n` and heights `a j` bounded and strongly measurable for
`𝓕 (τ j)`. A repeated pair `(τ j, τ (j + 1))` adds its heights. -/
def ofGridSeq (τ : ℕ → ι) (n : ℕ) (a : ℕ → Ω → E) (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[𝓕 (τ j)] (a j)) (hb : ∀ j < n, ∃ C, ∀ ω, ‖a j ω‖ ≤ C) :
    SimpleProcess E 𝓕 where
  valueBot := 0
  value := ∑ j ∈ Finset.range n, Finsupp.single (τ j, τ (j + 1)) (a j)
  le_of_mem_support_value p hp := by
    classical
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finsupp.support_finsetSum_single_subset _ _ _ hp)
    have hj : j < n := Finset.mem_range.1 hj
    exact hτ (Set.mem_Iic.2 hj.le) (Set.mem_Iic.2 hj) j.le_succ
  stronglyMeasurable_valueBot := stronglyMeasurable_zero
  stronglyMeasurable_value' p _ := by
    classical
    rw [_root_.sum_apply]
    refine Finset.stronglyMeasurable_sum _ fun j hj ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact ha j (Finset.mem_range.1 hj)
    · exact stronglyMeasurable_zero
  bounded_valueBot := ⟨0, by simp⟩
  bounded_value := by
    classical
    choose! C hC using hb
    refine ⟨∑ j ∈ Finset.range n, max 0 (C j), fun p _ ω ↦ ?_⟩
    rw [_root_.sum_apply, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [Finsupp.single_apply]
    split_ifs
    · exact (hC j (Finset.mem_range.1 hj) ω).trans (le_max_right _ _)
    · simp

variable {τ : ℕ → ι} {n : ℕ} {a : ℕ → Ω → E} (hτ : MonotoneOn τ (Set.Iic n))
  (ha : ∀ j < n, StronglyMeasurable[𝓕 (τ j)] (a j)) (hb : ∀ j < n, ∃ C, ∀ ω, ‖a j ω‖ ≤ C)

@[simp] theorem valueBot_ofGridSeq : (ofGridSeq τ n a hτ ha hb).valueBot = 0 := (rfl)

@[simp] theorem value_ofGridSeq :
    (ofGridSeq τ n a hτ ha hb).value =
      ∑ j ∈ Finset.range n, Finsupp.single (τ j, τ (j + 1)) (a j) :=
  (rfl)

/-- A sum over the intervals of `ofGridSeq τ n a`, of a function additive in the height, is the
sum over the intervals `(τ j, τ (j + 1)]` for `j < n`. -/
theorem sum_value_ofGridSeq {M : Type*} [AddCommMonoid M] {g : ι × ι → (Ω → E) → M}
    (h_zero : ∀ p, g p 0 = 0) (h_add : ∀ p v w, g p (v + w) = g p v + g p w) :
    (ofGridSeq τ n a hτ ha hb).value.sum g =
      ∑ j ∈ Finset.range n, g (τ j, τ (j + 1)) (a j) :=
  Finsupp.sum_finsetSum_single_index h_zero h_add

/-- The process of `ofGridSeq τ n a` is `∑_{j < n} 1_{(τ j, τ (j + 1)]}(t) a j ω`. -/
theorem ofGridSeq_apply (t : ι) (ω : Ω) :
    ofGridSeq τ n a hτ ha hb t ω =
      ∑ j ∈ Finset.range n, (Set.Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ a j ω) t := by
  simp only [coe_apply, valueBot_ofGridSeq, Pi.zero_apply, Set.indicator_zero, zero_add]
  exact sum_value_ofGridSeq (g := fun p v ↦ (Set.Ioc p.1 p.2).indicator (fun _ ↦ v ω) t) _ _ _
    (fun _ ↦ by simp) fun _ _ _ ↦ by
      simp only [Pi.add_apply]; exact congrFun (Set.indicator_add _ _ _) _

/-- The simple process of the empty grid is `0`. -/
@[simp]
theorem ofGridSeq_zero (τ : ℕ → ι) (a : ℕ → Ω → E) (hτ : MonotoneOn τ (Set.Iic 0))
    (ha : ∀ j < 0, StronglyMeasurable[𝓕 (τ j)] (a j)) (hb : ∀ j < 0, ∃ C, ∀ ω, ‖a j ω‖ ≤ C) :
    ofGridSeq τ 0 a hτ ha hb = 0 := by
  ext1
  · rfl
  · simp

end Grid

section Integral

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {𝓕 : Filtration ι mΩ} {B : E →L[ℝ] F →L[ℝ] G}
  {τ : ℕ → ι} {n : ℕ}

/-- The elementary integral of `ofGridSeq τ n a` against `X` is
`∑_{j < n} B (a j ω) (X (min (τ (j + 1)) t) ω - X (min (τ j) t) ω)`. -/
theorem integral_ofGridSeq_apply {a : ℕ → Ω → E} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[𝓕 (τ j)] (a j)) (hb : ∀ j < n, ∃ C, ∀ ω, ‖a j ω‖ ≤ C)
    (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (ofGridSeq τ n a hτ ha hb ●[B] X) t ω =
      ∑ j ∈ Finset.range n, B (a j ω) (X (min (τ (j + 1)) t) ω - X (min (τ j) t) ω) := by
  rw [integral_apply]
  exact sum_value_ofGridSeq (g := fun p v ↦ B (v ω) (X (min p.2 t) ω - X (min p.1 t) ω)) _ _ _
    (fun _ ↦ by simp) fun _ _ _ ↦ by simp

variable {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
  (ha : ∀ j < n, StronglyMeasurable[𝓕 (τ j)] (a j)) (hb : ∀ j < n, ∃ C, ∀ ω, ‖a j ω‖ ≤ C)

/-- For real heights, the process of `ofGridSeq τ n a` is the holding
`TauCeti.Finance.simpleHolding τ n a` of a simple trading strategy. -/
theorem coe_ofGridSeq : ⇑(ofGridSeq τ n a hτ ha hb) = Finance.simpleHolding τ n a := by
  ext t ω
  rw [ofGridSeq_apply, Finance.simpleHolding_def]

/-- For real heights and a real integrator, the elementary integral of `ofGridSeq τ n a` against
`X` is the gains `TauCeti.Finance.simpleGains τ n a X` of a simple trading strategy. -/
theorem integral_ofGridSeq (X : ι → Ω → ℝ) :
    (ofGridSeq τ n a hτ ha hb ● X) = Finance.simpleGains τ n a X := by
  ext t ω
  rw [integral_ofGridSeq_apply, Finance.simpleGains_def]
  simp

end Integral

/-! ### Real simple processes on `ℕ` -/

section Nat

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ}
  (W : ℕ → Ω → ℝ) (n : ℕ) (hW0 : StronglyMeasurable[𝓕 0] (W 0))
  (hW : ∀ k < n, StronglyMeasurable[𝓕 k] (W (k + 1))) {C : ℝ} (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C)

/-- On `ℕ`, the elementary integral of the real simple process `ofNat W n` against a real process
`X` is the discrete martingale transform `∑_{k < min n t} W (k + 1) ω (X (k + 1) ω - X k ω)`. -/
theorem integral_real_ofNat_apply (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    (ofNat W n hW0 hW hC ● X) t ω =
      ∑ k ∈ Finset.range (min n t), W (k + 1) ω * (X (k + 1) ω - X k ω) := by
  simp [integral_ofNat_apply]

/-- On `ℕ`, the elementary integral of the real simple process `ofNat W n` against a real process
`X` is the discrete martingale transform `t ↦ ∑_{k < min n t} W (k + 1) (X (k + 1) - X k)`. -/
theorem integral_real_ofNat (X : ℕ → Ω → ℝ) :
    (ofNat W n hW0 hW hC ● X) =
      fun t ↦ ∑ k ∈ Finset.range (min n t), W (k + 1) * (X (k + 1) - X k) := by
  ext t ω
  simp [integral_real_ofNat_apply]

/-- On `ℕ`, at time `n` the elementary integral of the real simple process `ofNat W n` against a
real process `X` is the discrete martingale transform `∑_{k < n} W (k + 1) (X (k + 1) - X k)`,
as in `MeasureTheory.Submartingale.sum_mul_sub'`. -/
theorem integral_real_ofNat_apply_self (X : ℕ → Ω → ℝ) :
    (ofNat W n hW0 hW hC ● X) n = ∑ k ∈ Finset.range n, W (k + 1) * (X (k + 1) - X k) := by
  simp only [integral_real_ofNat, min_self]

end Nat

end SimpleProcess

end TauCeti
