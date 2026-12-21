/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Data.Finsupp.Single
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.Order.Cadlag

/-!
# Simple processes and the elementary integral

A *simple process* `V : SimpleProcess E 𝓕`, for a filtration `𝓕` on a time index `ι` with a
least element `⊥`, is the data of a value `valueBot` at `⊥`, strongly measurable for `𝓕 ⊥`,
and of finitely many heights `value (s, t)` on intervals `(s, t]` with `s ≤ t`, each strongly
measurable for `𝓕 s`; all of them are bounded uniformly in `ω`. The heights take values in an
arbitrary real normed space `E`, with no separability, so that operator-valued integrands
`E = F →L[ℝ] G` are covered. The process it defines is
`V t ω = 1_{t = ⊥} valueBot ω + ∑_{(s, t')} 1_{(s, t']}(t) value (s, t') ω`.

A simple process is a *presentation*, not a process: the intervals may overlap (their heights
then add up) and the coercion to processes is not injective. The algebraic operations act on the
data, which makes `SimpleProcess E 𝓕` a real vector space and the coercion to processes additive
and homogeneous.

The *elementary integral* of `V` against a process `X : ι → Ω → F`, paired by a continuous
bilinear map `B : E →L[ℝ] F →L[ℝ] G`, is
`(V ●[B] X) t ω = ∑_{(s, t')} B (value (s, t') ω) (X (min t' t) ω - X (min s t) ω)`,
with the notation `V ● X` for real `V` and `X` and `B` the multiplication, and `V ●L X` for
operator-valued `V` and `B` the evaluation. The value at `⊥` plays no role. These are the
integrands and the integral which the stochastic integrals against martingales and
semimartingales extend.

## Main definitions

* `TauCeti.SimpleProcess E 𝓕`: simple processes with values in `E`.
* `TauCeti.SimpleProcess.toFun`: the process of a simple process (a coercion).
* `TauCeti.SimpleProcess.integral B V X`: the elementary integral `V ●[B] X`.
* `TauCeti.SimpleProcess.integralEval V X`: the elementary integral `V ●L X` of an
  operator-valued simple process, paired with `X` by evaluation.
* `TauCeti.SimpleProcess.ofGridSeq`: the simple process of a finite sequence of heights on the
  intervals `(τ j, τ (j + 1)]` of a grid.
* `TauCeti.SimpleProcess.ofNat`: on `ℕ`, the simple process of a sequence of heights on the
  intervals `(k, k + 1]`.

## Main statements

* `TauCeti.SimpleProcess.coe_add`, `coe_smul`: the coercion to processes is linear.
* `TauCeti.SimpleProcess.integral_add_left`, `integral_add_right`, …: the elementary integral is
  bilinear in the simple process and in the integrator.
* `TauCeti.SimpleProcess.integral_apply_congr`: `(V ●[B] X) t ω` depends only on the path of `X`
  at `ω` up to time `t`.
* `TauCeti.SimpleProcess.stoppedProcess_integral`: the elementary integral commutes with
  stopping at any random time.
* `TauCeti.SimpleProcess.stronglyAdapted_integral`,
  `TauCeti.SimpleProcess.isRightContinuous_integral`: the elementary integral of an adapted
  (resp. right-continuous) process is adapted (resp. right-continuous).
* `TauCeti.SimpleProcess.isStronglyPredictable`: simple processes are strongly predictable.
* `TauCeti.SimpleProcess.integral_ofGridSeq_apply_grid`: at a point `τ i` of the grid, the
  elementary integral of `ofGridSeq τ n a` is `∑_{j < i} B (a j) (X (τ (j + 1)) - X (τ j))`.
* `TauCeti.SimpleProcess.integral_ofNat_apply`: on `ℕ`, the elementary integral is the discrete
  martingale transform `∑_{k < min n t} B (W (k + 1)) (X (k + 1) - X k)`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.

## Provenance

The definitions of `SimpleProcess`, of its vector space structure, of `toFun`, `integral` and
`ofNat` follow brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), file
`BrownianMotion/StochasticIntegral/SimpleProcess.lean`, by Rémy Degenne and Thomas Zhu. Here the
integral is written with `min` rather than with a process stopped at a constant time, and
`ofNat` is built from `ofGridSeq`, which is not in that file. The statements and proofs about them
were written for this file from the mathematics.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace TauCeti

section Defs

variable {ι Ω : Type*} [Preorder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}

/-- A **simple process**: a value at `⊥` and a finitely supported family of heights on intervals
`(s, t]` with `s ≤ t`, the height on `(s, t]` being strongly measurable for `𝓕 s`, all bounded
uniformly in `ω`. This is a presentation of a process: the intervals need not be disjoint, and
different simple processes can define the same process. -/
@[ext]
structure SimpleProcess (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝓕 : Filtration ι mΩ) where
  /-- The value at `⊥`. -/
  valueBot : Ω → E
  /-- The height on each interval `(s, t]`. The intervals are not necessarily disjoint. -/
  value : ι × ι →₀ Ω → E
  /-- Every interval `(s, t]` of the support has `s ≤ t`. -/
  le_of_mem_support_value : ∀ p ∈ value.support, p.1 ≤ p.2
  /-- The value at `⊥` is known at time `⊥`. -/
  stronglyMeasurable_valueBot : StronglyMeasurable[𝓕 ⊥] valueBot
  /-- The height on `(s, t]` is known at time `s`. -/
  stronglyMeasurable_value' : ∀ p ∈ value.support, StronglyMeasurable[𝓕 p.1] (value p)
  /-- The value at `⊥` is bounded. -/
  bounded_valueBot : ∃ C : ℝ, ∀ ω, ‖valueBot ω‖ ≤ C
  /-- The heights are bounded, uniformly over the intervals. -/
  bounded_value : ∃ C : ℝ, ∀ p ∈ value.support, ∀ ω, ‖value p ω‖ ≤ C

namespace SimpleProcess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Filtration ι mΩ}

/-- The height of a simple process on any interval `(s, t]`, in or out of the support, is
strongly measurable for `𝓕 s`. -/
theorem stronglyMeasurable_value (V : SimpleProcess E 𝓕) (p : ι × ι) :
    StronglyMeasurable[𝓕 p.1] (V.value p) := by
  by_cases hp : p ∈ V.value.support
  · exact V.stronglyMeasurable_value' p hp
  · rw [Finsupp.notMem_support_iff.1 hp]
    exact stronglyMeasurable_const

/-- The heights of a simple process, in or out of the support, have a common bound. -/
theorem exists_norm_value_le (V : SimpleProcess E 𝓕) : ∃ C, ∀ p ω, ‖V.value p ω‖ ≤ C := by
  obtain ⟨C, hC⟩ := V.bounded_value
  refine ⟨max 0 C, fun p ω ↦ ?_⟩
  by_cases hp : p ∈ V.value.support
  · exact (hC p hp ω).trans (le_max_right _ _)
  · simp [Finsupp.notMem_support_iff.1 hp]

/-! ### The vector space structure -/

instance instZero : Zero (SimpleProcess E 𝓕) where
  zero :=
    { valueBot := 0
      value := 0
      le_of_mem_support_value := by simp
      stronglyMeasurable_valueBot := stronglyMeasurable_const
      stronglyMeasurable_value' := by simp
      bounded_valueBot := ⟨0, by simp⟩
      bounded_value := ⟨0, by simp⟩ }

instance instNeg : Neg (SimpleProcess E 𝓕) where
  neg V :=
    { valueBot := -V.valueBot
      value := -V.value
      le_of_mem_support_value := by simpa using V.le_of_mem_support_value
      stronglyMeasurable_valueBot := V.stronglyMeasurable_valueBot.neg
      stronglyMeasurable_value' p _ := (V.stronglyMeasurable_value p).neg
      bounded_valueBot := V.bounded_valueBot.imp fun _ hC ω ↦ by simpa using hC ω
      bounded_value := V.bounded_value.imp fun _ hC p hp ω ↦ by
        simpa using hC p (by simpa using hp) ω }

instance instAdd : Add (SimpleProcess E 𝓕) where
  add V W :=
    { valueBot := V.valueBot + W.valueBot
      value := V.value + W.value
      le_of_mem_support_value p hp := by
        classical
        exact (Finset.mem_union.1 (Finsupp.support_add hp)).elim
          (V.le_of_mem_support_value p) (W.le_of_mem_support_value p)
      stronglyMeasurable_valueBot :=
        V.stronglyMeasurable_valueBot.add W.stronglyMeasurable_valueBot
      stronglyMeasurable_value' p _ :=
        (V.stronglyMeasurable_value p).add (W.stronglyMeasurable_value p)
      bounded_valueBot := by
        obtain ⟨C, hC⟩ := V.bounded_valueBot
        obtain ⟨D, hD⟩ := W.bounded_valueBot
        exact ⟨C + D, fun ω ↦ (norm_add_le _ _).trans (add_le_add (hC ω) (hD ω))⟩
      bounded_value := by
        obtain ⟨C, hC⟩ := V.exists_norm_value_le
        obtain ⟨D, hD⟩ := W.exists_norm_value_le
        exact ⟨C + D, fun p _ ω ↦ (norm_add_le _ _).trans (add_le_add (hC p ω) (hD p ω))⟩ }

instance instSMul : SMul ℝ (SimpleProcess E 𝓕) where
  smul c V :=
    { valueBot := c • V.valueBot
      value := c • V.value
      le_of_mem_support_value p hp := V.le_of_mem_support_value p (Finsupp.support_smul hp)
      stronglyMeasurable_valueBot := V.stronglyMeasurable_valueBot.const_smul c
      stronglyMeasurable_value' p _ := (V.stronglyMeasurable_value p).const_smul c
      bounded_valueBot := by
        obtain ⟨C, hC⟩ := V.bounded_valueBot
        exact ⟨‖c‖ * C, fun ω ↦ by
          rw [Pi.smul_apply, norm_smul]
          exact mul_le_mul_of_nonneg_left (hC ω) (norm_nonneg c)⟩
      bounded_value := by
        obtain ⟨C, hC⟩ := V.exists_norm_value_le
        exact ⟨‖c‖ * C, fun p _ ω ↦ by
          simpa [norm_smul] using mul_le_mul_of_nonneg_left (hC p ω) (norm_nonneg c)⟩ }

@[simp] theorem valueBot_zero : (0 : SimpleProcess E 𝓕).valueBot = 0 := (rfl)

@[simp] theorem value_zero : (0 : SimpleProcess E 𝓕).value = 0 := (rfl)

@[simp] theorem valueBot_neg (V : SimpleProcess E 𝓕) : (-V).valueBot = -V.valueBot := (rfl)

@[simp] theorem value_neg (V : SimpleProcess E 𝓕) : (-V).value = -V.value := (rfl)

@[simp] theorem valueBot_add (V W : SimpleProcess E 𝓕) :
    (V + W).valueBot = V.valueBot + W.valueBot := (rfl)

@[simp] theorem value_add (V W : SimpleProcess E 𝓕) : (V + W).value = V.value + W.value := (rfl)

@[simp] theorem valueBot_smul (c : ℝ) (V : SimpleProcess E 𝓕) :
    (c • V).valueBot = c • V.valueBot := (rfl)

@[simp] theorem value_smul (c : ℝ) (V : SimpleProcess E 𝓕) : (c • V).value = c • V.value := (rfl)

instance instAddCommGroup : AddCommGroup (SimpleProcess E 𝓕) where
  add_assoc U V W := by ext <;> simp [add_assoc]
  add_comm U V := by ext <;> simp [add_comm]
  zero_add V := by ext <;> simp
  add_zero V := by ext <;> simp
  neg_add_cancel V := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem valueBot_sub (V W : SimpleProcess E 𝓕) :
    (V - W).valueBot = V.valueBot - W.valueBot := by
  rw [sub_eq_add_neg, valueBot_add, valueBot_neg, sub_eq_add_neg]

@[simp] theorem value_sub (V W : SimpleProcess E 𝓕) : (V - W).value = V.value - W.value := by
  rw [sub_eq_add_neg, value_add, value_neg, sub_eq_add_neg]

instance instModule : Module ℝ (SimpleProcess E 𝓕) where
  zero_smul V := by ext <;> simp
  smul_zero c := by ext <;> simp
  add_smul r s V := by ext <;> simp [add_smul]
  smul_add c V W := by ext <;> simp [smul_add]
  one_smul V := by ext <;> simp
  mul_smul r s V := by ext <;> simp [mul_smul]

/-! ### The process of a simple process -/

/-- The process defined by a simple process:
`V t ω = 1_{t = ⊥} valueBot ω + ∑_{(s, t')} 1_{(s, t']}(t) value (s, t') ω`.
This coercion is not injective. -/
@[coe] def toFun (V : SimpleProcess E 𝓕) (t : ι) (ω : Ω) : E :=
  ({⊥} : Set ι).indicator (fun _ ↦ V.valueBot ω) t
    + V.value.sum fun p v ↦ (Set.Ioc p.1 p.2).indicator (fun _ ↦ v ω) t

instance instCoeFun : CoeFun (SimpleProcess E 𝓕) (fun _ ↦ ι → Ω → E) where
  coe := toFun

/-- The process of a simple process, with the sum over the intervals of its support. -/
theorem coe_apply (V : SimpleProcess E 𝓕) (t : ι) (ω : Ω) :
    V t ω = ({⊥} : Set ι).indicator (fun _ ↦ V.valueBot ω) t
      + ∑ p ∈ V.value.support, (Set.Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) t :=
  (rfl)

/-- At `⊥`, the process of a simple process is its value at `⊥`. -/
@[simp]
theorem apply_bot (V : SimpleProcess E 𝓕) (ω : Ω) : V ⊥ ω = V.valueBot ω := by
  rw [coe_apply, Set.indicator_of_mem rfl, Finset.sum_eq_zero, add_zero]
  exact fun p _ ↦ Set.indicator_of_notMem (fun h : ⊥ ∈ Set.Ioc p.1 p.2 ↦ not_lt_bot h.1) _

/-- Away from `⊥`, the process of a simple process is the sum of the heights of the intervals
containing the time. -/
theorem apply_of_ne_bot (V : SimpleProcess E 𝓕) {t : ι} (ht : t ≠ ⊥) (ω : Ω) :
    V t ω = ∑ p ∈ V.value.support, (Set.Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) t := by
  rw [coe_apply, Set.indicator_of_notMem ht, zero_add]

@[simp]
theorem coe_zero : ⇑(0 : SimpleProcess E 𝓕) = 0 := by
  ext t ω
  simp [coe_apply]

@[simp]
theorem coe_add (V W : SimpleProcess E 𝓕) : ⇑(V + W) = ⇑V + ⇑W := by
  ext t ω
  simp only [Pi.add_apply, toFun, valueBot_add, value_add, Set.indicator_add]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ congrFun (Set.indicator_add _ _ _) _]
  abel

@[simp]
theorem coe_neg (V : SimpleProcess E 𝓕) : ⇑(-V) = -⇑V := by
  have h : ⇑(-V + V) = 0 := by rw [neg_add_cancel, coe_zero]
  rw [coe_add] at h
  exact eq_neg_of_add_eq_zero_left h

@[simp]
theorem coe_sub (V W : SimpleProcess E 𝓕) : ⇑(V - W) = ⇑V - ⇑W := by
  rw [sub_eq_add_neg, coe_add, coe_neg, sub_eq_add_neg]

@[simp]
theorem coe_smul (c : ℝ) (V : SimpleProcess E 𝓕) : ⇑(c • V) = c • ⇑V := by
  ext t ω
  simp only [Pi.smul_apply]
  rw [toFun, toFun, valueBot_smul, value_smul,
    Finsupp.sum_smul_index' (fun _ ↦ by simp), smul_add, Finsupp.smul_sum]
  simp only [Pi.smul_apply]
  congr 1
  · exact Set.indicator_const_smul_apply _ c _ t
  · exact Finsupp.sum_congr fun p _ ↦ Set.indicator_const_smul_apply _ c _ t

/-- The process of a simple process is bounded, uniformly in time and in `ω`. -/
theorem exists_norm_coe_le (V : SimpleProcess E 𝓕) : ∃ C, ∀ t ω, ‖V t ω‖ ≤ C := by
  obtain ⟨C₀, h₀⟩ := V.bounded_valueBot
  obtain ⟨C, h⟩ := V.exists_norm_value_le
  refine ⟨C₀ + V.value.support.card * C, fun t ω ↦ ?_⟩
  rw [coe_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_indicator_le_norm_self _ _).trans (h₀ ω)
  · refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p _ ↦
      (norm_indicator_le_norm_self _ _).trans (h p ω)

/-! ### Simple processes on a grid -/

/-- The simple process with value `0` at `⊥` and height `a j` on `(τ j, τ (j + 1)]` for `j < n`,
along a grid of times `τ 0 ≤ ⋯ ≤ τ n`, for bounded heights `a j` known at time `τ j`. Grid points
may be repeated: empty intervals do not contribute to the process. -/
def ofGridSeq (τ : ℕ → ι) (n : ℕ) (a : ℕ → Ω → E) (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[𝓕 (τ j)] (a j)) (hb : ∀ j < n, ∃ C, ∀ ω, ‖a j ω‖ ≤ C) :
    SimpleProcess E 𝓕 where
  valueBot := 0
  value := ∑ j ∈ Finset.range n, Finsupp.single (τ j, τ (j + 1)) (a j)
  le_of_mem_support_value p hp := by
    classical
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finsupp.support_finsetSum_single_subset _ _ _ hp)
    have hj : j < n := Finset.mem_range.1 hj
    exact hτ hj.le hj j.le_succ
  stronglyMeasurable_valueBot := stronglyMeasurable_zero
  stronglyMeasurable_value' p _ := by
    classical
    rw [sum_apply]
    refine Finset.stronglyMeasurable_sum _ fun j hj ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ ha j (Finset.mem_range.1 hj)
    · exact stronglyMeasurable_zero
  bounded_valueBot := ⟨0, by simp⟩
  bounded_value := by
    classical
    choose! C hC using hb
    refine ⟨∑ j ∈ Finset.range n, |C j|, fun p _ ω ↦ ?_⟩
    rw [sum_apply, Finset.sum_apply]
    refine norm_sum_le_of_le _ fun j hj ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact (hC j (Finset.mem_range.1 hj) ω).trans (le_abs_self _)
    · simp

section Grid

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
    (ofGridSeq τ n a hτ ha hb).value.sum g = ∑ j ∈ Finset.range n, g (τ j, τ (j + 1)) (a j) :=
  Finsupp.sum_finsetSum_single_index h_zero h_add

/-- The process of `ofGridSeq τ n a` is `∑_{j < n} 1_{(τ j, τ (j + 1)]} a j`. -/
theorem ofGridSeq_apply (t : ι) (ω : Ω) :
    ofGridSeq τ n a hτ ha hb t ω =
      ∑ j ∈ Finset.range n, (Set.Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ a j ω) t := by
  rw [toFun, valueBot_ofGridSeq, Pi.zero_apply, Set.indicator_zero, zero_add,
    sum_value_ofGridSeq _ _ _ (fun _ ↦ by simp) fun _ _ _ ↦
      congrFun (Set.indicator_add _ _ _) _]

/-- On `(τ j, τ (j + 1)]`, the process of `ofGridSeq τ n a` is `a j`. -/
theorem ofGridSeq_apply_of_mem_Ioc {j : ℕ} (hj : j < n) {t : ι}
    (ht : t ∈ Set.Ioc (τ j) (τ (j + 1))) (ω : Ω) : ofGridSeq τ n a hτ ha hb t ω = a j ω := by
  rw [ofGridSeq_apply, Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj),
    Set.indicator_of_mem ht]
  exact fun i hi hij ↦ Set.indicator_of_notMem
    (hτ.notMem_Ioc_of_mem_Ioc_of_ne (Finset.mem_range.1 hi) hj hij ht) _

/-- Outside `(τ 0, τ n]`, the process of `ofGridSeq τ n a` vanishes. -/
theorem ofGridSeq_apply_of_notMem_Ioc {t : ι} (ht : t ∉ Set.Ioc (τ 0) (τ n)) (ω : Ω) :
    ofGridSeq τ n a hτ ha hb t ω = 0 := by
  rw [ofGridSeq_apply]
  refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun hjt ↦ ht ?_) _
  have hj : j < n := Finset.mem_range.1 hj
  exact Set.Ioc_subset_Ioc (hτ n.zero_le hj.le j.zero_le) (hτ hj Set.self_mem_Iic hj) hjt

end Grid

end SimpleProcess

end Defs

/-! ### The elementary integral -/

namespace SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {𝓕 : Filtration ι mΩ}

/-- The **elementary integral** of a simple process `V` against a process `X`, paired by a
continuous bilinear map `B`:
`(V ●[B] X) t ω = ∑_{(s, t')} B (value (s, t') ω) (X (min t' t) ω - X (min s t) ω)`.
The value of `V` at `⊥` plays no role. -/
def integral (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    ι → Ω → G :=
  fun t ω ↦ V.value.sum fun p v ↦ B (v ω) (X (min p.2 t) ω - X (min p.1 t) ω)

@[inherit_doc]
scoped notation:25 V " ●[" B "] " X => integral B V X

/-- The elementary integral of a real simple process against a real process. -/
scoped notation:25 V " ● " X => integral (ContinuousLinearMap.mul ℝ ℝ) V X

/-- The elementary integral of an operator-valued simple process `V` against a process `X`,
paired by evaluation: `(V ●L X) t ω = ∑_{(s, t')} value (s, t') ω (X (min t' t) ω - X (min s t) ω)`.
-/
abbrev integralEval (V : SimpleProcess (E →L[ℝ] F) 𝓕) (X : ι → Ω → E) : ι → Ω → F :=
  V ●[ContinuousLinearMap.id ℝ (E →L[ℝ] F)] X

@[inherit_doc]
scoped notation:25 V " ●L " X => integralEval V X

variable {B : E →L[ℝ] F →L[ℝ] G}

/-- The elementary integral is the finite sum, over the intervals `(s, t']` of `V`, of the
heights paired with the increments of `X` over `(s ∧ t, t' ∧ t]`. -/
theorem integral_apply (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (V ●[B] X) t ω =
      ∑ p ∈ V.value.support, B (V.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω) :=
  (rfl)

/-- The elementary integral of an operator-valued simple process is the finite sum, over the
intervals `(s, t']` of `V`, of the heights applied to the increments of `X` over `(s ∧ t, t' ∧ t]`.
-/
theorem integralEval_apply (V : SimpleProcess (E →L[ℝ] F) 𝓕) (X : ι → Ω → E) (t : ι) (ω : Ω) :
    (V ●L X) t ω = ∑ p ∈ V.value.support, V.value p ω (X (min p.2 t) ω - X (min p.1 t) ω) := by
  simp only [integralEval, integral_apply, ContinuousLinearMap.id_apply]

/-- The elementary integral vanishes at `⊥`. -/
@[simp]
theorem integral_bot (V : SimpleProcess E 𝓕) (X : ι → Ω → F) : (V ●[B] X) ⊥ = 0 := by
  ext ω
  simp [integral_apply]

/-! #### Linearity in the simple process -/

@[simp]
theorem integral_zero_left (X : ι → Ω → F) : ((0 : SimpleProcess E 𝓕) ●[B] X) = 0 := by
  ext t ω
  simp [integral_apply]

@[simp]
theorem integral_add_left (V W : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    ((V + W) ●[B] X) = (V ●[B] X) + (W ●[B] X) := by
  ext t ω
  simp only [integral, Pi.add_apply, value_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by simp

@[simp]
theorem integral_neg_left (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    ((-V) ●[B] X) = -(V ●[B] X) := by
  rw [eq_neg_iff_add_eq_zero, ← integral_add_left, neg_add_cancel, integral_zero_left]

@[simp]
theorem integral_sub_left (V W : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    ((V - W) ●[B] X) = (V ●[B] X) - (W ●[B] X) := by
  rw [sub_eq_add_neg, integral_add_left, integral_neg_left, sub_eq_add_neg]

@[simp]
theorem integral_smul_left (c : ℝ) (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    ((c • V) ●[B] X) = c • (V ●[B] X) := by
  ext t ω
  simp only [integral, Pi.smul_apply, value_smul]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  simp

/-! #### Linearity in the integrator -/

/-- The elementary integral of a process constant in time vanishes. -/
@[simp]
theorem integral_const_right (V : SimpleProcess E 𝓕) (C : Ω → F) :
    (V ●[B] fun _ ↦ C) = 0 := by
  ext t ω
  simp [integral_apply]

@[simp]
theorem integral_zero_right (V : SimpleProcess E 𝓕) : (V ●[B] (0 : ι → Ω → F)) = 0 :=
  integral_const_right V 0

@[simp]
theorem integral_add_right (V : SimpleProcess E 𝓕) (X Y : ι → Ω → F) :
    (V ●[B] (X + Y)) = (V ●[B] X) + (V ●[B] Y) := by
  ext t ω
  simp only [integral_apply, Pi.add_apply, ← Finset.sum_add_distrib, ← map_add]
  exact Finset.sum_congr rfl fun _ _ ↦ by abel_nf

@[simp]
theorem integral_neg_right (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    (V ●[B] (-X)) = -(V ●[B] X) := by
  rw [eq_neg_iff_add_eq_zero, ← integral_add_right, neg_add_cancel, integral_zero_right]

@[simp]
theorem integral_sub_right (V : SimpleProcess E 𝓕) (X Y : ι → Ω → F) :
    (V ●[B] (X - Y)) = (V ●[B] X) - (V ●[B] Y) := by
  rw [sub_eq_add_neg, integral_add_right, integral_neg_right, sub_eq_add_neg]

@[simp]
theorem integral_smul_right (c : ℝ) (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    (V ●[B] (c • X)) = c • (V ●[B] X) := by
  ext t ω
  simp only [integral_apply, Pi.smul_apply, Finset.smul_sum, ← smul_sub, map_smul]

/-- The elementary integral does not see an additive term constant in time. -/
@[simp]
theorem integral_add_const_right (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (C : Ω → F) :
    (V ●[B] fun t ω ↦ X t ω + C ω) = (V ●[B] X) := by
  ext t ω
  simp [integral_apply]

/-- The elementary integral does not see a subtracted term constant in time. -/
@[simp]
theorem integral_sub_const_right (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (C : Ω → F) :
    (V ●[B] fun t ω ↦ X t ω - C ω) = (V ●[B] X) := by
  ext t ω
  simp [integral_apply]

/-! #### Pathwise dependence -/

/-- `(V ●[B] X) t ω` depends only on the path of `X` at `ω` on `[⊥, t]`. -/
theorem integral_apply_congr (V : SimpleProcess E 𝓕) {X Y : ι → Ω → F} {t : ι} {ω : Ω}
    (h : ∀ s ≤ t, X s ω = Y s ω) : (V ●[B] X) t ω = (V ●[B] Y) t ω := by
  simp only [integral_apply, h _ (min_le_right _ t)]

/-- The elementary integral at a fixed time and `ω` is continuous for the pointwise convergence
of the paths of the integrator. -/
theorem tendsto_integral_apply (V : SimpleProcess E 𝓕) {α : Type*} {l : Filter α}
    {X : α → ι → Ω → F} {Y : ι → Ω → F} {t : ι} {ω : Ω}
    (h : ∀ s ≤ t, Tendsto (fun n ↦ X n s ω) l (𝓝 (Y s ω))) :
    Tendsto (fun n ↦ (V ●[B] X n) t ω) l (𝓝 ((V ●[B] Y) t ω)) := by
  simp only [integral_apply]
  exact tendsto_finsetSum _ fun p _ ↦ ((B (V.value p ω)).continuous.tendsto _).comp
    ((h _ (min_le_right _ t)).sub (h _ (min_le_right _ t)))

/-- The elementary integral commutes with stopping at any random time:
`(V ●[B] X)^τ = V ●[B] X^τ`. -/
theorem stoppedProcess_integral (V : SimpleProcess E 𝓕) (X : ι → Ω → F)
    (τ : Ω → WithTop ι) :
    stoppedProcess (V ●[B] X) τ = (V ●[B] stoppedProcess X τ) := by
  ext t ω
  simp only [stoppedProcess, integral_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction τ ω with
  | top => simp only [WithTop.untopD_coe, min_top_right]
  | coe s => simp only [← WithTop.coe_min, WithTop.untopD_coe, min_assoc]

/-! #### Measurability and path regularity -/

/-- The elementary integral at time `t`, as a finite sum of random variables. -/
private theorem integral_eq_sum (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (t : ι) :
    (V ●[B] X) t =
      ∑ p ∈ V.value.support, fun ω ↦ B (V.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω) := by
  ext ω
  simp [integral_apply]

/-- If every `X t` is strongly measurable, so is every `(V ●[B] X) t`. -/
theorem stronglyMeasurable_integral (V : SimpleProcess E 𝓕) {X : ι → Ω → F}
    (hX : ∀ t, StronglyMeasurable (X t)) (t : ι) : StronglyMeasurable ((V ●[B] X) t) := by
  rw [integral_eq_sum]
  exact Finset.stronglyMeasurable_sum _ fun p _ ↦ B.continuous₂.comp_stronglyMeasurable
    (((V.stronglyMeasurable_value p).mono (𝓕.le _)).prodMk ((hX _).sub (hX _)))

/-- The elementary integral of a strongly adapted process is strongly adapted. -/
theorem stronglyAdapted_integral (V : SimpleProcess E 𝓕) {X : ι → Ω → F}
    (hX : StronglyAdapted 𝓕 X) : StronglyAdapted 𝓕 (V ●[B] X) := by
  intro t
  rw [integral_eq_sum]
  refine Finset.stronglyMeasurable_sum _ fun p hp ↦ ?_
  rcases le_total t p.1 with htp | hpt
  · -- the interval `(p.1, p.2]` starts after `t`: the increment of `X` vanishes
    have h2 : min p.2 t = t := min_eq_right (htp.trans (V.le_of_mem_support_value p hp))
    simp only [h2, min_eq_right htp, sub_self, map_zero]
    exact stronglyMeasurable_const
  · exact B.continuous₂.comp_stronglyMeasurable
      (((V.stronglyMeasurable_value p).mono (𝓕.mono hpt)).prodMk
        (((hX _).mono (𝓕.mono (min_le_right _ _))).sub ((hX _).mono (𝓕.mono (min_le_right _ _)))))

/-- If the paths of `X` are right-continuous, so are the paths of `V ●[B] X`. -/
theorem isRightContinuous_integral [TopologicalSpace ι] [OrderClosedTopology ι]
    (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {ω : Ω} (hX : IsRightContinuous (X · ω)) :
    IsRightContinuous ((V ●[B] X) · ω) := by
  have hmin (s : ι) : IsRightContinuous fun t ↦ X (min s t) ω :=
    hX.comp_monotone (fun _ _ h ↦ min_le_min_left s h)
      (continuous_const.min continuous_id).isRightContinuous
  intro t
  simp only [integral_apply]
  exact tendsto_finsetSum _ fun p _ ↦
    ((hmin p.2).sub (hmin p.1)).continuous_comp (B (V.value p ω)).continuous t

/-! #### Predictability -/

/-- Every simple process is strongly predictable. -/
theorem isStronglyPredictable (V : SimpleProcess E 𝓕) : IsStronglyPredictable 𝓕 V := by
  have : Function.uncurry (V : ι → Ω → E) =
      (fun p : ι × Ω ↦ ({⊥} : Set ι).indicator (fun _ ↦ V.valueBot p.2) p.1) +
        ∑ q ∈ V.value.support,
          fun p : ι × Ω ↦ (Set.Ioc q.1 q.2).indicator (fun _ ↦ V.value q p.2) p.1 := by
    ext ⟨t, ω⟩
    simp only [Function.uncurry_apply_pair, Pi.add_apply, Finset.sum_apply]
    exact coe_apply V t ω
  rw [IsStronglyPredictable, this]
  exact (StronglyMeasurable.indicator_prod V.stronglyMeasurable_valueBot
      fun _ hA ↦ measurableSet_predictable_singleton_bot_prod hA).add
    (Finset.stronglyMeasurable_sum _ fun q _ ↦
      𝓕.stronglyMeasurable_indicator_Ioc_predictable q.1 q.2 (V.stronglyMeasurable_value q))

/-! #### The elementary integral along a grid -/

section Grid

variable {τ : ℕ → ι} {n : ℕ} {a : ℕ → Ω → E} (hτ : MonotoneOn τ (Set.Iic n))
  (ha : ∀ j < n, StronglyMeasurable[𝓕 (τ j)] (a j)) (hb : ∀ j < n, ∃ C, ∀ ω, ‖a j ω‖ ≤ C)

/-- The elementary integral of `ofGridSeq τ n a` is
`∑_{j < n} B (a j) (X (τ (j + 1) ∧ t) - X (τ j ∧ t))`. -/
theorem integral_ofGridSeq_apply (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (ofGridSeq τ n a hτ ha hb ●[B] X) t ω =
      ∑ j ∈ Finset.range n, B (a j ω) (X (min (τ (j + 1)) t) ω - X (min (τ j) t) ω) :=
  sum_value_ofGridSeq _ _ _ (fun _ ↦ by simp) fun _ _ _ ↦ by simp

/-- At a grid point `τ i`, the elementary integral of `ofGridSeq τ n a` is the discrete
transform `∑_{j < i} B (a j) (X (τ (j + 1)) - X (τ j))`. -/
theorem integral_ofGridSeq_apply_grid {i : ℕ} (hi : i ≤ n) (X : ι → Ω → F) (ω : Ω) :
    (ofGridSeq τ n a hτ ha hb ●[B] X) (τ i) ω =
      ∑ j ∈ Finset.range i, B (a j ω) (X (τ (j + 1)) ω - X (τ j) ω) := by
  rw [integral_ofGridSeq_apply, ← Finset.sum_range_add_sum_Ico _ hi,
    Finset.sum_eq_zero (s := Finset.Ico i n), add_zero]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj : j < i := Finset.mem_range.1 hj
    rw [min_eq_left (hτ (hj.trans_le hi) hi hj), min_eq_left (hτ (hj.le.trans hi) hi hj.le)]
  · intro j hj
    obtain ⟨hij, hjn⟩ := Finset.mem_Ico.1 hj
    rw [min_eq_right (hτ hi hjn (hij.trans j.le_succ)), min_eq_right (hτ hi hjn.le hij), sub_self,
      map_zero]

end Grid

/-! ### Simple processes on `ℕ` -/

section Nat

variable {𝓕 : Filtration ℕ mΩ}

/-- On `ℕ`, the simple process with value `W 0` at `0` and height `W (k + 1)` on `(k, k + 1]`
for `k < n`, for heights `W (k + 1)` known at time `k` and bounded uniformly. -/
def ofNat (W : ℕ → Ω → E) (n : ℕ) (hW0 : StronglyMeasurable[𝓕 0] (W 0))
    (hW : ∀ k < n, StronglyMeasurable[𝓕 k] (W (k + 1))) {C : ℝ}
    (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C) : SimpleProcess E 𝓕 where
  __ := ofGridSeq id n (fun k ↦ W (k + 1)) (monotone_id.monotoneOn _) hW
    fun k hk ↦ ⟨C, hC (k + 1) hk⟩
  valueBot := W 0
  stronglyMeasurable_valueBot := hW0
  bounded_valueBot := ⟨C, hC 0 n.zero_le⟩

variable (W : ℕ → Ω → E) (n : ℕ) (hW0 : StronglyMeasurable[𝓕 0] (W 0))
  (hW : ∀ k < n, StronglyMeasurable[𝓕 k] (W (k + 1))) {C : ℝ}
  (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C)

@[simp] theorem valueBot_ofNat : (ofNat W n hW0 hW hC).valueBot = W 0 := (rfl)

@[simp] theorem value_ofNat :
    (ofNat W n hW0 hW hC).value = ∑ k ∈ Finset.range n, Finsupp.single (k, k + 1) (W (k + 1)) :=
  (rfl)

/-- A sum over the intervals of `ofNat W n`, of a function additive in the height, is the sum over
the intervals `(k, k + 1]` for `k < n`. -/
theorem sum_value_ofNat {M : Type*} [AddCommMonoid M] {g : ℕ × ℕ → (Ω → E) → M}
    (h_zero : ∀ p, g p 0 = 0) (h_add : ∀ p v w, g p (v + w) = g p v + g p w) :
    (ofNat W n hW0 hW hC).value.sum g = ∑ k ∈ Finset.range n, g (k, k + 1) (W (k + 1)) :=
  Finsupp.sum_finsetSum_single_index h_zero h_add

/-- The process of `ofNat W n` is `W` up to time `n`, and `0` after `n`. -/
theorem ofNat_apply (t : ℕ) (ω : Ω) :
    ofNat W n hW0 hW hC t ω = if t ≤ n then W t ω else 0 := by
  rcases t with _ | j
  · simpa using apply_bot (ofNat W n hW0 hW hC) ω
  rw [toFun, Set.indicator_of_notMem (by simp), zero_add,
    sum_value_ofNat _ _ _ _ _ (fun _ ↦ by simp) fun _ _ _ ↦ by
      simp only [Pi.add_apply]; exact congrFun (Set.indicator_add _ _ _) _]
  have hsingle (k : ℕ) : (Set.Ioc k (k + 1)).indicator (fun _ ↦ W (k + 1) ω) (j + 1) =
      if j = k then W (j + 1) ω else 0 := by
    by_cases h : j = k
    · subst h
      simp
    · simp only [h, ↓reduceIte]
      exact Set.indicator_of_notMem (by simp only [Set.mem_Ioc]; omega) _
  simp only [hsingle, Finset.sum_ite_eq, Finset.mem_range]
  exact if_congr (by omega) rfl rfl

/-- On `ℕ`, the elementary integral of `ofNat W n` is the discrete martingale transform
`∑_{k < min n t} B (W (k + 1)) (X (k + 1) - X k)`. -/
theorem integral_ofNat_apply (X : ℕ → Ω → F) (t : ℕ) (ω : Ω) :
    (ofNat W n hW0 hW hC ●[B] X) t ω =
      ∑ k ∈ Finset.range (min n t), B (W (k + 1) ω) (X (k + 1) ω - X k ω) := by
  rw [integral, sum_value_ofNat _ _ _ _ _ (fun _ ↦ by simp) fun _ _ _ ↦ by simp,
    ← Finset.sum_range_add_sum_Ico _ (min_le_left n t),
    Finset.sum_eq_zero (s := Finset.Ico (min n t) n), add_zero]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk : k < t := (Finset.mem_range.1 hk).trans_le (min_le_right n t)
    rw [min_eq_left (Nat.succ_le_of_lt hk), min_eq_left hk.le]
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.1 hk
    have hk : t ≤ k := by omega
    rw [min_eq_right (hk.trans k.le_succ), min_eq_right hk, sub_self, map_zero]

end Nat

end SimpleProcess

end TauCeti
