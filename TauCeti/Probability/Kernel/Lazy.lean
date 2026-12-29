/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Irreducible
public import TauCeti.Probability.Kernel.Matrix.Transition
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Kernel.Invariance

/-!
# The lazy version of a kernel

`Kernel.lazyKernel κ` stays at the current state with weight `1 / 2` and otherwise moves
according to `κ`: its row at `x` is `2⁻¹ • (δ_x + κ x)`. Holding in place removes periodicity
and, for a reversible chain on a finite state space, moves every eigenvalue `l` of the transition
matrix to `(1 + l) / 2 ≥ 0`, which is why many mixing bounds are stated for lazy chains.

A Markov kernel is the lazy version of a Markov kernel exactly when it holds every state with
probability at least `1 / 2`: then it is the lazy version of `2κ - I`.

The lazy kernel of a Markov kernel is Markov, it has the same finite invariant measures as `κ`,
and it satisfies detailed balance with respect to exactly the same measures as `κ`, since between
disjoint sets it carries half the flux of `κ`. On a finite state space its real transition matrix
is `(1 + P) / 2`.

The `n`-step law of the lazy kernel from `x` lies between `2⁻ⁿ κⁿ(x)` and `∑_{k ≤ n} κᵏ(x)`, so
the lazy chain reaches a set from `x` in some number of steps exactly when the chain of `κ` does.
In particular the lazy kernel is irreducible for a measure `φ` exactly when `κ` is, so results
proved for lazy irreducible chains apply to the lazy version of every irreducible chain. These
facts hold for every kernel that holds with weight `a` and moves by `κ` with weight `b ≠ 0`, with
`bⁿ` in place of `2⁻ⁿ` and `(a + b)ⁿ ∑_{k ≤ n} κᵏ(x)` in place of `∑_{k ≤ n} κᵏ(x)`.

## Main declarations

* `ProbabilityTheory.Kernel.lazyKernel`: the lazy version of a kernel.
* `ProbabilityTheory.Kernel.exists_isMarkovKernel_eq_lazyKernel`: a Markov kernel holding every
  state with probability at least `1 / 2` is the lazy version of a Markov kernel.
* `ProbabilityTheory.Kernel.invariant_lazyKernel_iff`: a finite measure is invariant for the lazy
  kernel exactly when it is invariant for `κ`.
* `ProbabilityTheory.Kernel.isReversible_lazyKernel_iff`: the lazy kernel is reversible for `π`
  exactly when `κ` is.
* `ProbabilityTheory.Kernel.transitionMatrix_lazyKernel`: the real transition matrix of the lazy
  kernel is `2⁻¹ • (1 + P)`.
* `ProbabilityTheory.Kernel.forall_pow_apply_eq_zero_iff_of_apply_eq_smul_dirac_add_smul`: a kernel
  that holds with weight `a` and otherwise moves by `κ` with weight `b ≠ 0` reaches the same sets
  from `x` as `κ`.
* `ProbabilityTheory.Kernel.isIrreducible_iff_of_apply_eq_smul_dirac_add_smul`: a kernel that
  holds with weight `a` and otherwise moves by `κ` with weight `b ≠ 0` is `φ`-irreducible exactly
  when `κ` is.
* `ProbabilityTheory.Kernel.pow_smul_pow_apply_le_pow_apply_of_apply_eq_smul_dirac_add_smul`,
  `ProbabilityTheory.Kernel.pow_apply_le_pow_smul_sum_pow_apply_of_apply_eq_smul_dirac_add_smul`:
  the `n`-step law of such a kernel lies between `bⁿ κⁿ(x)` and `(a + b)ⁿ ∑_{k ≤ n} κᵏ(x)`.
* `ProbabilityTheory.Kernel.isIrreducible_lazyKernel_iff`: the lazy kernel is `φ`-irreducible
  exactly when `κ` is.
* `ProbabilityTheory.Kernel.comp_apply_eq_smul_dirac_add_smul`: kernels that stay put or move to
  a fixed law `ρ`, with rows `a • δ_x + b • ρ`, are closed under composition, and the holding
  weights multiply.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 1.3 and Exercise 12.3.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- The lazy version of a kernel: from `x` it stays at `x` with weight `1 / 2` and otherwise
moves according to `κ x`, so that its row at `x` is `2⁻¹ • (δ_x + κ x)`. -/
def lazyKernel (κ : Kernel α α) : Kernel α α where
  toFun x := (2⁻¹ : ℝ≥0∞) • (Measure.dirac x + κ x)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [smul_apply, add_apply, smul_eq_mul]
    exact (((Kernel.id : Kernel α α).measurable_coe hs).add (κ.measurable_coe hs)).const_mul _

/-- The row of the lazy kernel at `x` is `2⁻¹ • (δ_x + κ x)`. -/
@[simp]
theorem lazyKernel_apply (κ : Kernel α α) (x : α) :
    lazyKernel κ x = (2⁻¹ : ℝ≥0∞) • (Measure.dirac x + κ x) := (rfl)

/-- The lazy version of a Markov kernel is a Markov kernel. -/
instance isMarkovKernel_lazyKernel (κ : Kernel α α) [IsMarkovKernel κ] :
    IsMarkovKernel (lazyKernel κ) :=
  ⟨fun x => ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

/-- Away from its starting point, the lazy kernel moves with half the weight of `κ`. -/
theorem lazyKernel_apply_of_notMem (κ : Kernel α α) {x : α} {s : Set α} (hs : MeasurableSet s)
    (hx : x ∉ s) : lazyKernel κ x s = 2⁻¹ * κ x s := by
  simp [Measure.dirac_apply' x hs, hx]

/-- Away from its starting point, the lazy kernel moves with half the probability of `κ`. -/
theorem lazyKernel_real_apply_of_notMem (κ : Kernel α α) {x : α} {s : Set α}
    (hs : MeasurableSet s) (hx : x ∉ s) : (lazyKernel κ x).real s = 2⁻¹ * (κ x).real s := by
  rw [measureReal_def, lazyKernel_apply_of_notMem κ hs hx, ENNReal.toReal_mul, measureReal_def]
  simp

/-- On a set containing its starting point, the lazy kernel adds the holding weight `1 / 2` to half
the weight of `κ`. In particular the holding probability `lazyKernel κ x {x}` is
`2⁻¹ * (1 + κ x {x})`. -/
theorem lazyKernel_apply_of_mem (κ : Kernel α α) {x : α} {s : Set α} (hx : x ∈ s) :
    lazyKernel κ x s = 2⁻¹ * (1 + κ x s) := by
  simp [Measure.dirac_apply_of_mem hx, mul_add]

/-- The lazy kernel stays in every set containing its starting point, in particular at the
starting point itself, with probability at least `1 / 2`. -/
theorem inv_two_le_lazyKernel_apply_of_mem (κ : Kernel α α) {x : α} {s : Set α} (hx : x ∈ s) :
    2⁻¹ ≤ lazyKernel κ x s := by
  rw [lazyKernel_apply_of_mem κ hx]
  exact le_mul_of_one_le_right' le_self_add

/-- A Markov kernel that holds every state with probability at least `1 / 2` is the lazy version
`(I + η) / 2` of a Markov kernel `η`, namely `η = 2κ - I`. -/
theorem exists_isMarkovKernel_eq_lazyKernel {κ : Kernel α α} [IsMarkovKernel κ]
    (hκ : ∀ x, 2⁻¹ ≤ κ x {x}) : ∃ η : Kernel α α, IsMarkovKernel η ∧ κ = lazyKernel η := by
  have hle (x : α) : Measure.dirac x ≤ (2 : ℝ≥0∞) • κ x := by
    refine (Measure.dirac_le_iff_one_le_apply_singleton _ x).2 ?_
    rw [smul_apply, smul_eq_mul]
    calc (1 : ℝ≥0∞) = 2 * 2⁻¹ := (ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
      _ ≤ 2 * κ x {x} := by gcongr; exact hκ x
  let η : Kernel α α :=
    { toFun := fun x => (2 : ℝ≥0∞) • κ x - Measure.dirac x
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
        simp_rw [Measure.sub_apply hs (hle _), smul_apply, smul_eq_mul]
        exact ((κ.measurable_coe hs).const_mul 2).sub (Kernel.id.measurable_coe hs) }
  have hη (x : α) : η x = (2 : ℝ≥0∞) • κ x - Measure.dirac x := rfl
  refine ⟨η, ⟨fun x => ⟨?_⟩⟩, ?_⟩
  · rw [hη, Measure.sub_apply .univ (hle x), smul_apply, measure_univ, measure_univ,
      smul_eq_mul, mul_one, ← one_add_one_eq_two, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  · ext x : 1
    rw [lazyKernel_apply, hη, add_comm, Measure.sub_add_cancel_of_le (hle x), smul_smul,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]

/-- The lower integral against a row of the lazy kernel is the average of the value at the starting
point and the lower integral against the row of `κ`. -/
theorem lintegral_lazyKernel (κ : Kernel α α) {h : α → ℝ≥0∞} (hh : Measurable h) (x : α) :
    ∫⁻ y, h y ∂lazyKernel κ x = 2⁻¹ * (h x + ∫⁻ y, h y ∂κ x) := by
  rw [lazyKernel_apply, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac' _ hh,
    smul_eq_mul]

/-- A finite measure is invariant for the lazy version of `κ` exactly when it is invariant
for `κ`. -/
@[simp]
theorem invariant_lazyKernel_iff {κ : Kernel α α} {μ : Measure α} [IsFiniteMeasure μ] :
    (lazyKernel κ).Invariant μ ↔ κ.Invariant μ :=
  invariant_iff_of_apply_eq_smul_dirac_add_smul ENNReal.inv_two_add_inv_two (by simp)
    fun x => by rw [lazyKernel_apply, smul_add]

/-- The lazy version of `κ` satisfies detailed balance with respect to `π` exactly when `κ`
does, for every measure `π` and every kernel `κ`. -/
@[simp]
theorem isReversible_lazyKernel_iff {κ : Kernel α α} {π : Measure α} :
    (lazyKernel κ).IsReversible π ↔ κ.IsReversible π := by
  have hflux {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
      ∫⁻ x in A, lazyKernel κ x B ∂π = 2⁻¹ * ∫⁻ x in A, κ x B ∂π := by
    rw [← lintegral_const_mul _ (κ.measurable_coe hB)]
    exact setLIntegral_congr_fun hA fun x hx =>
      lazyKernel_apply_of_notMem κ hB (hAB.notMem_of_mem_left hx)
  simp only [isReversible_iff_on_disjoint]
  refine forall₂_congr fun A B => forall₃_congr fun hA hB hAB => ?_
  rw [hflux hA hB hAB, hflux hB hA hAB.symm]
  exact ENNReal.mul_right_inj (by simp) (by simp)

/-- Composition of two kernels that stay put or move to the same law `ρ`. If the row of `κ` at
`x` is `a • δ_x + b • ρ` and that of `η` is `c • δ_x + d • ρ`, then the kernel `η ∘ₖ κ`, which
applies `κ` first, has row `(a * c) • δ_x + (a * d + b * (c + d * ρ univ)) • ρ`: it stays put only
if both steps do. For probability measures `ρ` and weights with `a + b = c + d = 1`, the weight of
`ρ` is `1 - a * c`. -/
theorem comp_apply_eq_smul_dirac_add_smul {κ η : Kernel α α} {a b c d : ℝ≥0∞} {ρ : Measure α}
    (hκ : ∀ x, κ x = a • Measure.dirac x + b • ρ) (hη : ∀ x, η x = c • Measure.dirac x + d • ρ)
    (x : α) :
    (η ∘ₖ κ) x = (a * c) • Measure.dirac x + (a * d + b * (c + d * ρ Set.univ)) • ρ := by
  ext s hs
  rw [comp_apply' _ _ _ hs, hκ x, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ (η.measurable_coe hs)]
  simp_rw [hη, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (measurable_one.indicator hs),
    lintegral_indicator_one hs, MeasureTheory.lintegral_const]
  ring

/-! ### Powers of a holding kernel and irreducibility -/

/-- One step of a kernel `η` that holds with weight `a` and otherwise moves by `κ` with weight `b`,
followed by `n` more steps of `η`. -/
private theorem pow_succ_apply_of_apply_eq_smul_dirac_add_smul {κ η : Kernel α α} {a b : ℝ≥0∞}
    (hη : ∀ x, η x = a • Measure.dirac x + b • κ x) (n : ℕ) (x : α) {s : Set α}
    (hs : MeasurableSet s) :
    (η ^ (n + 1)) x s = a * (η ^ n) x s + b * ∫⁻ y, (η ^ n) y s ∂κ x := by
  rw [Nat.add_comm, pow_add_apply_eq_lintegral _ _ _ _ hs, pow_one, hη, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ ((η ^ n).measurable_coe hs), smul_eq_mul, smul_eq_mul]

/-- A kernel `η` that holds with weight `a` and otherwise moves by `κ` with weight `b` follows
every `n`-step path of `κ` with at least `bⁿ` of its weight, the weight of moving at every step:
`bⁿ κⁿ(x) ≤ ηⁿ(x)` as measures. -/
theorem pow_smul_pow_apply_le_pow_apply_of_apply_eq_smul_dirac_add_smul {κ η : Kernel α α}
    {a b : ℝ≥0∞} (hη : ∀ x, η x = a • Measure.dirac x + b • κ x) (n : ℕ) (x : α) :
    b ^ n • (κ ^ n) x ≤ (η ^ n) x := by
  rw [Measure.le_iff]
  intro s hs
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [smul_apply, smul_eq_mul, pow_succ_apply_of_apply_eq_smul_dirac_add_smul hη n x hs,
      Nat.add_comm n 1, pow_add_apply_eq_lintegral _ _ _ _ hs, _root_.pow_add, pow_one, pow_one,
      mul_assoc, ← lintegral_const_mul _ ((κ ^ n).measurable_coe hs)]
    refine le_add_left ?_
    gcongr with y
    simpa using ih y

/-- The `n`-step law of a kernel `η` that holds with weight `a` and otherwise moves by `κ` with
weight `b` is dominated by `(a + b)ⁿ` times the sum of the laws of `κ` after at most `n` steps:
`ηⁿ(x) ≤ (a + b)ⁿ ∑_{k ≤ n} κᵏ(x)` as measures. In particular `η` charges a set after `n` steps
only if `κ` charges it after some `k ≤ n` steps. -/
theorem pow_apply_le_pow_smul_sum_pow_apply_of_apply_eq_smul_dirac_add_smul {κ η : Kernel α α}
    {a b : ℝ≥0∞} (hη : ∀ x, η x = a • Measure.dirac x + b • κ x) (n : ℕ) (x : α) :
    (η ^ n) x ≤ (a + b) ^ n • ∑ k ∈ Finset.range (n + 1), (κ ^ k) x := by
  rw [Measure.le_iff]
  intro s hs
  simp only [smul_apply, smul_eq_mul, _root_.sum_apply]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ_apply_of_apply_eq_smul_dirac_add_smul hη n x hs]
    -- Both terms are at most `(a + b)ⁿ` times the sum of `κᵏ(x) s` over `k ≤ n + 1`: the first
    -- already over `k ≤ n`, the second over `1 ≤ k ≤ n + 1` after integrating the bound for one
    -- step of `κ`.
    have hhold : (η ^ n) x s ≤ (a + b) ^ n * ∑ k ∈ Finset.range (n + 1 + 1), (κ ^ k) x s :=
      (ih x).trans (by gcongr (a + b) ^ n * ?_; exact Finset.sum_le_sum_of_subset (by simp))
    have hmove : ∫⁻ y, (η ^ n) y s ∂κ x ≤
        (a + b) ^ n * ∑ k ∈ Finset.range (n + 1 + 1), (κ ^ k) x s := by
      calc ∫⁻ y, (η ^ n) y s ∂κ x
          ≤ ∫⁻ y, (a + b) ^ n * ∑ k ∈ Finset.range (n + 1), (κ ^ k) y s ∂κ x := lintegral_mono ih
        _ = (a + b) ^ n * ∑ k ∈ Finset.range (n + 1), (κ ^ (k + 1)) x s := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => (κ ^ k).measurable_coe hs),
            lintegral_finsetSum _ fun k _ => (κ ^ k).measurable_coe hs]
          refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
          rw [Nat.add_comm k 1, pow_add_apply_eq_lintegral _ _ _ _ hs, pow_one]
        _ ≤ (a + b) ^ n * ∑ k ∈ Finset.range (n + 1 + 1), (κ ^ k) x s := by
          gcongr (a + b) ^ n * ?_
          rw [Finset.sum_range_succ' _ (n + 1)]
          exact le_self_add
    calc a * (η ^ n) x s + b * ∫⁻ y, (η ^ n) y s ∂κ x
        ≤ a * ((a + b) ^ n * ∑ k ∈ Finset.range (n + 1 + 1), (κ ^ k) x s) +
            b * ((a + b) ^ n * ∑ k ∈ Finset.range (n + 1 + 1), (κ ^ k) x s) := by gcongr
      _ = (a + b) ^ (n + 1) * ∑ k ∈ Finset.range (n + 1 + 1), (κ ^ k) x s := by ring

/-- **A holding kernel reaches the same sets.** Let `η` hold with weight `a` and otherwise move by
`κ` with weight `b ≠ 0`. From every `x`, a set `s` is null for all `n`-step laws of `η` exactly when
it is null for all `n`-step laws of `κ`. For `a = b = 1 / 2`, `η` is the lazy version of `κ`. -/
theorem forall_pow_apply_eq_zero_iff_of_apply_eq_smul_dirac_add_smul {κ η : Kernel α α}
    {a b : ℝ≥0∞} (hb : b ≠ 0) (hη : ∀ x, η x = a • Measure.dirac x + b • κ x) (x : α)
    (s : Set α) : (∀ n, (η ^ n) x s = 0) ↔ ∀ n, (κ ^ n) x s = 0 := by
  refine ⟨fun h n => ?_, fun h n => ?_⟩
  · have hle := pow_smul_pow_apply_le_pow_apply_of_apply_eq_smul_dirac_add_smul hη n x s
    rw [h n, nonpos_iff_eq_zero, smul_apply, smul_eq_mul] at hle
    exact (mul_eq_zero.1 hle).resolve_left (pow_ne_zero n hb)
  · refine nonpos_iff_eq_zero.1 <|
      (pow_apply_le_pow_smul_sum_pow_apply_of_apply_eq_smul_dirac_add_smul hη n x s).trans_eq ?_
    simp [_root_.sum_apply, h]

/-- A kernel `η` that holds with weight `a` and otherwise moves by `κ` with weight `b ≠ 0` is
`φ`-irreducible exactly when `κ` is, for every measure `φ`: `η` reaches a set from `x` in some
number of steps exactly when `κ` does. For `a = b = 1 / 2`, `η` is the lazy version of `κ`. -/
theorem isIrreducible_iff_of_apply_eq_smul_dirac_add_smul {φ : Measure α} {κ η : Kernel α α}
    {a b : ℝ≥0∞} (hb : b ≠ 0) (hη : ∀ x, η x = a • Measure.dirac x + b • κ x) :
    IsIrreducible φ η ↔ IsIrreducible φ κ := by
  simp only [isIrreducible_iff]
  refine forall₃_congr fun A _ _ => forall_congr' fun x => ?_
  simpa [pos_iff_ne_zero] using
    (forall_pow_apply_eq_zero_iff_of_apply_eq_smul_dirac_add_smul hb hη x A).not

/-- The lazy version of `κ` is `φ`-irreducible exactly when `κ` is, for every measure `φ` and
every kernel `κ`: the lazy chain reaches a set from `x` in some number of steps exactly when the
chain of `κ` does. -/
@[simp]
theorem isIrreducible_lazyKernel_iff {φ : Measure α} {κ : Kernel α α} :
    IsIrreducible φ (lazyKernel κ) ↔ IsIrreducible φ κ :=
  isIrreducible_iff_of_apply_eq_smul_dirac_add_smul (a := 2⁻¹) (b := 2⁻¹) (by simp)
    fun x => by rw [lazyKernel_apply, smul_add]

/-- The lazy version of a `φ`-irreducible kernel is `φ`-irreducible. -/
instance isIrreducible_lazyKernel {φ : Measure α} {κ : Kernel α α} [IsIrreducible φ κ] :
    IsIrreducible φ (lazyKernel κ) :=
  isIrreducible_lazyKernel_iff.2 ‹_›

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The real transition matrix of the lazy version of a finite kernel is `(1 + P) / 2`, on every
state space with measurable singletons. -/
@[simp]
theorem transitionMatrix_lazyKernel [DecidableEq S] (κ : Kernel S S) [IsFiniteKernel κ] :
    (lazyKernel κ).transitionMatrix = (2⁻¹ : ℝ) • (1 + κ.transitionMatrix) := by
  ext x y
  by_cases hxy : x = y <;> simp [measureReal_add_apply, hxy, -smul_add]

end ProbabilityTheory.Kernel
