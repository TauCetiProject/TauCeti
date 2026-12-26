/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.SimpleStrategy.Congruence
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Data.Finsupp.Single
import TauCeti.Probability.Finance.SimpleStrategy.Refinement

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

When the time index is a linear order with a least element, every real simple process is of this
form, up to its value at `⊥` and to the choice of a presentation: overlapping intervals are cut at
all the endpoints, which gives a grid strictly increasing on `0, …, n`
(`exists_ofGridSeq_apply_eq_and_integral_eq`). So the results on simple strategies apply to all
real simple processes over such a time index. In particular, on `ℝ≥0`, the path of the elementary
integral depends only on the path of the simple process, up to a Lebesgue-null set of times
(`integral_apply_congr_of_ae_eq_nnvolume`).

## Main definitions

* `TauCeti.SimpleProcess.ofGridSeq τ n a`: the simple process with height `a j` on
  `(τ j, τ (j + 1)]` for `j < n`.

## Main statements

* `TauCeti.SimpleProcess.ofGridSeq_apply`, `TauCeti.SimpleProcess.integral_ofGridSeq_apply`: the
  process and the elementary integral of `ofGridSeq τ n a`.
* `TauCeti.SimpleProcess.coe_ofGridSeq`, `TauCeti.SimpleProcess.integral_ofGridSeq`: for real
  heights, they are the simple holding and the simple gains of `TauCeti.Finance`.
* `TauCeti.SimpleProcess.exists_ofGridSeq_apply_eq_and_integral_eq`: over a linearly ordered time
  index with a least element, every real simple process has the same values away from `⊥`, and the
  same elementary integrals, as some `ofGridSeq τ n a` with `τ 0 = ⊥` and `τ` strictly increasing
  on `0, …, n`.
* `TauCeti.SimpleProcess.integral_apply_congr_of_ae_eq_nnvolume`: on `ℝ≥0`, two real simple
  processes, possibly for different filtrations, whose paths agree at almost every time have the
  same elementary integrals against every real process.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal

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

/-- **Grid presentation of a real simple process.** Over a linearly ordered time index with a least
element, every real simple process `V` has, away from `⊥`, the values of a simple process
`ofGridSeq τ n a` on a grid with `τ 0 = ⊥` which is strictly increasing on `0, …, n`, and the same
elementary integral against every real process. The value of `V` at `⊥` is lost, since
`ofGridSeq τ n a` vanishes there. -/
theorem exists_ofGridSeq_apply_eq_and_integral_eq (V : SimpleProcess ℝ 𝓕) :
    ∃ (n : ℕ) (τ : ℕ → ι) (a : ℕ → Ω → ℝ) (hτ : StrictMonoOn τ (Set.Iic n))
      (ha : ∀ j < n, StronglyMeasurable[𝓕 (τ j)] (a j)) (hb : ∀ j < n, ∃ C, ∀ ω, ‖a j ω‖ ≤ C),
      τ 0 = ⊥ ∧ (∀ t ≠ ⊥, ∀ ω, V t ω = ofGridSeq τ n a hτ.monotoneOn ha hb t ω) ∧
        ∀ X : ι → Ω → ℝ, (V ● X) = (ofGridSeq τ n a hτ.monotoneOn ha hb ● X) := by
  obtain ⟨C, hC⟩ := V.exists_norm_value_le
  obtain ⟨n, τ, a, hτ₀, hτ, -, -, ha, -, hb, hhold, hgain⟩ :=
    Finance.exists_simpleHolding_simpleGains_eq_sum 𝓕 V.value.support Prod.fst Prod.snd V.value
      fun p _ ↦ V.stronglyMeasurable_value p
  refine ⟨n, τ, a, hτ, fun j _ ↦ ha j, fun j hj ↦ ⟨∑ _p ∈ V.value.support, C, fun ω ↦
    (hb j hj ω).trans (Finset.sum_le_sum fun p _ ↦ hC p ω)⟩, hτ₀, fun t ht ω ↦ ?_, fun X ↦ ?_⟩
  · rw [coe_ofGridSeq, hhold, V.apply_of_ne_bot ht]
  · ext t ω
    rw [integral_ofGridSeq, hgain, integral_apply]
    exact Finset.sum_congr rfl fun p hp ↦ by simp [V.le_of_mem_support_value p hp]

/-- On `ℝ≥0`, if the paths at `ω` of two real simple processes agree at almost every time, then
their elementary integrals against any real process agree at `ω`, at every time. The two processes
may be simple for different filtrations. -/
theorem integral_apply_congr_of_ae_eq_nnvolume {𝓕 𝓖 : Filtration ℝ≥0 mΩ}
    {V : SimpleProcess ℝ 𝓕} {W : SimpleProcess ℝ 𝓖} {ω : Ω}
    (h : (V · ω) =ᵐ[nnvolume] (W · ω)) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    (V ● X) t ω = (W ● X) t ω := by
  obtain ⟨n, τ, a, hτ, ha, hb, -, hV, hVX⟩ := V.exists_ofGridSeq_apply_eq_and_integral_eq
  obtain ⟨m, σ, b, hσ, hb', hc, -, hW, hWX⟩ := W.exists_ofGridSeq_apply_eq_and_integral_eq
  rw [hVX, hWX, integral_ofGridSeq, integral_ofGridSeq]
  refine Finance.simpleGains_congr_of_ae_eq_nnvolume hτ.monotoneOn hσ.monotoneOn ω ?_ t
  filter_upwards [h, Measure.ae_ne nnvolume 0] with u hu hu₀
  rw [← coe_ofGridSeq hτ.monotoneOn ha hb, ← coe_ofGridSeq hσ.monotoneOn hb' hc, ← hV u hu₀,
    ← hW u hu₀, hu]

end Integral

end SimpleProcess

end TauCeti
