/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Conditional
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Scalar martingale transforms

For scalar multipliers `v` and a process `f` indexed by `ℕ`, the scalar transform is
`scalarTransform v f n = v₀ f₀ + ∑_{j < n} v_{j+1} (f_{j+1} - f_j)`.
For predictable multipliers this is the martingale transform. The initial value is included.
The transform agrees almost everywhere with the transform reconstructed from any later
terminal value of a martingale. Fixed-horizon bounds pass to conditional-expectation
martingales with the same constant controlling the transform by the `Lᵖ` seminorm of the input
function `g`. For `1 ≤ p`, the `Lᵖ` distance between transforms is bounded by the distances of
their initial terms and transformed increments.

`TauCeti.exists_scalarTransform_ae_eq_of_monotone` preserves scalar transforms under a monotone
refinement of finitely many observation times. One assignment of old indices to refined steps
works for all coefficient functions, including deterministic signs and phases.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer (2016), Section 3.6, pp. 256–259.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E 𝕜 : Type*}

section ScalarTransform

variable [AddCommGroup E] [SMul 𝕜 E]

/-- The scalar transform of a process `f` by multipliers `v` at time `n`:
`v₀ f₀ + ∑_{j < n} v_{j+1} (f_{j+1} - f_j)`. For a predictable `v` this is the martingale
transform of `f` by `v`. -/
def scalarTransform (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  v 0 ω • f 0 ω + ∑ j ∈ Finset.range n, v (j + 1) ω • (f (j + 1) ω - f j ω)

theorem scalarTransform_apply (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    scalarTransform v f n ω =
      v 0 ω • f 0 ω + ∑ j ∈ Finset.range n, v (j + 1) ω • (f (j + 1) ω - f j ω) :=
  (rfl)

/-- Changing a path almost everywhere through the terminal time preserves its scalar
transform almost everywhere. No condition on the multipliers is needed. -/
theorem scalarTransform_congr_ae {m : MeasurableSpace Ω} {μ : Measure Ω}
    (v : ℕ → Ω → 𝕜) {f g : ℕ → Ω → E} {n : ℕ}
    (hfg : ∀ j ≤ n, f j =ᵐ[μ] g j) :
    scalarTransform v f n =ᵐ[μ] scalarTransform v g n := by
  filter_upwards [ae_all_iff.2 fun j : Fin (n + 1) ↦ hfg j (by omega)] with ω hω
  simp only [scalarTransform_apply]
  rw [hω ⟨0, by omega⟩]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [hω ⟨j + 1, by simpa using Finset.mem_range.mp hj⟩,
      hω ⟨j, by have := Finset.mem_range.mp hj; omega⟩]

@[simp]
theorem scalarTransform_zero (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (ω : Ω) :
    scalarTransform v f 0 ω = v 0 ω • f 0 ω := by
  simp [scalarTransform_apply]

theorem scalarTransform_succ (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    scalarTransform v f (n + 1) ω =
      scalarTransform v f n ω + v (n + 1) ω • (f (n + 1) ω - f n ω) := by
  simp only [scalarTransform_apply, Finset.sum_range_succ, add_assoc]

/-- Each jump of a scalar transform is the corresponding jump multiplied by its
coefficient, including the jump at zero. -/
@[simp] theorem jumpDiff_scalarTransform (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E)
    (j : ℕ) (ω : Ω) :
    jumpDiff (scalarTransform v f) j ω = v j ω • jumpDiff f j ω := by
  cases j <;> simp [scalarTransform_succ]

/-- The scalar transform is the weighted sum of the differences, including the initial value. -/
theorem scalarTransform_eq_sum_jumpDiff (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) :
    scalarTransform v f n ω = ∑ j ∈ Finset.range (n + 1), v j ω • jumpDiff f j ω := by
  rw [Finset.sum_range_succ', scalarTransform_apply, add_comm]
  simp only [jumpDiff_zero, jumpDiff_succ]

/-- The scalar transform at a later time adds the transformed increments in between. -/
theorem scalarTransform_eq_add_sum_Ico (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) {a b : ℕ} (hab : a ≤ b)
    (ω : Ω) :
    scalarTransform v f b ω =
      scalarTransform v f a ω + ∑ j ∈ Finset.Ico a b, v (j + 1) ω • (f (j + 1) ω - f j ω) := by
  simp only [scalarTransform_apply, add_assoc, Finset.sum_range_add_sum_Ico _ hab]

/-- The scalar transform commutes with precomposition by a map `e`. -/
theorem scalarTransform_comp_apply {Ω' : Type*} (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (e : Ω' → Ω)
    (n : ℕ) (x : Ω') :
    scalarTransform (fun j ↦ v j ∘ e) (fun j ↦ f j ∘ e) n x = scalarTransform v f n (e x) := by
  simp only [scalarTransform_apply, Function.comp_apply]

/-- The scalar transform depends only on the coefficients through the terminal time. -/
theorem scalarTransform_congr_coeff {v w : ℕ → Ω → 𝕜} (f : ℕ → Ω → E) {n : ℕ}
    (h : ∀ i ≤ n, v i = w i) : scalarTransform v f n = scalarTransform w f n := by
  ext ω
  simp only [scalarTransform_apply, h 0 (Nat.zero_le n)]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [h (i + 1) (Nat.succ_le_iff.mpr (Finset.mem_range.mp hi))]

/-- Changing coefficients almost everywhere through the horizon preserves a scalar transform
almost everywhere. Neither predictability nor measurability of the path is needed. -/
theorem scalarTransform_congr_coeff_ae {m : MeasurableSpace Ω} {μ : Measure Ω}
    (f : ℕ → Ω → E) {v w : ℕ → Ω → 𝕜} {n : ℕ}
    (h : ∀ j ≤ n, v j =ᵐ[μ] w j) : scalarTransform v f n =ᵐ[μ] scalarTransform w f n := by
  filter_upwards [ae_all_iff.2 fun j : Fin (n + 1) ↦ h j (by omega)] with ω hω
  simp only [scalarTransform_eq_sum_jumpDiff]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [hω ⟨j, Finset.mem_range.mp hj⟩]

end ScalarTransform

/-- The scalar transform with all coefficients equal to one recovers the original process. -/
@[simp]
theorem scalarTransform_one [AddCommGroup E] [Monoid 𝕜] [MulAction 𝕜 E]
    (f : ℕ → Ω → E) (n : ℕ) : scalarTransform (fun _ _ ↦ (1 : 𝕜)) f n = f n := by
  ext ω
  simp only [scalarTransform_apply, one_smul]
  exact (Finset.eq_sum_range_sub (fun k ↦ f k ω) n).symm

section Refinement

variable [AddCommGroup E] [Semiring 𝕜] [Module 𝕜 E]
  {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- If across each stage `[t k, t (k + 1))` of a refinement the new multipliers act on the
increments of `g` as `v k` does, and `g` recovers `f` at the end of each stage, then the scalar
transforms agree at the ends of the stages. -/
theorem scalarTransform_ae_eq_of_stages {v w : ℕ → Ω → 𝕜} {f g : ℕ → Ω → E}
    {t : ℕ → ℕ} {n : ℕ} (ht : Monotone t) (ht0 : t 0 = 0) (hw0 : w 0 = v 0)
    (hstep : ∀ k ≤ n, ∀ i, t k ≤ i → i < t (k + 1) → ∀ ω,
      w (i + 1) ω • (g (i + 1) ω - g i ω) = v k ω • (g (i + 1) ω - g i ω))
    (hfg : ∀ k ≤ n, f k =ᵐ[μ] g (t (k + 1))) :
    ∀ k ≤ n, scalarTransform v f k =ᵐ[μ] scalarTransform w g (t (k + 1)) := by
  -- across stage `k` the transform of `g` increases by `v k` times the increment of `g`
  have hadd (k : ℕ) (hk : k ≤ n) (ω : Ω) : scalarTransform w g (t (k + 1)) ω =
      scalarTransform w g (t k) ω + v k ω • (g (t (k + 1)) ω - g (t k) ω) := by
    rw [scalarTransform_eq_add_sum_Ico w g (ht k.le_succ) ω, Finset.sum_congr rfl
      fun i hi => hstep k hk i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2 ω,
      ← Finset.smul_sum, Finset.sum_Ico_sub (fun i => g i ω) (ht k.le_succ)]
  intro k hk
  induction k with
  | zero =>
    filter_upwards [hfg 0 hk] with ω hω
    rw [hadd 0 hk ω, ht0, scalarTransform_zero, scalarTransform_zero, hw0, ← smul_add,
      add_sub_cancel, hω]
  | succ k ih =>
    filter_upwards [ih (by omega), hfg k (by omega), hfg (k + 1) hk] with ω h₁ h₂ h₃
    rw [scalarTransform_succ, hadd (k + 1) hk ω, h₁, h₂, h₃]

end Refinement

section TimeRefinement

variable [AddCommGroup E] [DistribSMul 𝕜 E] {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- A monotone refinement of finitely many observation times admits one assignment of old
indices to new increments that preserves every scalar transform at the observation times.
In particular, deterministic coefficients remain deterministic, and every new coefficient is an
old one. The assignment is independent of the coefficients.

Repeated observation times are allowed. The initial coefficient is repeated through `t 0`, so
no condition on `t 0` or on the initial value is needed. No predictability assertion is made for
arbitrary multiplier functions. -/
theorem exists_scalarTransform_ae_eq_of_monotone {n : ℕ}
    {t : Fin (n + 1) → ℕ} (ht : Monotone t) {f g : ℕ → Ω → E}
    (hfg : ∀ j : Fin (n + 1), f j =ᵐ[μ] g (t j)) :
    ∃ σ : ℕ → Fin (n + 1), ∀ v : ℕ → Ω → 𝕜, ∀ j : Fin (n + 1),
      scalarTransform v f j =ᵐ[μ] scalarTransform (fun i => v (σ i)) g (t j) := by
  classical
  -- Assign an increment to the first observation at or after its time.
  let idx (i : ℕ) : Fin (n + 1) := sInf {j | i ≤ t j}
  have hfirst (i : ℕ) (hi : i ≤ t 0) : idx i = 0 :=
    le_antisymm (sInf_le hi) (Fin.zero_le _)
  have hblock (k : ℕ) (hk : k < n) (i : ℕ) (hki : t ⟨k, by omega⟩ < i)
      (hik : i ≤ t ⟨k + 1, by omega⟩) : idx i = ⟨k + 1, by omega⟩ := by
    refine le_antisymm (sInf_le hik) (le_sInf fun j hj => ?_)
    have hkj : k < j := by
      by_contra h
      have hjk : j ≤ ⟨k, by omega⟩ := Nat.le_of_not_gt h
      have := ht hjk
      exact (not_lt_of_ge (hj.trans this)) hki
    exact hkj
  refine ⟨idx, fun v => ?_⟩
  let w (i : ℕ) := v (idx i)
  have hadd (a b : ℕ) (hab : a ≤ b) (c : Ω → 𝕜)
      (hc : ∀ i ∈ Finset.Ico a b, w (i + 1) = c) (ω : Ω) :
      scalarTransform w g b ω = scalarTransform w g a ω + c ω • (g b ω - g a ω) := by
    have hs : (∑ i ∈ Finset.Ico a b, w (i + 1) ω • (g (i + 1) ω - g i ω)) =
        c ω • (g b ω - g a ω) := by
      calc
        _ = ∑ i ∈ Finset.Ico a b, c ω • (g (i + 1) ω - g i ω) :=
          Finset.sum_congr rfl (fun i hi => by rw [hc i hi])
        _ = _ := by rw [← Finset.smul_sum, Finset.sum_Ico_sub (fun i => g i ω) hab]
    rw [scalarTransform_eq_add_sum_Ico w g hab, hs]
  have hzero (ω : Ω) : scalarTransform w g (t 0) ω = v 0 ω • g (t 0) ω := by
    rw [hadd 0 (t 0) (Nat.zero_le _) (v 0) (fun i hi => by
      simp only [w, hfirst (i + 1) (by have := Finset.mem_Ico.mp hi; omega), Fin.val_zero]),
      scalarTransform_zero]
    simp only [w, hfirst 0 (Nat.zero_le _), Fin.val_zero, ← smul_add, add_sub_cancel]
  intro j
  induction j using Fin.induction with
  | zero =>
    filter_upwards [hfg 0] with ω hω
    simp only [Fin.val_zero] at hω
    simpa only [Fin.val_zero, scalarTransform_zero, hω] using (hzero ω).symm
  | succ j ih =>
    filter_upwards [ih, hfg j.castSucc, hfg j.succ] with ω hω h₀ h₁
    simp only [Fin.val_succ, Fin.val_castSucc] at *
    rcases j with ⟨j, hj⟩
    simp only [Fin.succ_mk, Fin.castSucc_mk] at *
    have hle : t ⟨j, by omega⟩ ≤ t ⟨j + 1, by omega⟩ := ht (Nat.le_succ j)
    have hc (i : ℕ) (hi : i ∈ Finset.Ico (t ⟨j, by omega⟩) (t ⟨j + 1, by omega⟩)) :
        w (i + 1) = v (j + 1) := by
      simp only [w, hblock j hj (i + 1)
        (by have := Finset.mem_Ico.mp hi; omega)
        (by have := Finset.mem_Ico.mp hi; omega), Fin.val_mk]
    rw [scalarTransform_succ, hadd _ _ hle _ hc, hω, h₀, h₁]

end TimeRefinement

/-- Bounded predictable coefficients indexed by the initial time and `Fin n` extend to
natural time with the same bound through time `n`. The transform agrees almost everywhere
with the weighted sum for any versions of the initial value and increments. -/
theorem _root_.MeasureTheory.Filtration.exists_scalarTransform_ae_eq_add_sum_fin
    [TopologicalSpace 𝕜] [ENorm 𝕜] {m : MeasurableSpace Ω} {μ : Measure Ω}
    (F : Filtration ℕ m) (E : Type*) [AddCommGroup E] [SMul 𝕜 E] {n : ℕ} {B : ℝ≥0∞}
    (a : Ω → 𝕜) (c : Fin n → Ω → 𝕜)
    (ha : AEStronglyMeasurable[F 0] a μ) (haB : eLpNorm a ∞ μ ≤ B)
    (hc : ∀ i, AEStronglyMeasurable[F i.val] (c i) μ) (hB : ∀ i, eLpNorm (c i) ∞ μ ≤ B) :
    ∃ v : ℕ → Ω → 𝕜,
      (∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ) ∧
      (∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ B) ∧
      ∀ {f : ℕ → Ω → E} {x : Ω → E} {d : Fin n → Ω → E}, f 0 =ᵐ[μ] x →
        (∀ i : Fin n, f (i + 1) - f i =ᵐ[μ] d i) →
        scalarTransform v f n =ᵐ[μ] fun ω ↦ a ω • x ω + ∑ i, c i ω • d i ω := by
  let v : ℕ → Ω → 𝕜
    | 0 => a
    | j + 1 => if h : j < n then c ⟨j, h⟩ else a
  have hv (j : ℕ) (hj : j ≤ n) : AEStronglyMeasurable[F (j - 1)] (v j) μ ∧
      eLpNorm (v j) ∞ μ ≤ B := by
    cases j with
    | zero => exact ⟨ha, haB⟩
    | succ j =>
      have h : j < n := hj
      simpa only [v, dite_eq_left h, Nat.add_sub_cancel] using And.intro (hc ⟨j, h⟩) (hB ⟨j, h⟩)
  refine ⟨v, fun j hj ↦ (hv j hj).1, fun j hj ↦ (hv j hj).2, ?_⟩
  intro f x d hf₀ hdf
  filter_upwards [hf₀, ae_all_iff.2 hdf] with ω h₀ hω
  rw [scalarTransform_apply, ← Fin.sum_univ_eq_sum_range, h₀]
  simp only [Pi.sub_apply] at hω
  simp [v, hω]

/-- Reindex bounded predictable coefficients on an integer window starting at `a` as
natural-time coefficients with the same bound. The transform has initial term `z ω • f a ω`,
and the same coefficients work for every path. -/
theorem _root_.MeasureTheory.Filtration.exists_scalarTransform_eq_add_sum_Ioc
    [TopologicalSpace 𝕜] [ENorm 𝕜] {m : MeasurableSpace Ω} {μ : Measure Ω}
    (F : Filtration ℤ m) (E : Type*)
    [AddCommGroup E] [SMul 𝕜 E] (a : ℤ) (N : ℕ) {B : ℝ≥0∞}
    (z : Ω → 𝕜) (v : ℤ → Ω → 𝕜)
    (hz : AEStronglyMeasurable[F a] z μ) (hzB : eLpNorm z ∞ μ ≤ B)
    (hv : ∀ j ∈ Finset.Ioc a (a + N), AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j ∈ Finset.Ioc a (a + N), eLpNorm (v j) ∞ μ ≤ B) :
    ∃ w : ℕ → Ω → 𝕜,
      (∀ j ≤ N,
        AEStronglyMeasurable[(F.comp (Nat.mono_cast.const_add a)) (j - 1)] (w j) μ) ∧
      (∀ j ≤ N, eLpNorm (w j) ∞ μ ≤ B) ∧
      ∀ f : ℤ → Ω → E,
        scalarTransform w (fun j ↦ f (a + j)) N =
          fun ω ↦ z ω • f a ω + ∑ j ∈ Finset.Ioc a (a + N), v j ω • (f j ω - f (j - 1) ω) := by
  let w (j : ℕ) := if j = 0 then z else v (a + j)
  have hw (j : ℕ) (hj : j ≤ N) :
      AEStronglyMeasurable[(F.comp (Nat.mono_cast.const_add a)) (j - 1)] (w j) μ := by
    rw [Filtration.comp_apply]
    cases j with
    | zero =>
      rw [Nat.zero_sub, Nat.cast_zero, add_zero]
      simpa only [w, ite_true] using hz
    | succ j =>
      rw [Nat.add_sub_cancel]
      have hm := hv (a + (j + 1 : ℕ)) (by simp; omega)
      have hi : a + (j + 1 : ℕ) - 1 = a + j := by omega
      rw [hi] at hm
      simpa only [w, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] using hm
  have hwB (j : ℕ) (hj : j ≤ N) : eLpNorm (w j) ∞ μ ≤ B := by
    by_cases hj0 : j = 0
    · simpa [w, hj0] using hzB
    · simpa [w, hj0] using hB (a + j) (by simp; omega)
  refine ⟨w, hw, hwB, fun f ↦ ?_⟩
  ext ω
  rw [scalarTransform_apply, Finset.sum_Ioc_add_eq_sum_range]
  simp only [w, ite_true, Nat.cast_zero, add_zero, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, ite_false]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [Nat.cast_add, ← add_assoc]

/-- The scalar transform vanishes at a point where every level of the process vanishes. -/
theorem scalarTransform_apply_eq_zero [AddCommGroup E] [SMulZeroClass 𝕜 E] (v : ℕ → Ω → 𝕜)
    {f : ℕ → Ω → E} {ω : Ω} (hf : ∀ k, f k ω = 0) (n : ℕ) : scalarTransform v f n ω = 0 := by
  simp [scalarTransform_apply, hf]

/-- A scalar transform is a.e. strongly measurable if the coefficients and the process are a.e.
strongly measurable through the terminal time. -/
theorem aestronglyMeasurable_scalarTransform_of_coeff [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] [TopologicalSpace 𝕜] [SMul 𝕜 E] [ContinuousSMul 𝕜 E]
    {m : MeasurableSpace Ω} {μ : Measure Ω} {v : ℕ → Ω → 𝕜} {f : ℕ → Ω → E} {n : ℕ}
    (hv : ∀ j ≤ n, AEStronglyMeasurable (v j) μ) (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ) :
    AEStronglyMeasurable (scalarTransform v f n) μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ v 0 ω • f 0 ω +
      ∑ j ∈ Finset.range n, v (j + 1) ω • (f (j + 1) ω - f j ω)) μ :=
    ((hv 0 (Nat.zero_le n)).smul (hf 0 (Nat.zero_le n))).add <|
      Finset.aestronglyMeasurable_fun_sum _ fun j hj ↦ by
        have hjn := Finset.mem_range.mp hj
        exact (hv (j + 1) (by omega)).smul ((hf (j + 1) (by omega)).sub (hf j (by omega)))
  exact hm.congr (.of_forall fun ω ↦ (scalarTransform_apply v f n ω).symm)

/-- A deterministic scalar transform is a.e. strongly measurable if the process is a.e.
strongly measurable through the terminal time. -/
theorem aestronglyMeasurable_scalarTransform [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E]
    {m : MeasurableSpace Ω} {μ : Measure Ω} (c : ℕ → 𝕜) {f : ℕ → Ω → E} {n : ℕ}
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ) :
    AEStronglyMeasurable (scalarTransform (fun j _ ↦ c j) f n) μ := by
  -- For the discrete topology on the scalars, continuity of each `c • ·` is joint continuity.
  let _ : TopologicalSpace 𝕜 := ⊥
  have : DiscreteTopology 𝕜 := ⟨rfl⟩
  have : ContinuousSMul 𝕜 E :=
    ⟨continuous_prod_of_discrete_left.2 fun c ↦ continuous_const_smul c⟩
  exact aestronglyMeasurable_scalarTransform_of_coeff (fun _ _ ↦ aestronglyMeasurable_const) hf

section Lp

open scoped ENNReal

variable [NormedAddCommGroup E] [SMul 𝕜 E] {m : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞}

/-- For `1 ≤ p`, the `Lᵖ` distance between two scalar transforms at time `n` is at most the
distance between their initial terms plus the distances between their transformed increments up
to time `n`. -/
theorem eLpNorm_scalarTransform_sub_le (hp : 1 ≤ p) (v w : ℕ → Ω → 𝕜) (f g : ℕ → Ω → E) (n : ℕ) :
    eLpNorm (scalarTransform v f n - scalarTransform w g n) p μ ≤
      eLpNorm (v 0 • f 0 - w 0 • g 0) p μ + ∑ j ∈ Finset.range n,
        eLpNorm (v (j + 1) • (f (j + 1) - f j) - w (j + 1) • (g (j + 1) - g j)) p μ := by
  induction n with
  | zero =>
    have h : scalarTransform v f 0 - scalarTransform w g 0 = v 0 • f 0 - w 0 • g 0 := by
      funext ω
      simp
    simp [h]
  | succ n ih =>
    have h : scalarTransform v f (n + 1) - scalarTransform w g (n + 1) =
        (scalarTransform v f n - scalarTransform w g n) +
          (v (n + 1) • (f (n + 1) - f n) - w (n + 1) • (g (n + 1) - g n)) := by
      funext ω
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', scalarTransform_succ]
      abel
    rw [h, Finset.sum_range_succ, ← add_assoc]
    exact (eLpNorm_add_le hp).trans (add_le_add_left ih _)

end Lp

section BoundedCoefficients

variable [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞}

/-- A uniform error `δ` in the levels through time `n` gives error at most
`B * (1 + 2 * n) * δ` in a deterministic transform whose coefficients have norm at most `B`.
No measurability assumptions are required for this seminorm estimate. -/
theorem eLpNorm_scalarTransform_sub_le_of_uniform_bound (hp : 1 ≤ p)
    (c : ℕ → 𝕜) (f g : ℕ → Ω → E) (n : ℕ) {B : ℝ≥0} {δ : ℝ≥0∞}
    (hc : ∀ j ≤ n, ‖c j‖ ≤ B) (hfg : ∀ j ≤ n, eLpNorm (f j - g j) p μ ≤ δ) :
    eLpNorm (scalarTransform (fun j _ ↦ c j) f n -
      scalarTransform (fun j _ ↦ c j) g n) p μ ≤ B * (1 + 2 * n) * δ := by
  have hsmul (j : ℕ) (u v : Ω → E) (hj : j ≤ n) :
      eLpNorm ((fun _ : Ω ↦ c j) • u - (fun _ : Ω ↦ c j) • v) p μ ≤
        B * eLpNorm (u - v) p μ := by
    have he : (fun _ : Ω ↦ c j) • u - (fun _ : Ω ↦ c j) • v = c j • (u - v) := by
      ext ω
      simp [smul_sub]
    rw [he, eLpNorm_const_smul]
    exact mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_coe.mpr (hc j hj)) le_rfl
  have hincr (j : ℕ) (hj : j ∈ Finset.range n) :
      eLpNorm ((fun _ : Ω ↦ c (j + 1)) • (f (j + 1) - f j) -
        (fun _ : Ω ↦ c (j + 1)) • (g (j + 1) - g j)) p μ ≤ B * (2 * δ) := by
    have hjn := Finset.mem_range.mp hj
    refine (hsmul (j + 1) _ _ (by omega)).trans (mul_le_mul' le_rfl ?_)
    have he : (f (j + 1) - f j) - (g (j + 1) - g j) =
        (f (j + 1) - g (j + 1)) - (f j - g j) := by abel
    rw [he, two_mul]
    exact (eLpNorm_sub_le hp).trans (add_le_add (hfg _ (by omega)) (hfg _ (by omega)))
  refine (eLpNorm_scalarTransform_sub_le hp _ _ f g n).trans
    ((add_le_add ((hsmul 0 _ _ (Nat.zero_le n)).trans
      (mul_le_mul' le_rfl (hfg 0 (Nat.zero_le n)))) (Finset.sum_le_sum hincr)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end BoundedCoefficients

/-- A martingale's scalar transform agrees almost everywhere with the transform reconstructed
from a terminal value at any later time. Coefficients need not be predictable. -/
theorem _root_.MeasureTheory.Martingale.ae_scalarTransform_condExp_eq
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SMul 𝕜 E]
    {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
    {f : ℕ → Ω → E} (hf : Martingale f F μ) (v : ℕ → Ω → 𝕜) {n N : ℕ} (hn : n ≤ N) :
    scalarTransform v (fun j ↦ μ[f N | F j]) n =ᵐ[μ] scalarTransform v f n := by
  filter_upwards [hf.ae_condDiff_eq_jumpDiff (n := N)] with x hx
  simp only [scalarTransform_eq_sum_jumpDiff]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← condDiff_eq_jumpDiff, hx j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hn)]

/-- A fixed-horizon scalar transform bound for all martingales gives the same bound for
conditional-expectation martingales, controlled by the `Lᵖ` seminorm of the input function `g`.
Coefficients need not be predictable. -/
theorem _root_.MeasureTheory.Filtration.eLpNorm_scalarTransform_condExp_le
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SMul 𝕜 E]
    {m : MeasurableSpace Ω} (F : Filtration ℕ m) (μ : Measure Ω)
    [SigmaFiniteFiltration μ F] {p : ℝ≥0∞} (hp : 1 ≤ p) (v : ℕ → Ω → 𝕜) (n : ℕ) {C : ℝ≥0}
    (h : ∀ f : ℕ → Ω → E, Martingale f F μ →
      eLpNorm (scalarTransform v f n) p μ ≤ C * eLpNorm (f n) p μ)
    (g : Ω → E) :
    eLpNorm (scalarTransform v (fun j ↦ μ[g | F j]) n) p μ ≤ C * eLpNorm g p μ := by
  refine (h _ (martingale_condExp g F μ)).trans ?_
  gcongr
  exact eLpNorm_condExp_le_eLpNorm g hp

end TauCeti
