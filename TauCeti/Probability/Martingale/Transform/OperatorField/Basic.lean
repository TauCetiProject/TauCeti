/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Data.Int.Interval
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Apply
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField

/-!
# Martingale transforms with operator-valued coefficients

For a process `f : ℤ → Ω → E` and operator fields `z : Ω → E →L[𝕜] Y` and
`v : ℤ → Ω → E →L[𝕜] Y`, the transform of `f` started at time `a` is

  `T_n f = z (f a) + ∑_{a < j ≤ n} v j (f j - f (j - 1))`

(`TauCeti.martingaleTransform`). Before time `a` it is `z (f a)`. The coefficient `z` acts on the
initial value and each `v j` on the `j`-th martingale difference. In applications `z` is measurable
at time `a`, or at the tail σ-algebra, and `v` is predictable: the orbits `ω ↦ v j ω x` are strongly
measurable at time `j - 1`. Only the orbits are assumed measurable, never the operator-valued maps
themselves, and the essential bounds `‖v j ω x‖ ≤ C ‖x‖` may have an exceptional null set
depending on `x`. Changing the coefficients on such null sets changes the transform of an almost
everywhere strongly measurable process only on a null set.

The transform is linear in the process and local: it commutes with indicators of sets. Starting
earlier while the process is constant, or continuing after it has become constant, leaves it
unchanged. For fixed coefficients, the starting value and the differences in the finite window
determine the terminal transform, which is invariant under zero padding.

The adjoint pairing of the transform with a dual-valued martingale is proved in
`TauCeti.Probability.Martingale.Transform.OperatorField.Adjoint`.

## Main definitions and results

* `TauCeti.martingaleTransform`: the transform started at `a`, evaluated at time `n`.
* `TauCeti.stronglyMeasurable_martingaleTransform`,
  `MeasureTheory.AEStronglyMeasurable.martingaleTransform`, `TauCeti.memLp_martingaleTransform`:
  measurability at time `n`, almost everywhere strong measurability and membership in `Lᵖ`.
* `TauCeti.martingaleTransform_ae_eq`: coefficients with almost everywhere equal orbits give
  almost everywhere equal transforms of an almost everywhere strongly measurable process.
* `TauCeti.martingaleTransform_congr_ae`: almost everywhere equal process levels give almost
  everywhere equal transforms.
* `TauCeti.martingaleTransform_eq_of_constant_before`,
  `TauCeti.martingaleTransform_eq_of_constant_after`: padding by zero differences does not change
  the transform; `TauCeti.martingaleTransform_ae_eq_of_constant_before` and
  `TauCeti.martingaleTransform_ae_eq_of_constant_after` are the almost everywhere versions.
* `TauCeti.martingaleTransform_add_sub_min`: at any time `n ≤ b`, the transform of a process
  started at `a`, stopped at `b` and shifted by `c` is `z c` plus the weighted differences over
  `(a, n]`; by `TauCeti.martingaleTransform_eq_add_sub_min_add`, at time `b` the transform of the
  process itself exceeds it by `z (g a - c)`.
* `TauCeti.martingaleTransform_min_const`: stopping the process at a time `b ≥ a` does not change
  its transform at the times `n ≤ b`.
* `TauCeti.martingaleTransform_sub_eq_sum_Ioc`: the increment of the transform between two times is
  the sum of the weighted differences between them.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5.a (martingale transforms with operator-valued coefficients).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

section Field

variable {𝕜 : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y} {a b n : ℤ} {f g : ℤ → Ω → E}

variable (z v a) in
/-- The **martingale transform** of `f` with initial coefficient `z` and difference coefficients
`v`, started at time `a` and evaluated at time `n`:
`z (f a) + ∑_{a < j ≤ n} v j (f j - f (j - 1))`. Before time `a` it is `z (f a)`. -/
def martingaleTransform (f : ℤ → Ω → E) (n : ℤ) (ω : Ω) : Y :=
  z ω (f a ω) + ∑ j ∈ Ioc a n, v j ω (f j ω - f (j - 1) ω)

variable (z v a) in
/-- The defining formula of the martingale transform. -/
theorem martingaleTransform_apply (f : ℤ → Ω → E) (n : ℤ) (ω : Ω) :
    martingaleTransform z v a f n ω =
      z ω (f a ω) + ∑ j ∈ Ioc a n, v j ω (f j ω - f (j - 1) ω) :=
  (rfl)

variable (z v) in
/-- Up to its starting time the transform is the initial coefficient applied to the
starting value. -/
@[simp]
theorem martingaleTransform_of_le (h : n ≤ a) (f : ℤ → Ω → E) (ω : Ω) :
    martingaleTransform z v a f n ω = z ω (f a ω) := by
  simp [martingaleTransform_apply, Ioc_eq_empty_of_le h]

/-- Before its starting time `a` the transform repeats its starting value, so its maximum up to a
time `b ≥ a` is its maximum over `[a, b]`. -/
theorem iSup_le_eNorm_martingaleTransform_eq_iSup_Icc (hab : a ≤ b) (f : ℤ → Ω → E) :
    (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a f j ω‖ₑ) =
      fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform z v a f j ω‖ₑ := by
  funext ω
  refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
    (iSup₂_mono' fun j hj ↦ ⟨j, (mem_Icc.1 hj).2, le_rfl⟩)
  rcases le_total j a with hja | haj
  · rw [martingaleTransform_of_le z v hja]
    refine le_iSup₂_of_le (f := fun j (_ : j ∈ Icc a b) ↦ ‖martingaleTransform z v a f j ω‖ₑ)
      a (left_mem_Icc.2 hab) ?_
    rw [martingaleTransform_of_le z v le_rfl]
  · exact le_iSup₂_of_le (f := fun j (_ : j ∈ Icc a b) ↦ ‖martingaleTransform z v a f j ω‖ₑ)
      j (mem_Icc.2 ⟨haj, hj⟩) le_rfl

variable (z v a) in
/-- From a time `n` at or after the starting time `a`, one more step of the transform adds the
next coefficient applied to the next difference. -/
theorem martingaleTransform_add_one (h : a ≤ n) (f : ℤ → Ω → E) (ω : Ω) :
    martingaleTransform z v a f (n + 1) ω =
      martingaleTransform z v a f n ω + v (n + 1) ω (f (n + 1) ω - f n ω) := by
  rw [martingaleTransform_apply, martingaleTransform_apply, ← insert_Ioc_right_eq_Ioc_add_one h,
    sum_insert (by simp)]
  simp only [add_sub_cancel_right]
  abel

variable (z v) in
/-- Between two times `j ≤ b` at or after the starting time, the transform changes by the weighted
differences over `(j, b]`. -/
theorem martingaleTransform_sub_eq_sum_Ioc {j : ℤ} (haj : a ≤ j) (hjb : j ≤ b) (f : ℤ → Ω → E)
    (ω : Ω) :
    martingaleTransform z v a f b ω - martingaleTransform z v a f j ω =
      ∑ k ∈ Ioc j b, v k ω (f k ω - f (k - 1) ω) := by
  rw [martingaleTransform_apply, martingaleTransform_apply, ← sum_Ioc_add_sum_Ioc _ haj hjb,
    add_sub_add_left_eq_sub, add_sub_cancel_left]

section Linear

variable (z v a)

@[simp]
theorem martingaleTransform_zero (n : ℤ) : martingaleTransform z v a (0 : ℤ → Ω → E) n = 0 := by
  ext ω
  simp [martingaleTransform_apply]

@[simp]
theorem martingaleTransform_add (f g : ℤ → Ω → E) (n : ℤ) :
    martingaleTransform z v a (f + g) n =
      martingaleTransform z v a f n + martingaleTransform z v a g n := by
  ext ω
  simp only [martingaleTransform_apply, Pi.add_apply, add_sub_add_comm, map_add, sum_add_distrib]
  abel

@[simp]
theorem martingaleTransform_smul (c : 𝕜) (f : ℤ → Ω → E) (n : ℤ) :
    martingaleTransform z v a (c • f) n = c • martingaleTransform z v a f n := by
  ext ω
  simp only [martingaleTransform_apply, Pi.smul_apply, ← smul_sub, map_smul, smul_add, smul_sum]

@[simp]
theorem martingaleTransform_neg (f : ℤ → Ω → E) (n : ℤ) :
    martingaleTransform z v a (-f) n = -martingaleTransform z v a f n := by
  ext ω
  simp only [martingaleTransform_apply, Pi.neg_apply, ← neg_sub', map_neg, sum_neg_distrib,
    neg_add]

@[simp]
theorem martingaleTransform_sub (f g : ℤ → Ω → E) (n : ℤ) :
    martingaleTransform z v a (f - g) n =
      martingaleTransform z v a f n - martingaleTransform z v a g n := by
  simp [sub_eq_add_neg]

/-- **Locality.** Restricting the process to a set restricts its transform to that set. -/
@[simp]
theorem martingaleTransform_indicator (s : Set Ω) (f : ℤ → Ω → E) (n : ℤ) :
    martingaleTransform z v a (fun j ↦ s.indicator (f j)) n =
      s.indicator (martingaleTransform z v a f n) := by
  ext ω
  by_cases hω : ω ∈ s <;> simp [martingaleTransform_apply, hω]

/-- Restricting the scalars of the coefficients, for instance from `ℂ` to `ℝ`, does not change
the transform. -/
@[simp]
theorem martingaleTransform_restrictScalars (𝕜' : Type*) [NormedField 𝕜'] [NormedSpace 𝕜' E]
    [NormedSpace 𝕜' Y] [LinearMap.CompatibleSMul E Y 𝕜' 𝕜] (f : ℤ → Ω → E) (n : ℤ) :
    martingaleTransform (fun ω ↦ (z ω).restrictScalars 𝕜') (fun j ω ↦ (v j ω).restrictScalars 𝕜')
      a f n = martingaleTransform z v a f n := by
  ext ω
  simp [martingaleTransform_apply]

end Linear

variable (z v) in
/-- The transform at a time `n ≤ b` of `g` started at time `a ≤ b`, stopped at time `b` and
shifted by `c`, namely `k ↦ c + (g (min k b) - g (min k a))`, is the initial coefficient applied
to `c` plus the weighted differences of `g` over `(a, n]`. -/
theorem martingaleTransform_add_sub_min (c : Ω → E) (hab : a ≤ b) (hnb : n ≤ b) (ω : Ω) :
    martingaleTransform z v a (fun k ↦ c + (g (min k b) - g (min k a))) n ω =
      z ω (c ω) + ∑ j ∈ Ioc a n, v j ω (g j ω - g (j - 1) ω) := by
  rw [martingaleTransform_apply, min_eq_left hab, min_self, sub_self, add_zero]
  refine congrArg _ (sum_congr rfl fun j hj ↦ ?_)
  obtain ⟨h₁, h₂⟩ := mem_Ioc.1 hj
  rw [min_eq_left (h₂.trans hnb), min_eq_right h₁.le, min_eq_left (by omega : j - 1 ≤ b),
    min_eq_right (by omega : a ≤ j - 1)]
  simp

variable (z v) in
/-- The transform at time `b` of `g` started at time `a ≤ b` is the transform of the shifted
stopped process `k ↦ c + (g (min k b) - g (min k a))` plus the initial coefficient applied to
`g a - c`. -/
theorem martingaleTransform_eq_add_sub_min_add (c : Ω → E) (hab : a ≤ b) (ω : Ω) :
    martingaleTransform z v a g b ω =
      martingaleTransform z v a (fun k ↦ c + (g (min k b) - g (min k a))) b ω +
        z ω (g a ω - c ω) := by
  rw [martingaleTransform_add_sub_min z v c hab le_rfl, martingaleTransform_apply, map_sub]
  abel

variable (z v) in
/-- Stopping a process at a time `b ≥ a` does not change its transform started at time `a` at the
times `n ≤ b`. -/
theorem martingaleTransform_min_const (hab : a ≤ b) (hnb : n ≤ b) (f : ℤ → Ω → E) :
    martingaleTransform z v a (fun k ↦ f (min k b)) n = martingaleTransform z v a f n := by
  ext ω
  rw [martingaleTransform_apply, martingaleTransform_apply, min_eq_left hab]
  refine congrArg _ (sum_congr rfl fun j hj ↦ ?_)
  have hjb : j ≤ b := (mem_Ioc.1 hj).2.trans hnb
  rw [min_eq_left hjb, min_eq_left (by omega : j - 1 ≤ b)]

/-- The weighted differences of a process vanish on a stretch of times where it is constant. -/
private theorem clm_apply_sub_eq_zero_of_constant {ω : Ω} {c d : ℤ} {x : E}
    (hf : ∀ j ∈ Icc c d, f j ω = x) {j : ℤ} (hj : j ∈ Ioc c d) :
    v j ω (f j ω - f (j - 1) ω) = 0 := by
  obtain ⟨h₁, h₂⟩ := mem_Ioc.1 hj
  rw [hf j (mem_Icc.2 ⟨h₁.le, h₂⟩), hf (j - 1) (sub_one_mem_Icc_of_mem_Ioc hj), sub_self,
    map_zero]

/-- **Padding before the start.** If the process is constant on the times from `b` to `a`, the
transforms started at `b` and at `a` agree. -/
theorem martingaleTransform_eq_of_constant_before {ω : Ω} (hba : b ≤ a)
    (hf : ∀ j ∈ Icc b a, f j ω = f a ω) :
    martingaleTransform z v b f n ω = martingaleTransform z v a f n ω := by
  rw [martingaleTransform_apply, martingaleTransform_apply, hf b (left_mem_Icc.2 hba)]
  congr 1
  refine (sum_subset (Ioc_subset_Ioc_left hba) fun j hj hja ↦
    clm_apply_sub_eq_zero_of_constant hf ?_).symm
  simp only [mem_Ioc] at hj hja ⊢
  omega

/-- **Padding after the end.** If the process is constant on the times from `b` to `n`, the
transform at time `n` equals the transform at time `b`. -/
theorem martingaleTransform_eq_of_constant_after {ω : Ω} (hbn : b ≤ n)
    (hf : ∀ j ∈ Icc b n, f j ω = f b ω) :
    martingaleTransform z v a f n ω = martingaleTransform z v a f b ω := by
  rw [martingaleTransform_apply, martingaleTransform_apply]
  congr 1
  refine (sum_subset (Ioc_subset_Ioc_right hbn) fun j hj hjb ↦
    clm_apply_sub_eq_zero_of_constant hf ?_).symm
  simp only [mem_Ioc] at hj hjb ⊢
  omega

/-- **Padding before the start, almost everywhere.** If the process is almost everywhere equal to
its value at time `a` at each time from `b` to `a`, the transforms started at `b` and at `a` agree
almost everywhere. -/
theorem martingaleTransform_ae_eq_of_constant_before (hba : b ≤ a)
    (hf : ∀ j ∈ Icc b a, f j =ᵐ[μ] f a) :
    martingaleTransform z v b f n =ᵐ[μ] martingaleTransform z v a f n := by
  filter_upwards [(Filter.eventually_all_finset _).2 hf] with ω hω
  exact martingaleTransform_eq_of_constant_before hba hω

/-- **Padding after the end, almost everywhere.** If the process is almost everywhere equal to its
value at time `b` at each time from `b` to `n`, the transform at time `n` equals the transform at
time `b` almost everywhere. -/
theorem martingaleTransform_ae_eq_of_constant_after (hbn : b ≤ n)
    (hf : ∀ j ∈ Icc b n, f j =ᵐ[μ] f b) :
    martingaleTransform z v a f n =ᵐ[μ] martingaleTransform z v a f b := by
  filter_upwards [(Filter.eventually_all_finset _).2 hf] with ω hω
  exact martingaleTransform_eq_of_constant_after hbn hω

/-- The transform at a time `n` after its start is strongly measurable at time `n` when each level
of the process in the window is strongly measurable at its own time, the orbits of `z` are strongly
measurable at the starting time and those of each `v j` at time `j`. -/
theorem stronglyMeasurable_martingaleTransform {ℱ : Filtration ℤ m}
    (hf : ∀ j ∈ Icc a n, StronglyMeasurable[ℱ j] (f j)) (han : a ≤ n)
    (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hv : ∀ j ∈ Ioc a n, ∀ x, StronglyMeasurable[ℱ j] fun ω ↦ v j ω x) :
    StronglyMeasurable[ℱ n] (martingaleTransform z v a f n) := by
  rw [funext (martingaleTransform_apply z v a f n)]
  refine (((hf a (left_mem_Icc.2 han)).clm_apply_of_forall hz).mono (ℱ.mono han)).add
    (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_)
  obtain ⟨h₁, h₂⟩ := mem_Ioc.1 hj
  exact ((hf j (mem_Icc.2 ⟨h₁.le, h₂⟩)).sub ((hf (j - 1) (sub_one_mem_Icc_of_mem_Ioc hj)).mono
    (ℱ.mono (Order.sub_one_wcovBy j).le))).clm_apply_of_forall (hv j hj) |>.mono (ℱ.mono h₂)

/-- **Changing the process on null sets.** Almost everywhere equal process levels at the start
and throughout the active window give almost everywhere equal transforms with fixed coefficients.
No measurability assumptions are needed. -/
theorem martingaleTransform_congr_ae (hfa : f a =ᵐ[μ] g a)
    (hf : ∀ j ∈ Ioc a n, f j =ᵐ[μ] g j) :
    martingaleTransform z v a f n =ᵐ[μ] martingaleTransform z v a g n := by
  have hf' := forall_mem_Ioc_sub_one (P := fun j ↦ f j =ᵐ[μ] g j) hfa hf
  filter_upwards [hfa, (Filter.eventually_all_finset _).2 hf,
    (Filter.eventually_all_finset _).2 hf'] with ω h₀ h₁ h₂
  simp only [martingaleTransform_apply, h₀]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [h₁ j hj, h₂ j hj]

end Field

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {z z' : Ω → E →L[𝕜] Y} {v v' : ℤ → Ω → E →L[𝕜] Y} {a n : ℤ}
  {f : ℤ → Ω → E}

/-- The transform of a process in `Lᵖ` is in `Lᵖ` when the coefficients have almost everywhere
strongly measurable orbits with essential bounds, tested on each vector separately. -/
theorem memLp_martingaleTransform {p : ℝ≥0∞} (hfa : MemLp (f a) p μ)
    (hf : ∀ j ∈ Ioc a n, MemLp (f j) p μ) (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j ∈ Ioc a n, ∀ x, AEStronglyMeasurable (fun ω ↦ v j ω x) μ)
    (hvC : ∀ j ∈ Ioc a n, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖) :
    MemLp (martingaleTransform z v a f n) p μ := by
  rw [funext (martingaleTransform_apply z v a f n)]
  have hf' := forall_mem_Ioc_sub_one (P := fun j ↦ MemLp (f j) p μ) hfa hf
  obtain ⟨C, hC⟩ := hzC
  refine (hfa.clm_apply_of_forall hz hC).add (memLp_finsetSum _ fun j hj ↦ ?_)
  obtain ⟨Cj, hCj⟩ := hvC j hj
  exact ((hf j hj).sub (hf' j hj)).clm_apply_of_forall (hv j hj) hCj

/-- The transform of a process whose levels used up to time `n` are almost everywhere strongly
measurable is almost everywhere strongly measurable when the coefficients used up to time `n` have
almost everywhere strongly measurable orbits, with exceptional null sets that may depend on the
vector. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.martingaleTransform
    (hfa : AEStronglyMeasurable (f a) μ)
    (hf : ∀ j ∈ Ioc a n, AEStronglyMeasurable (f j) μ)
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    (hv : ∀ j ∈ Ioc a n, ∀ x, AEStronglyMeasurable (fun ω ↦ v j ω x) μ) :
    AEStronglyMeasurable (martingaleTransform z v a f n) μ := by
  rw [funext (martingaleTransform_apply z v a f n)]
  have hf' := forall_mem_Ioc_sub_one (P := fun j ↦ AEStronglyMeasurable (f j) μ) hfa hf
  exact (hfa.clm_apply_of_forall hz).add (Finset.aestronglyMeasurable_fun_sum _ fun j hj ↦
    ((hf j hj).sub (hf' j hj)).clm_apply_of_forall (hv j hj))

/-- **Changing coefficients on null sets.** If the orbits of the initial coefficients and of each
difference coefficient used up to time `n` agree almost everywhere, with exceptional null sets that
may depend on the vector, then so do the transforms of a process whose levels used up to time `n`
are almost everywhere strongly measurable. -/
theorem martingaleTransform_ae_eq (hfa : AEStronglyMeasurable (f a) μ)
    (hf : ∀ j ∈ Ioc a n, AEStronglyMeasurable (f j) μ)
    (hz : ∀ x, (fun ω ↦ z ω x) =ᵐ[μ] fun ω ↦ z' ω x)
    (hv : ∀ j ∈ Ioc a n, ∀ x, (fun ω ↦ v j ω x) =ᵐ[μ] fun ω ↦ v' j ω x) :
    martingaleTransform z v a f n =ᵐ[μ] martingaleTransform z' v' a f n := by
  have hf' := forall_mem_Ioc_sub_one (P := fun j ↦ AEStronglyMeasurable (f j) μ) hfa hf
  have hsum : ∀ᵐ ω ∂μ, ∀ j ∈ Ioc a n,
      v j ω (f j ω - f (j - 1) ω) = v' j ω (f j ω - f (j - 1) ω) :=
    (Filter.eventually_all_finset _).2 fun j hj ↦
      ((hf j hj).sub (hf' j hj)).clm_apply_ae_eq_of_forall (hv j hj)
  filter_upwards [hfa.clm_apply_ae_eq_of_forall hz, hsum] with ω h₀ h₁
  simp only [martingaleTransform_apply, h₀, sum_congr rfl h₁]

end NormedField

end TauCeti
