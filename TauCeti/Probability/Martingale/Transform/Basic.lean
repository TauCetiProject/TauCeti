/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
import TauCeti.Data.Int.Interval
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Basic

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

The main result is the adjoint pairing (`TauCeti.integral_martingaleTransform_adjoint_pairing`).
Let `f` be a martingale with values in a Banach space `E` and `g` a martingale with values in the
dual of `Y`, both on a cover of a filtration, and let `a ≤ b`. Let the orbits of the real-linear
coefficient `z` be strongly measurable at time `a` and those of each `v j` at time `j - 1`, with
essential bounds `‖z ω x‖ ≤ C ‖x‖` and `‖v j ω x‖ ≤ C_j ‖x‖` tested on each vector separately for
the coefficients used in the window `a < j ≤ b`. If `f j ∈ L^p` and `g j ∈ L^q` on the window
`a ≤ j ≤ b`, for Hölder conjugate exponents `1 ≤ p, q ≤ ∞` including both endpoint pairs, then

  `∫ ⟪g b, T_b f⟫ = ∫ ⟪T*_b g, f b⟫`,

where `T*` is the transform of `g` with the pointwise adjoint coefficients `ℓ ↦ ℓ ∘ z` and
`ℓ ↦ ℓ ∘ v j`. These adjoint fields need not be predictable for the dual norm. When the level `a`
is σ-finite, membership `f b ∈ L^p` and `g b ∈ L^q` at the terminal time suffices
(`TauCeti.integral_martingaleTransform_adjoint_pairing_of_memLp`). The proof pairs each term with
the other martingale through operator fields measurable at an earlier time and uses that martingale
differences are orthogonal to such fields.

## Main definitions and results

* `TauCeti.martingaleTransform`: the transform started at `a`, evaluated at time `n`.
* `TauCeti.stronglyMeasurable_martingaleTransform`, `TauCeti.memLp_martingaleTransform`:
  measurability at time `n` and membership in `Lᵖ`.
* `TauCeti.martingaleTransform_ae_eq`: coefficients with almost everywhere equal orbits give
  almost everywhere equal transforms of an almost everywhere strongly measurable process.
* `TauCeti.martingaleTransform_congr_ae`: almost everywhere equal process levels give almost
  everywhere equal transforms.
* `TauCeti.martingaleTransform_eq_of_constant_before`,
  `TauCeti.martingaleTransform_eq_of_constant_after`: padding by zero differences does not change
  the transform; `TauCeti.martingaleTransform_ae_eq_of_constant_before` and
  `TauCeti.martingaleTransform_ae_eq_of_constant_after` are the almost everywhere versions.
* `TauCeti.integral_martingaleTransform_adjoint_pairing`,
  `TauCeti.integral_martingaleTransform_adjoint_pairing_of_memLp`: the adjoint pairing.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5.a (martingale transforms with operator-valued coefficients, the dual
  transform and Proposition 3.5.5).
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

end Linear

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

section Pairing

/-! ### The adjoint pairing -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y}
  {a b : ℤ} {f : ℤ → Ω → E} [CompleteSpace E] {ℱ : Filtration ℤ m} {g : ℤ → Ω → StrongDual ℝ Y}
  {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- The pairing of the initial terms: `∫ ⟪g b, z (f a)⟫ = ∫ ⟪g a, z (f b)⟫`. -/
private theorem integral_apply_clm_apply_start (hf : MartingaleOnCover f ℱ μ)
    (hg : MartingaleOnCover g ℱ μ) (hab : a ≤ b) (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (i₁ : Integrable (fun ω ↦ g b ω (z ω (f a ω))) μ)
    (i₂ : Integrable (fun ω ↦ g a ω (z ω (f b ω))) μ) :
    ∫ ω, g b ω (z ω (f a ω)) ∂μ = ∫ ω, g a ω (z ω (f b ω)) ∂μ := by
  -- Condition `g b` onto time `a` against `z (f a)`, then `f b` against `g a ∘ z`.
  have h₁ := hg.integral_clm_apply_eq hab (V := fun ω ↦ ContinuousLinearMap.apply ℝ ℝ (z ω (f a ω)))
    (fun ℓ ↦ ℓ.continuous.comp_stronglyMeasurable
      ((hf.stronglyAdapted a).clm_apply_of_forall hz))
    (by simpa only [ContinuousLinearMap.apply_apply] using i₁)
  have h₂ := hf.integral_clm_apply_eq hab (V := fun ω ↦ (g a ω).comp (z ω))
    (fun x ↦ by
      simpa only [ContinuousLinearMap.comp_apply] using
        (hg.stronglyAdapted a).clm_apply (hz x))
    (by simpa only [ContinuousLinearMap.comp_apply] using i₂)
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] at h₁ h₂
  rw [← h₁, ← h₂]

/-- The `j`-th term of the transform paired with `g b`, for a predictable field `w`:
`∫ ⟪g b, w (f j - f (j - 1))⟫ = ∫ ⟪g j - g (j - 1), w (f j - f (j - 1))⟫`. -/
private theorem integral_apply_clm_apply_sub_left (hf : MartingaleOnCover f ℱ μ)
    (hg : MartingaleOnCover g ℱ μ) {j : ℤ} (hjb : j ≤ b) {w : Ω → E →L[ℝ] Y}
    (hw : ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ w ω x)
    (hdf : MemLp (fun ω ↦ w ω (f j ω - f (j - 1) ω)) p μ) (hgj : MemLp (g j) q μ)
    (hgj' : MemLp (g (j - 1)) q μ)
    (i₁ : Integrable (fun ω ↦ g b ω (w ω (f j ω - f (j - 1) ω))) μ) :
    ∫ ω, g b ω (w ω (f j ω - f (j - 1) ω)) ∂μ =
      ∫ ω, (g j ω - g (j - 1) ω) (w ω (f j ω - f (j - 1) ω)) ∂μ := by
  have hj : j - 1 ≤ j := by omega
  have hdfm : StronglyMeasurable[ℱ j] fun ω ↦ w ω (f j ω - f (j - 1) ω) :=
    ((hf.stronglyAdapted j).sub ((hf.stronglyAdapted _).mono (ℱ.mono hj))).clm_apply_of_forall
      fun x ↦ (hw x).mono (ℱ.mono hj)
  have i₂ := hgj.integrable_apply hdf
  have i₃ := hgj'.integrable_apply hdf
  -- Condition `g b` onto time `j`; the term with `g (j - 1)` vanishes since `w` is predictable.
  have h₁ := hg.integral_clm_apply_eq hjb
    (V := fun ω ↦ ContinuousLinearMap.apply ℝ ℝ (w ω (f j ω - f (j - 1) ω)))
    (fun ℓ ↦ ℓ.continuous.comp_stronglyMeasurable hdfm)
    (by simpa only [ContinuousLinearMap.apply_apply] using i₁)
  have h₂ := hf.integral_clm_apply_sub_eq_zero hj (V := fun ω ↦ (g (j - 1) ω).comp (w ω))
    (fun x ↦ by
      simpa only [ContinuousLinearMap.comp_apply] using
        (hg.stronglyAdapted (j - 1)).clm_apply (hw x))
    (by simpa only [ContinuousLinearMap.comp_apply] using i₃)
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] at h₁ h₂
  rw [← h₁, ← sub_zero (∫ ω, g j ω _ ∂μ), ← h₂, ← integral_sub i₂ i₃]
  simp only [_root_.sub_apply]

/-- The `j`-th term of the adjoint transform paired with `f b`, for a predictable field `w`:
`∫ ⟪g j - g (j - 1), w (f b)⟫ = ∫ ⟪g j - g (j - 1), w (f j - f (j - 1))⟫`. -/
private theorem integral_apply_clm_apply_sub_right (hf : MartingaleOnCover f ℱ μ)
    (hg : MartingaleOnCover g ℱ μ) {j : ℤ} (hjb : j ≤ b) {w : Ω → E →L[ℝ] Y}
    (hw : ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ w ω x)
    (hwL : ∀ {u : Ω → E}, MemLp u p μ → MemLp (fun ω ↦ w ω (u ω)) p μ)
    (hdg : MemLp (g j - g (j - 1)) q μ)
    (hfj : MemLp (f j) p μ) (hfj' : MemLp (f (j - 1)) p μ)
    (i₁ : Integrable (fun ω ↦ (g j ω - g (j - 1) ω) (w ω (f b ω))) μ) :
    ∫ ω, (g j ω - g (j - 1) ω) (w ω (f b ω)) ∂μ =
      ∫ ω, (g j ω - g (j - 1) ω) (w ω (f j ω - f (j - 1) ω)) ∂μ := by
  have hj : j - 1 ≤ j := by omega
  have i₂ : Integrable (fun ω ↦ (g j ω - g (j - 1) ω) (w ω (f j ω))) μ :=
    hdg.integrable_apply (hwL hfj)
  have i₃ : Integrable (fun ω ↦ (g j ω - g (j - 1) ω) (w ω (f (j - 1) ω))) μ :=
    hdg.integrable_apply (hwL hfj')
  have hdgm : StronglyMeasurable[ℱ j] fun ω ↦ g j ω - g (j - 1) ω :=
    (hg.stronglyAdapted j).sub ((hg.stronglyAdapted _).mono (ℱ.mono hj))
  -- Condition `f b` onto time `j`; the term with `f (j - 1)` vanishes since `w` is predictable.
  have h₃ := hf.integral_clm_apply_eq hjb (V := fun ω ↦ (g j ω - g (j - 1) ω).comp (w ω))
    (fun x ↦ by
      simpa only [ContinuousLinearMap.comp_apply] using
        hdgm.clm_apply ((hw x).mono (ℱ.mono hj)))
    (by simpa only [ContinuousLinearMap.comp_apply] using i₁)
  have h₄ := hg.integral_clm_apply_sub_eq_zero hj
    (V := fun ω ↦ ContinuousLinearMap.apply ℝ ℝ (w ω (f (j - 1) ω)))
    (fun ℓ ↦ ℓ.continuous.comp_stronglyMeasurable
      ((hf.stronglyAdapted _).clm_apply_of_forall hw))
    (by simpa only [ContinuousLinearMap.apply_apply] using i₃)
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] at h₃ h₄
  rw [← h₃, ← sub_zero (∫ ω, (g j ω - g (j - 1) ω) (w ω (f j ω)) ∂μ), ← h₄,
    ← integral_sub i₂ i₃]
  simp only [map_sub]

/-- **The adjoint pairing of a martingale transform.** Let `f` be an `E`-valued martingale and `g`
a martingale with values in the dual of `Y`, both on a cover of a filtration, with `f j ∈ L^p` and
`g j ∈ L^q` for `a ≤ j ≤ b` and Hölder conjugate exponents. Let the orbits of `z` be strongly
measurable at time `a ≤ b`, those of each `v j` at time `j - 1`, and let all orbits obey essential
bounds `‖z ω x‖ ≤ C ‖x‖` and `‖v j ω x‖ ≤ C_j ‖x‖`. Then pairing `g b` with the transform of `f`
gives the integral of the transform of `g` with the pointwise adjoint coefficients `ℓ ↦ ℓ ∘ z`
and `ℓ ↦ ℓ ∘ v j`, paired with `f b`. -/
theorem integral_martingaleTransform_adjoint_pairing (hf : MartingaleOnCover f ℱ μ)
    (hg : MartingaleOnCover g ℱ μ) (hab : a ≤ b) (hfL : ∀ j ∈ Icc a b, MemLp (f j) p μ)
    (hgL : ∀ j ∈ Icc a b, MemLp (g j) q μ)
    (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j ∈ Ioc a b, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖) :
    ∫ ω, g b ω (martingaleTransform z v a f b ω) ∂μ =
      ∫ ω, martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b ω (f b ω) ∂μ := by
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab
  have hI {j} (hj : j ∈ Ioc a b) : j ∈ Icc a b := Ioc_subset_Icc_self hj
  obtain ⟨C, hC⟩ := hzC
  have hzμ : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ :=
    fun x ↦ ((hz x).mono (ℱ.le a)).aestronglyMeasurable
  have hvL : ∀ j ∈ Ioc a b, ∀ {u : Ω → E}, MemLp u p μ → MemLp (fun ω ↦ v j ω (u ω)) p μ :=
    fun j hj _ hu ↦ hu.clm_apply_of_forall
      (fun x ↦ ((hv j hj x).mono (ℱ.le _)).aestronglyMeasurable) (hvC j hj).choose_spec
  have hdf : ∀ j ∈ Ioc a b, MemLp (f j - f (j - 1)) p μ :=
    fun j hj ↦ (hfL j (hI hj)).sub (hfL _ (sub_one_mem_Icc_of_mem_Ioc hj))
  have hdg : ∀ j ∈ Ioc a b, MemLp (g j - g (j - 1)) q μ :=
    fun j hj ↦ (hgL j (hI hj)).sub (hgL _ (sub_one_mem_Icc_of_mem_Ioc hj))
  have i₁ : Integrable (fun ω ↦ g b ω (z ω (f a ω))) μ :=
    (hgL b hbI).integrable_apply ((hfL a (left_mem_Icc.2 hab)).clm_apply_of_forall hzμ hC)
  have i₂ : ∀ j ∈ Ioc a b, Integrable (fun ω ↦ g b ω (v j ω (f j ω - f (j - 1) ω))) μ :=
    fun j hj ↦ (hgL b hbI).integrable_apply (hvL j hj (hdf j hj))
  have i₃ : Integrable (fun ω ↦ g a ω (z ω (f b ω))) μ :=
    (hgL a (left_mem_Icc.2 hab)).integrable_apply ((hfL b hbI).clm_apply_of_forall hzμ hC)
  have i₄ : ∀ j ∈ Ioc a b, Integrable (fun ω ↦ (g j ω - g (j - 1) ω) (v j ω (f b ω))) μ :=
    fun j hj ↦ (hdg j hj).integrable_apply (hvL j hj (hfL b hbI))
  -- Expand both pairings into the initial term and the sum of the difference terms.
  simp only [martingaleTransform_apply, map_add, map_sum, _root_.add_apply, _root_.sum_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
  rw [integral_add i₁ (integrable_finsetSum _ i₂), integral_add i₃ (integrable_finsetSum _ i₄),
    integral_finsetSum _ i₂, integral_finsetSum _ i₄,
    integral_apply_clm_apply_start hf hg hab hz i₁ i₃]
  congr 1
  exact sum_congr rfl fun j hj ↦
    (integral_apply_clm_apply_sub_left hf hg (mem_Ioc.1 hj).2 (hv j hj) (hvL j hj (hdf j hj))
      (hgL j (hI hj)) (hgL _ (sub_one_mem_Icc_of_mem_Ioc hj)) (i₂ j hj)).trans
    (integral_apply_clm_apply_sub_right hf hg (mem_Ioc.1 hj).2 (hv j hj) (hvL j hj)
      (hdg j hj) (hfL j (hI hj)) (hfL _ (sub_one_mem_Icc_of_mem_Ioc hj)) (i₄ j hj)).symm

/-- **The adjoint pairing from the terminal values.** For a σ-finite starting level `a ≤ b`, the
adjoint pairing (`TauCeti.integral_martingaleTransform_adjoint_pairing`) only needs
`f b ∈ L^p` and `g b ∈ L^q`: the earlier levels of the window are their relative conditional
expectations. -/
theorem integral_martingaleTransform_adjoint_pairing_of_memLp [SigmaFinite (μ.trim (ℱ.le a))]
    (hf : MartingaleOnCover f ℱ μ)
    (hg : MartingaleOnCover g ℱ μ) (hab : a ≤ b) (hfb : MemLp (f b) p μ) (hgb : MemLp (g b) q μ)
    (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j ∈ Ioc a b, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖) :
    ∫ ω, g b ω (martingaleTransform z v a f b ω) ∂μ =
      ∫ ω, martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b ω (f b ω) ∂μ := by
  -- Every level of the window refines the σ-finite level `a`.
  have hσ {j : ℤ} (hj : j ∈ Icc a b) : SigmaFinite (μ.trim (ℱ.le j)) :=
    sigmaFiniteTrim_mono (ℱ.le j) (ℱ.mono (mem_Icc.1 hj).1)
  refine integral_martingaleTransform_adjoint_pairing (p := p) (q := q) hf hg hab
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    hz hzC hv hvC
  · have := hσ hj
    exact hf.memLp_of_le (mem_Icc.1 hj).2 (ENNReal.HolderConjugate.one_le p q) hfb
  · have := hσ hj
    exact hg.memLp_of_le (mem_Icc.1 hj).2 (ENNReal.HolderConjugate.one_le q p) hgb

end Pairing

end TauCeti
