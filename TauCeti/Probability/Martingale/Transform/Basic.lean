/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField

/-!
# Martingale transforms with operator-valued coefficients

For a process `f : ℤ → Ω → E` and operator fields `z : Ω → E →L[ℝ] Y` and
`v : ℤ → Ω → E →L[ℝ] Y`, the transform of `f` started at time `a` is

  `T_n f = z (f a) + ∑_{a < j ≤ n} v j (f j - f (j - 1))`

(`TauCeti.martingaleTransform`). Before time `a` it is `z (f a)`. The coefficient `z` acts on the
initial value and each `v j` on the `j`-th martingale difference. In applications `z` is measurable
at time `a`, or at the tail σ-algebra, and `v` is predictable: the orbits `ω ↦ v j ω x` are strongly
measurable at time `j - 1`. Only the orbits are assumed measurable, never the operator-valued maps
themselves, and the essential bounds `‖v j ω x‖ ≤ C ‖x‖` may have an exceptional null set
depending on `x`. Complex-linear coefficients are covered by restriction of scalars.

The transform is linear in the process and local: it commutes with indicators of sets. Starting
earlier while the process is flat, or continuing after it has become flat, leaves it unchanged,
so a finite window of differences determines a single terminal value.

The main result is the adjoint pairing
(`TauCeti.integral_apply_martingaleTransform_eq_integral_martingaleTransform_apply`). Let `f` be an
`E`-valued martingale and `g` a martingale with values in the dual of `Y`, both on a cover of a
filtration with σ-finite levels, with `f b ∈ L^p` and `g b ∈ L^q` for Hölder conjugate exponents
`1 ≤ p, q ≤ ∞`, including both endpoint pairs. Then

  `∫ ⟪g b, T_b f⟫ = ∫ ⟪T*_b g, f b⟫`,

where `T*` is the transform of `g` with the pointwise adjoint coefficients `ℓ ↦ ℓ ∘ z` and
`ℓ ↦ ℓ ∘ v j`. These adjoint fields need not be predictable for the dual norm. The proof pairs each
term with the other martingale through operator fields measurable at an earlier time and uses
that martingale differences are orthogonal to such fields.

## Main definitions and results

* `TauCeti.martingaleTransform`: the transform started at `a`, evaluated at time `n`.
* `TauCeti.stronglyMeasurable_martingaleTransform`, `TauCeti.memLp_martingaleTransform`:
  measurability at time `n` and membership in `Lᵖ`.
* `TauCeti.martingaleTransform_eq_of_flat_before`, `TauCeti.martingaleTransform_eq_of_flat_after`:
  padding by zero differences does not change the transform.
* `TauCeti.integral_apply_martingaleTransform_eq_integral_martingaleTransform_apply`: the adjoint
  pairing.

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
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {a b n : ℤ} {f g : ℤ → Ω → E}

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
/-- One more step of the transform adds the next coefficient applied to the next difference. -/
theorem martingaleTransform_add_one (h : a ≤ n) (f : ℤ → Ω → E) (ω : Ω) :
    martingaleTransform z v a f (n + 1) ω =
      martingaleTransform z v a f n ω + v (n + 1) ω (f (n + 1) ω - f n ω) := by
  rw [martingaleTransform_apply, martingaleTransform_apply, ← insert_Ioc_right_eq_Ioc_add_one h,
    sum_insert (by simp), add_sub_cancel_right, add_comm (v _ _ _), add_assoc]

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
theorem martingaleTransform_smul (c : ℝ) (f : ℤ → Ω → E) (n : ℤ) :
    martingaleTransform z v a (c • f) n = c • martingaleTransform z v a f n := by
  ext ω
  simp only [martingaleTransform_apply, Pi.smul_apply, ← smul_sub, map_smul, smul_add, smul_sum]

@[simp]
theorem martingaleTransform_neg (f : ℤ → Ω → E) (n : ℤ) :
    martingaleTransform z v a (-f) n = -martingaleTransform z v a f n := by
  simpa using martingaleTransform_smul z v a (-1) f n

@[simp]
theorem martingaleTransform_sub (f g : ℤ → Ω → E) (n : ℤ) :
    martingaleTransform z v a (f - g) n =
      martingaleTransform z v a f n - martingaleTransform z v a g n := by
  simp [sub_eq_add_neg]

/-- **Locality.** Restricting the process to a set restricts its transform to that set. -/
theorem martingaleTransform_indicator (s : Set Ω) (f : ℤ → Ω → E) (n : ℤ) :
    martingaleTransform z v a (fun j ↦ s.indicator (f j)) n =
      s.indicator (martingaleTransform z v a f n) := by
  ext ω
  by_cases hω : ω ∈ s <;> simp [martingaleTransform_apply, hω]

end Linear

/-- **Padding before the start.** If the process is constant on the times from `b` to `a`, the
transforms started at `b` and at `a` agree. -/
theorem martingaleTransform_eq_of_flat_before {ω : Ω} (hba : b ≤ a)
    (hf : ∀ j ∈ Icc b a, f j ω = f a ω) :
    martingaleTransform z v b f n ω = martingaleTransform z v a f n ω := by
  have hzero : ∀ j ∈ Ioc b a, v j ω (f j ω - f (j - 1) ω) = 0 := fun j hj ↦ by
    have := mem_Ioc.1 hj
    rw [hf j (mem_Icc.2 ⟨this.1.le, this.2⟩), hf (j - 1) (mem_Icc.2 ⟨by omega, by omega⟩),
      sub_self, map_zero]
  rcases le_total n a with hna | han
  · rw [martingaleTransform_apply, martingaleTransform_of_le _ _ hna, hf b (by simp [hba]),
      sum_eq_zero fun j hj ↦ hzero j (Ioc_subset_Ioc_right hna hj), add_zero]
  · rw [martingaleTransform_apply, martingaleTransform_apply, ← Ioc_union_Ioc_eq_Ioc hba han,
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl), sum_eq_zero hzero, zero_add,
      hf b (by simp [hba])]

/-- **Padding after the end.** If the process is constant on the times from `b` to `n`, the
transform at time `n` equals the transform at time `b`. -/
theorem martingaleTransform_eq_of_flat_after {ω : Ω} (hbn : b ≤ n)
    (hf : ∀ j ∈ Icc b n, f j ω = f b ω) :
    martingaleTransform z v a f n ω = martingaleTransform z v a f b ω := by
  have hzero : ∀ j ∈ Ioc b n, v j ω (f j ω - f (j - 1) ω) = 0 := fun j hj ↦ by
    have := mem_Ioc.1 hj
    rw [hf j (mem_Icc.2 ⟨this.1.le, this.2⟩), hf (j - 1) (mem_Icc.2 ⟨by omega, by omega⟩),
      sub_self, map_zero]
  rcases le_total n a with hna | -
  · rw [martingaleTransform_of_le _ _ hna, martingaleTransform_of_le _ _ (hbn.trans hna)]
  rw [martingaleTransform_apply, martingaleTransform_apply]
  congr 1
  rcases le_total b a with hba | hab
  · rw [Ioc_eq_empty_of_le hba, sum_empty]
    exact sum_eq_zero fun j hj ↦ hzero j (Ioc_subset_Ioc_left hba hj)
  · rw [← Ioc_union_Ioc_eq_Ioc hab hbn, sum_union (Ioc_disjoint_Ioc_of_le le_rfl), add_eq_left]
    exact sum_eq_zero hzero

/-- The transform at a time `n` after its start is strongly measurable at time `n` when the process
is strongly adapted, the orbits of `z` are strongly measurable at the starting time and those of
each `v j` at time `j`. -/
theorem stronglyMeasurable_martingaleTransform {ℱ : Filtration ℤ m} (hf : StronglyAdapted ℱ f)
    (han : a ≤ n) (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hv : ∀ j ∈ Ioc a n, ∀ x, StronglyMeasurable[ℱ j] fun ω ↦ v j ω x) :
    StronglyMeasurable[ℱ n] (martingaleTransform z v a f n) := by
  refine (((hf a).clm_apply_of_forall hz).mono (ℱ.mono han)).add
    (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_)
  have hj := mem_Ioc.1 hj
  exact ((hf j).sub ((hf (j - 1)).mono (ℱ.mono (by omega)))).clm_apply_of_forall
    (fun x ↦ hv j (mem_Ioc.2 hj) x) |>.mono (ℱ.mono hj.2)

/-- The transform of a process in `Lᵖ` is in `Lᵖ` when the coefficients have almost everywhere
strongly measurable orbits with essential bounds, tested on each vector separately. -/
theorem memLp_martingaleTransform {p : ℝ≥0∞} (hfa : MemLp (f a) p μ)
    (hf : ∀ j ∈ Ioc a n, MemLp (f j) p μ) (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j ∈ Ioc a n, ∀ x, AEStronglyMeasurable (fun ω ↦ v j ω x) μ)
    (hvC : ∀ j ∈ Ioc a n, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖) :
    MemLp (martingaleTransform z v a f n) p μ := by
  have hf' : ∀ j ∈ Ioc a n, MemLp (f (j - 1)) p μ := fun j hj ↦ by
    rcases eq_or_lt_of_le (Int.le_sub_one_of_lt (mem_Ioc.1 hj).1) with h | h
    · rwa [← h]
    · exact hf _ (mem_Ioc.2 ⟨h, by linarith [(mem_Ioc.1 hj).2]⟩)
  obtain ⟨C, hC⟩ := hzC
  refine (hfa.clm_apply_of_forall hz hC).add (memLp_finsetSum _ fun j hj ↦ ?_)
  obtain ⟨Cj, hCj⟩ := hvC j hj
  exact ((hf j hj).sub (hf' j hj)).clm_apply_of_forall (hv j hj) hCj

section Pairing

/-! ### The adjoint pairing -/

variable [CompleteSpace E] {ℱ : Filtration ℤ m} {g : ℤ → Ω → StrongDual ℝ Y}
  {p q : ℝ≥0∞} [p.HolderConjugate q]

omit [CompleteSpace E] in
/-- Hölder's inequality for the pairing of an `L^q` dual-valued function with an `L^p` function. -/
private theorem integrable_apply_of_memLp {h : Ω → StrongDual ℝ Y} {y : Ω → Y}
    (hh : MemLp h q μ) (hy : MemLp y p μ) : Integrable (fun ω ↦ h ω (y ω)) μ :=
  memLp_one_iff_integrable.1 <| by
    simpa using (ContinuousLinearMap.id ℝ (StrongDual ℝ Y)).memLp_of_bilin 1 hh hy

omit [CompleteSpace E] in
/-- A strongly measurable dual-valued function paired with a strongly measurable function. -/
private theorem stronglyMeasurable_apply {m' : MeasurableSpace Ω} {h : Ω → StrongDual ℝ Y}
    {y : Ω → Y} (hh : StronglyMeasurable[m'] h) (hy : StronglyMeasurable[m'] y) :
    StronglyMeasurable[m'] fun ω ↦ h ω (y ω) :=
  hy.clm_apply_of_forall (StronglyMeasurable.apply_continuousLinearMap hh)

/-- The pairing of the initial terms: `∫ ⟪g b, z (f a)⟫ = ∫ ⟪g a, z (f b)⟫`. -/
private theorem integral_apply_clm_apply_start (hf : MartingaleOnCover f ℱ μ)
    (hg : MartingaleOnCover g ℱ μ) (hab : a ≤ b) (hfL : ∀ j ≤ b, MemLp (f j) p μ)
    (hgL : ∀ j ≤ b, MemLp (g j) q μ) (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    {C : ℝ} (hzC : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖) :
    ∫ ω, g b ω (z ω (f a ω)) ∂μ = ∫ ω, g a ω (z ω (f b ω)) ∂μ := by
  have hzμ : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ :=
    fun x ↦ ((hz x).mono (ℱ.le a)).aestronglyMeasurable
  have i₁ : Integrable (fun ω ↦ g b ω (z ω (f a ω))) μ :=
    integrable_apply_of_memLp (hgL b le_rfl) ((hfL a hab).clm_apply_of_forall hzμ hzC)
  have i₂ : Integrable (fun ω ↦ g a ω (z ω (f b ω))) μ :=
    integrable_apply_of_memLp (hgL a hab) ((hfL b le_rfl).clm_apply_of_forall hzμ hzC)
  -- Condition `g b` onto time `a` against `z (f a)`, then `f b` against `g a ∘ z`.
  have h₁ := hg.integral_clm_apply_eq hab (V := fun ω ↦ ContinuousLinearMap.apply ℝ ℝ (z ω (f a ω)))
    (fun ℓ ↦ ℓ.continuous.comp_stronglyMeasurable
      ((hf.stronglyAdapted a).clm_apply_of_forall hz))
    (by simpa only [ContinuousLinearMap.apply_apply] using i₁)
  have h₂ := hf.integral_clm_apply_eq hab (V := fun ω ↦ (g a ω).comp (z ω))
    (fun x ↦ by
      simpa only [ContinuousLinearMap.comp_apply] using
        stronglyMeasurable_apply (hg.stronglyAdapted a) (hz x))
    (by simpa only [ContinuousLinearMap.comp_apply] using i₂)
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] at h₁ h₂
  rw [← h₁, ← h₂]

/-- The `j`-th term of the transform paired with `g b`, for a predictable field `w`:
`∫ ⟪g b, w (f j - f (j - 1))⟫ = ∫ ⟪g j - g (j - 1), w (f j - f (j - 1))⟫`. -/
private theorem integral_apply_clm_apply_sub_left (hf : MartingaleOnCover f ℱ μ)
    (hg : MartingaleOnCover g ℱ μ) {j : ℤ} (hjb : j ≤ b) (hfL : ∀ i ≤ b, MemLp (f i) p μ)
    (hgL : ∀ i ≤ b, MemLp (g i) q μ) {w : Ω → E →L[ℝ] Y}
    (hw : ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ w ω x) {C : ℝ}
    (hwC : ∀ x, ∀ᵐ ω ∂μ, ‖w ω x‖ ≤ C * ‖x‖) :
    ∫ ω, g b ω (w ω (f j ω - f (j - 1) ω)) ∂μ =
      ∫ ω, (g j ω - g (j - 1) ω) (w ω (f j ω - f (j - 1) ω)) ∂μ := by
  have hj : j - 1 ≤ j := by omega
  have hdf := ((hfL j hjb).sub (hfL (j - 1) (hj.trans hjb))).clm_apply_of_forall
    (fun x ↦ ((hw x).mono (ℱ.le _)).aestronglyMeasurable) hwC
  have hdfm : StronglyMeasurable[ℱ j] fun ω ↦ w ω (f j ω - f (j - 1) ω) :=
    ((hf.stronglyAdapted j).sub ((hf.stronglyAdapted _).mono (ℱ.mono hj))).clm_apply_of_forall
      fun x ↦ (hw x).mono (ℱ.mono hj)
  have i₁ : Integrable (fun ω ↦ g b ω (w ω (f j ω - f (j - 1) ω))) μ :=
    integrable_apply_of_memLp (hgL b le_rfl) hdf
  have i₂ : Integrable (fun ω ↦ g j ω (w ω (f j ω - f (j - 1) ω))) μ :=
    integrable_apply_of_memLp (hgL j hjb) hdf
  have i₃ : Integrable (fun ω ↦ g (j - 1) ω (w ω (f j ω - f (j - 1) ω))) μ :=
    integrable_apply_of_memLp (hgL _ (hj.trans hjb)) hdf
  -- Condition `g b` onto time `j`; the term with `g (j - 1)` vanishes since `w` is predictable.
  have h₁ := hg.integral_clm_apply_eq hjb
    (V := fun ω ↦ ContinuousLinearMap.apply ℝ ℝ (w ω (f j ω - f (j - 1) ω)))
    (fun ℓ ↦ ℓ.continuous.comp_stronglyMeasurable hdfm)
    (by simpa only [ContinuousLinearMap.apply_apply] using i₁)
  have h₂ := hf.integral_clm_apply_sub_eq_zero hj (V := fun ω ↦ (g (j - 1) ω).comp (w ω))
    (fun x ↦ by
      simpa only [ContinuousLinearMap.comp_apply] using
        stronglyMeasurable_apply (hg.stronglyAdapted (j - 1)) (hw x))
    (by simpa only [ContinuousLinearMap.comp_apply] using i₃)
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] at h₁ h₂
  rw [← h₁, ← sub_zero (∫ ω, g j ω _ ∂μ), ← h₂, ← integral_sub i₂ i₃]
  simp only [_root_.sub_apply]

/-- The `j`-th term of the adjoint transform paired with `f b`, for a predictable field `w`:
`∫ ⟪g j - g (j - 1), w (f b)⟫ = ∫ ⟪g j - g (j - 1), w (f j - f (j - 1))⟫`. -/
private theorem integral_apply_clm_apply_sub_right (hf : MartingaleOnCover f ℱ μ)
    (hg : MartingaleOnCover g ℱ μ) {j : ℤ} (hjb : j ≤ b) (hfL : ∀ i ≤ b, MemLp (f i) p μ)
    (hgL : ∀ i ≤ b, MemLp (g i) q μ) {w : Ω → E →L[ℝ] Y}
    (hw : ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ w ω x) {C : ℝ}
    (hwC : ∀ x, ∀ᵐ ω ∂μ, ‖w ω x‖ ≤ C * ‖x‖) :
    ∫ ω, (g j ω - g (j - 1) ω) (w ω (f b ω)) ∂μ =
      ∫ ω, (g j ω - g (j - 1) ω) (w ω (f j ω - f (j - 1) ω)) ∂μ := by
  have hj : j - 1 ≤ j := by omega
  have i₄ {i : ℤ} (hi : i ≤ b) : Integrable (fun ω ↦ (g j ω - g (j - 1) ω) (w ω (f i ω))) μ :=
    integrable_apply_of_memLp ((hgL j hjb).sub (hgL (j - 1) (hj.trans hjb)))
      ((hfL i hi).clm_apply_of_forall (fun x ↦ ((hw x).mono (ℱ.le _)).aestronglyMeasurable) hwC)
  have hdgm : StronglyMeasurable[ℱ j] fun ω ↦ g j ω - g (j - 1) ω :=
    (hg.stronglyAdapted j).sub ((hg.stronglyAdapted _).mono (ℱ.mono hj))
  -- Condition `f b` onto time `j`; the term with `f (j - 1)` vanishes since `w` is predictable.
  have h₃ := hf.integral_clm_apply_eq hjb (V := fun ω ↦ (g j ω - g (j - 1) ω).comp (w ω))
    (fun x ↦ by
      simpa only [ContinuousLinearMap.comp_apply] using
        stronglyMeasurable_apply hdgm ((hw x).mono (ℱ.mono hj)))
    (by simpa only [ContinuousLinearMap.comp_apply] using i₄ le_rfl)
  have h₄ := hg.integral_clm_apply_sub_eq_zero hj
    (V := fun ω ↦ ContinuousLinearMap.apply ℝ ℝ (w ω (f (j - 1) ω)))
    (fun ℓ ↦ ℓ.continuous.comp_stronglyMeasurable
      ((hf.stronglyAdapted _).clm_apply_of_forall hw))
    (by simpa only [ContinuousLinearMap.apply_apply] using i₄ (hj.trans hjb))
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] at h₃ h₄
  rw [← h₃, ← sub_zero (∫ ω, (g j ω - g (j - 1) ω) (w ω (f j ω)) ∂μ), ← h₄,
    ← integral_sub (i₄ hjb) (i₄ (hj.trans hjb))]
  simp only [map_sub]

/-- **The adjoint pairing of a martingale transform.** Let `f` be an `E`-valued martingale and `g`
a martingale with values in the dual of `Y`, both on a cover of a filtration with σ-finite levels,
with `f b ∈ L^p` and `g b ∈ L^q` for Hölder conjugate exponents. Let the orbits of `z` be strongly
measurable at time `a ≤ b`, those of each `v j` at time `j - 1`, and let all orbits obey essential
bounds `‖z ω x‖ ≤ C ‖x‖` and `‖v j ω x‖ ≤ C_j ‖x‖`. Then pairing `g b` with the transform of `f`
gives the integral of the transform of `g` with the pointwise adjoint coefficients `ℓ ↦ ℓ ∘ z`
and `ℓ ↦ ℓ ∘ v j`, paired with `f b`. -/
theorem integral_apply_martingaleTransform_eq_integral_martingaleTransform_apply
    [SigmaFiniteFiltration μ ℱ] (hf : MartingaleOnCover f ℱ μ) (hg : MartingaleOnCover g ℱ μ)
    (hab : a ≤ b) (hfb : MemLp (f b) p μ) (hgb : MemLp (g b) q μ)
    (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j ∈ Ioc a b, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖) :
    ∫ ω, g b ω (martingaleTransform z v a f b ω) ∂μ =
      ∫ ω, martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b ω (f b ω) ∂μ := by
  have hfL : ∀ j ≤ b, MemLp (f j) p μ := fun j hj ↦
    hf.memLp_of_le hj (ENNReal.HolderConjugate.one_le p q) hfb
  have hgL : ∀ j ≤ b, MemLp (g j) q μ := fun j hj ↦
    hg.memLp_of_le hj (ENNReal.HolderConjugate.one_le q p) hgb
  obtain ⟨C, hC⟩ := hzC
  have hzμ : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ :=
    fun x ↦ ((hz x).mono (ℱ.le a)).aestronglyMeasurable
  have hvL : ∀ j ∈ Ioc a b, ∀ {u : Ω → E}, MemLp u p μ → MemLp (fun ω ↦ v j ω (u ω)) p μ :=
    fun j hj _ hu ↦ hu.clm_apply_of_forall
      (fun x ↦ ((hv j hj x).mono (ℱ.le _)).aestronglyMeasurable) (hvC j hj).choose_spec
  have hjb {j} (hj : j ∈ Ioc a b) : j ≤ b := (mem_Ioc.1 hj).2
  have hj1 {j} (hj : j ∈ Ioc a b) : j - 1 ≤ b := by linarith [(mem_Ioc.1 hj).2]
  have i₁ : Integrable (fun ω ↦ g b ω (z ω (f a ω))) μ :=
    integrable_apply_of_memLp hgb ((hfL a hab).clm_apply_of_forall hzμ hC)
  have i₂ : ∀ j ∈ Ioc a b, Integrable (fun ω ↦ g b ω (v j ω (f j ω - f (j - 1) ω))) μ :=
    fun j hj ↦ integrable_apply_of_memLp hgb (hvL j hj ((hfL j (hjb hj)).sub (hfL _ (hj1 hj))))
  have i₃ : Integrable (fun ω ↦ g a ω (z ω (f b ω))) μ :=
    integrable_apply_of_memLp (hgL a hab) (hfb.clm_apply_of_forall hzμ hC)
  have i₄ : ∀ j ∈ Ioc a b, Integrable (fun ω ↦ (g j ω - g (j - 1) ω) (v j ω (f b ω))) μ :=
    fun j hj ↦ integrable_apply_of_memLp ((hgL j (hjb hj)).sub (hgL _ (hj1 hj))) (hvL j hj hfb)
  -- Expand both pairings into the initial term and the sum of the difference terms.
  simp only [martingaleTransform_apply, map_add, map_sum, _root_.add_apply, _root_.sum_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
  rw [integral_add i₁ (integrable_finsetSum _ i₂), integral_add i₃ (integrable_finsetSum _ i₄),
    integral_finsetSum _ i₂, integral_finsetSum _ i₄,
    integral_apply_clm_apply_start hf hg hab hfL hgL hz hC]
  congr 1
  exact sum_congr rfl fun j hj ↦
    (integral_apply_clm_apply_sub_left hf hg (hjb hj) hfL hgL (hv j hj)
      (hvC j hj).choose_spec).trans
    (integral_apply_clm_apply_sub_right hf hg (hjb hj) hfL hgL (hv j hj)
      (hvC j hj).choose_spec).symm

end Pairing

end TauCeti
