/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
import TauCeti.Data.Int.Interval
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Apply
import TauCeti.Probability.Martingale.OnCover.OperatorField

/-!
# The adjoint pairing of operator-valued martingale transforms

Let `f` be a martingale with values in a Banach space `E` and `g` a martingale with values in the
dual of `Y`, both on a cover of a filtration, and let `a ≤ b`. Let the orbits of the real-linear
coefficient `z` be strongly measurable at time `a` and those of each `v j` at time `j - 1`, with
essential bounds `‖z ω x‖ ≤ C ‖x‖` and `‖v j ω x‖ ≤ C_j ‖x‖` tested on each vector separately for
the coefficients used in the window `a < j ≤ b`. If `f j ∈ L^p` and `g j ∈ L^q` on the window
`a ≤ j ≤ b`, for Hölder conjugate exponents `1 ≤ p, q ≤ ∞` including both endpoint pairs, then

  `∫ ⟪g b, T_b f⟫ = ∫ ⟪T*_b g, f b⟫`

(`TauCeti.integral_martingaleTransform_adjoint_pairing`), where `T` is the martingale transform
`TauCeti.martingaleTransform` and `T*` is the transform of `g` with the pointwise adjoint
coefficients `ℓ ↦ ℓ ∘ z` and `ℓ ↦ ℓ ∘ v j`. These adjoint fields need not be predictable for the
dual norm. When the level `a` is σ-finite, membership `f b ∈ L^p` and `g b ∈ L^q` at the terminal
time suffices (`TauCeti.integral_martingaleTransform_adjoint_pairing_of_memLp`), and two martingales
that are constant outside possibly different windows pair after padding both transforms to a
common window (`TauCeti.integral_martingaleTransform_adjoint_pairing_of_finite`). The proof pairs
each term with the other martingale through operator fields measurable at an earlier time and uses
that martingale differences are orthogonal to such fields.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5.a (the dual transform and Proposition 3.5.5).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y}
  {a b : ℤ} {f : ℤ → Ω → E} [CompleteSpace E] {ℱ : Filtration ℤ m} {g : ℤ → Ω → StrongDual ℝ Y}
  {p q : ℝ≥0∞} [p.HolderConjugate q]

omit [CompleteSpace E] in
/-- Pairing an adjoint transform with an `Lᵖ` function is integrable when its dual-valued
input levels lie in the conjugate `L^q` and the primal coefficients have essentially bounded,
almost everywhere strongly measurable evaluations. No measurability of the adjoint fields is
needed. -/
theorem _root_.MeasureTheory.MemLp.integrable_martingaleTransform_adjoint_apply
    {u : Ω → E} (hu : MemLp u p μ) {g : ℤ → Ω → StrongDual ℝ Y} (hga : MemLp (g a) q μ)
    (hg : ∀ j ∈ Ioc a b, MemLp (g j - g (j - 1)) q μ)
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    (hzC : ∃ K, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ K * ‖x‖)
    (hv : ∀ j ∈ Ioc a b, ∀ x, AEStronglyMeasurable (fun ω ↦ v j ω x) μ)
    (hvC : ∀ j ∈ Ioc a b, ∃ K, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ K * ‖x‖) :
    Integrable (fun ω ↦ martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
      (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b ω (u ω)) μ := by
  have h₀ := hga.integrable_apply (hu.clm_apply_of_forall hz hzC.choose_spec)
  have hj (j) (hj : j ∈ Ioc a b) :=
    (hg j hj).integrable_apply (hu.clm_apply_of_forall (hv j hj) (hvC j hj).choose_spec)
  convert h₀.add (integrable_finsetSum _ hj) using 1
  ext ω
  simp only [martingaleTransform_apply, _root_.add_apply, _root_.sum_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, Pi.add_apply, Pi.sub_apply]

/-! ### Scalar pairings with fields measurable at an earlier time -/

namespace MartingaleOnCover

variable {i j : ℤ}

/-- Pairing a dual-valued martingale with a vector field `u` measurable at an earlier time `i ≤ j`
gives the same integral at both times. -/
private theorem integral_apply_eq (hg : MartingaleOnCover g ℱ μ) (hij : i ≤ j) {u : Ω → Y}
    (hu : StronglyMeasurable[ℱ i] u) (hgu : Integrable (fun ω ↦ g j ω (u ω)) μ) :
    ∫ ω, g i ω (u ω) ∂μ = ∫ ω, g j ω (u ω) ∂μ := by
  simpa only [ContinuousLinearMap.apply_apply] using
    hg.integral_clm_apply_eq hij (V := fun ω ↦ ContinuousLinearMap.apply ℝ ℝ (u ω))
      (fun ℓ ↦ ℓ.continuous.comp_stronglyMeasurable hu)
      (by simpa only [ContinuousLinearMap.apply_apply] using hgu)

/-- The increments of a dual-valued martingale are orthogonal to vector fields `u` measurable at
the earlier time. -/
private theorem integral_sub_apply_eq_zero (hg : MartingaleOnCover g ℱ μ) (hij : i ≤ j)
    {u : Ω → Y} (hu : StronglyMeasurable[ℱ i] u)
    (hgu : Integrable (fun ω ↦ (g j ω - g i ω) (u ω)) μ) :
    ∫ ω, (g j ω - g i ω) (u ω) ∂μ = 0 := by
  simpa only [ContinuousLinearMap.apply_apply] using
    hg.integral_clm_apply_sub_eq_zero hij (V := fun ω ↦ ContinuousLinearMap.apply ℝ ℝ (u ω))
      (fun ℓ ↦ ℓ.continuous.comp_stronglyMeasurable hu)
      (by simpa only [ContinuousLinearMap.apply_apply] using hgu)

/-- Pairing a martingale with the composite `h ∘ w` of a dual field and an operator field, both
measurable at an earlier time `i ≤ j`, gives the same integral at both times. -/
private theorem integral_apply_clm_apply_eq (hf : MartingaleOnCover f ℱ μ) (hij : i ≤ j)
    {h : Ω → StrongDual ℝ Y} (hh : StronglyMeasurable[ℱ i] h) {w : Ω → E →L[ℝ] Y}
    (hw : ∀ x, StronglyMeasurable[ℱ i] fun ω ↦ w ω x)
    (hI : Integrable (fun ω ↦ h ω (w ω (f j ω))) μ) :
    ∫ ω, h ω (w ω (f i ω)) ∂μ = ∫ ω, h ω (w ω (f j ω)) ∂μ := by
  simpa only [ContinuousLinearMap.comp_apply] using
    hf.integral_clm_apply_eq hij (V := fun ω ↦ (h ω).comp (w ω))
      (fun x ↦ by simpa only [ContinuousLinearMap.comp_apply] using hh.clm_apply (hw x))
      (by simpa only [ContinuousLinearMap.comp_apply] using hI)

/-- The increments of a martingale are orthogonal to the composite `h ∘ w` of a dual field and an
operator field, both measurable at the earlier time. -/
private theorem integral_apply_clm_apply_sub_eq_zero (hf : MartingaleOnCover f ℱ μ)
    (hij : i ≤ j) {h : Ω → StrongDual ℝ Y} (hh : StronglyMeasurable[ℱ i] h)
    {w : Ω → E →L[ℝ] Y} (hw : ∀ x, StronglyMeasurable[ℱ i] fun ω ↦ w ω x)
    (hI : Integrable (fun ω ↦ h ω (w ω (f j ω - f i ω))) μ) :
    ∫ ω, h ω (w ω (f j ω - f i ω)) ∂μ = 0 := by
  simpa only [ContinuousLinearMap.comp_apply] using
    hf.integral_clm_apply_sub_eq_zero hij (V := fun ω ↦ (h ω).comp (w ω))
      (fun x ↦ by simpa only [ContinuousLinearMap.comp_apply] using hh.clm_apply (hw x))
      (by simpa only [ContinuousLinearMap.comp_apply] using hI)

end MartingaleOnCover

/-! ### The adjoint pairing -/

/-- The pairing of the initial terms: `∫ ⟪g b, z (f a)⟫ = ∫ ⟪g a, z (f b)⟫`. -/
private theorem integral_apply_clm_apply_start (hf : MartingaleOnCover f ℱ μ)
    (hg : MartingaleOnCover g ℱ μ) (hab : a ≤ b) (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (i₁ : Integrable (fun ω ↦ g b ω (z ω (f a ω))) μ)
    (i₂ : Integrable (fun ω ↦ g a ω (z ω (f b ω))) μ) :
    ∫ ω, g b ω (z ω (f a ω)) ∂μ = ∫ ω, g a ω (z ω (f b ω)) ∂μ := by
  -- Condition `g b` onto time `a` against `z (f a)`, then `f b` against `g a ∘ z`.
  calc ∫ ω, g b ω (z ω (f a ω)) ∂μ = ∫ ω, g a ω (z ω (f a ω)) ∂μ :=
        (hg.integral_apply_eq hab ((hf.stronglyAdapted a).clm_apply_of_forall hz) i₁).symm
    _ = ∫ ω, g a ω (z ω (f b ω)) ∂μ :=
        hf.integral_apply_clm_apply_eq hab (hg.stronglyAdapted a) hz i₂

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
  calc ∫ ω, g b ω (w ω (f j ω - f (j - 1) ω)) ∂μ
      = ∫ ω, g j ω (w ω (f j ω - f (j - 1) ω)) ∂μ := (hg.integral_apply_eq hjb hdfm i₁).symm
    _ = ∫ ω, (g j ω - g (j - 1) ω) (w ω (f j ω - f (j - 1) ω)) ∂μ := by
      simp only [_root_.sub_apply]
      rw [integral_sub i₂ i₃,
        hf.integral_apply_clm_apply_sub_eq_zero hj (hg.stronglyAdapted _) hw i₃, sub_zero]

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
  calc ∫ ω, (g j ω - g (j - 1) ω) (w ω (f b ω)) ∂μ
      = ∫ ω, (g j ω - g (j - 1) ω) (w ω (f j ω)) ∂μ :=
        (hf.integral_apply_clm_apply_eq hjb hdgm (fun x ↦ (hw x).mono (ℱ.mono hj)) i₁).symm
    _ = ∫ ω, (g j ω - g (j - 1) ω) (w ω (f j ω - f (j - 1) ω)) ∂μ := by
      simp only [map_sub]
      rw [integral_sub i₂ i₃, hg.integral_sub_apply_eq_zero hj
        ((hf.stronglyAdapted _).clm_apply_of_forall hw) i₃, sub_zero]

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

/-- **The adjoint pairing of finite tests on different windows.** Let `f` be constant up to time
`a` and from time `b` on, and `g` up to time `a'` and from time `b'` on, almost everywhere, with
`f b ∈ L^p` and `g b' ∈ L^q`. Let the level `min a a'` be σ-finite, let the orbits of `z` be
measurable at that level and those of each `v j` at time `j - 1` for `min a a' < j ≤ max b b'`,
all with essential bounds. Then `∫ ⟪g b', T_b f⟫ = ∫ ⟪T*_{b'} g, f b⟫`, where `T` starts at `a`
and `T*` at `a'`: both are padded to the common window `[min a a', max b b']`, on which
`TauCeti.integral_martingaleTransform_adjoint_pairing_of_memLp` applies. -/
theorem integral_martingaleTransform_adjoint_pairing_of_finite {a' b' : ℤ}
    [SigmaFinite (μ.trim (ℱ.le (min a a')))]
    (hz : ∀ x, StronglyMeasurable[ℱ (min a a')] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j ∈ Ioc (min a a') (max b b'), ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j ∈ Ioc (min a a') (max b b'), ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b) (ha : ∀ j ≤ a, f j =ᵐ[μ] f a)
    (hb : ∀ j, b ≤ j → f j =ᵐ[μ] f b) (hfb : MemLp (f b) p μ) (hg : MartingaleOnCover g ℱ μ)
    (ha' : ∀ j ≤ a', g j =ᵐ[μ] g a') (hb' : ∀ j, b' ≤ j → g j =ᵐ[μ] g b')
    (hgb : MemLp (g b') q μ) :
    ∫ ω, g b' ω (martingaleTransform z v a f b ω) ∂μ =
      ∫ ω, martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a' g b' ω (f b ω) ∂μ := by
  set c := min a a'
  set d := max b b'
  have hcd : c ≤ d := (min_le_left _ _).trans (hab.trans (le_max_left _ _))
  -- Pad both transforms to the window `[c, d]`.
  have hTf : martingaleTransform z v a f b =ᵐ[μ] martingaleTransform z v c f d :=
    (martingaleTransform_ae_eq_of_constant_after (le_max_left b b')
      fun j hj ↦ hb j (mem_Icc.1 hj).1).symm.trans
    (martingaleTransform_ae_eq_of_constant_before (min_le_left a a')
      fun j hj ↦ ha j (mem_Icc.1 hj).2).symm
  have hTg : martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
      (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a' g b' =ᵐ[μ]
      martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) c g d :=
    (martingaleTransform_ae_eq_of_constant_after (le_max_right b b')
      fun j hj ↦ hb' j (mem_Icc.1 hj).1).symm.trans
    (martingaleTransform_ae_eq_of_constant_before (min_le_right a a')
      fun j hj ↦ ha' j (mem_Icc.1 hj).2).symm
  have hfd := hb d (le_max_left b b')
  have hgd := hb' d (le_max_right b b')
  have hpair := integral_martingaleTransform_adjoint_pairing_of_memLp (p := p) (q := q) hf hg hcd
    (hfb.ae_eq hfd.symm) (hgb.ae_eq hgd.symm) hz hzC hv hvC
  calc ∫ ω, g b' ω (martingaleTransform z v a f b ω) ∂μ
      = ∫ ω, g d ω (martingaleTransform z v c f d ω) ∂μ :=
        integral_congr_ae (by filter_upwards [hTf, hgd] with ω h₁ h₂ using by rw [h₁, h₂])
    _ = _ := hpair
    _ = _ := integral_congr_ae (by filter_upwards [hTg, hfd] with ω h₁ h₂ using by rw [h₁, h₂])

end TauCeti
