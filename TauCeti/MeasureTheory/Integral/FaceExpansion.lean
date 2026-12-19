/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Face expansion of a function on a box

Let `D ∅` be a function on a box `[a, b]` in `ι → ℝ` and, for each set `A` of coordinates,
let `D A` be its mixed partial derivative in the coordinates of `A`. Applying the fundamental
theorem of calculus once in every coordinate writes the value of `D ∅` at a point `ξ` of the
box as a sum over `A` of the integral of `D A` over the face of the box through the lower
corner `a` spanned by the coordinates in `A`, cut off at `ξ`:
```text
D ∅ ξ = ∑ A, (∏ i ∈ A, (b i - a i)) •
  ∫ t ∈ [0, 1]^ι, 1{a i + (b i - a i) t i ≤ ξ i for i ∈ A} D A (face point of t).
```
The faces are parametrized by the unit cube, so the point `ξ` enters only through the
cut-off. For a symbol on a frequency cube this writes the localized symbol as an integral of
rectangular indicators weighted by its mixed derivatives, which is how mixed-derivative
(Mihlin) conditions are turned into multiplier bounds through rectangular projections.

The derivatives need only be measurable and bounded on the box. The fundamental theorem of
calculus is assumed along coordinate segments in the box, so the derivatives may jump across
coordinate hyperplanes.

## Main statements

* `TauCeti.eq_sum_smul_setIntegral_Icc_of_eq_add_intervalIntegral`: the face expansion, with
  the derivatives related by the fundamental theorem of calculus along coordinate segments.
* `TauCeti.eq_sum_smul_setIntegral_Icc_of_hasDerivAt`: the same expansion when each `D A` is
  continuous along coordinate segments in a coordinate `i ∉ A` and has derivative
  `D (insert i A)` there off a countable set.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.5, the representation of a symbol on a cube used for the
  multidimensional Mihlin multiplier theorem.
-/

public section

open MeasureTheory Set Function

namespace TauCeti

variable {E ι : Type*} [NormedAddCommGroup E] [DecidableEq ι]
  {a b ξ : ι → ℝ} {D : Finset ι → (ι → ℝ) → E}

/-- The point of the box `[a, b]` with coordinates `a i + (b i - a i) * t i` in `A`, the
lower corner `a i` in `S \ A`, and `ξ i` outside `S ∪ A`. -/
private noncomputable def facePoint (a b ξ : ι → ℝ) (S A : Finset ι) (t : ι → ℝ) : ι → ℝ :=
  A.piecewise (fun i ↦ a i + (b i - a i) * t i) (S.piecewise a ξ)

/-- The integrand of the face term for `A` once the coordinates in `S` have been expanded. -/
private noncomputable def faceIntegrand (D : Finset ι → (ι → ℝ) → E) (a b ξ : ι → ℝ)
    (S A : Finset ι) (t : ι → ℝ) : E :=
  if ∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i then D A (facePoint a b ξ S A t) else 0

private theorem facePoint_mem_Icc (hξ : ξ ∈ Icc a b) (S A : Finset ι) {t : ι → ℝ}
    (ht : t ∈ Icc 0 1) : facePoint a b ξ S A t ∈ Icc a b := by
  have key (i : ι) : a i ≤ facePoint a b ξ S A t i ∧ facePoint a b ξ S A t i ≤ b i := by
    have hab : a i ≤ b i := (hξ.1 i).trans (hξ.2 i)
    have h0 : 0 ≤ t i := ht.1 i
    have h1 : t i ≤ 1 := ht.2 i
    by_cases hA : i ∈ A
    · simp only [facePoint, Finset.piecewise_eq_of_mem _ _ _ hA]
      constructor <;> nlinarith
    · by_cases hS : i ∈ S
      · simp [facePoint, hA, hS, hab]
      · simpa [facePoint, hA, hS] using And.intro (hξ.1 i) (hξ.2 i)
  exact ⟨fun i ↦ (key i).1, fun i ↦ (key i).2⟩

private theorem measurable_facePoint (S A : Finset ι) : Measurable (facePoint a b ξ S A) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  by_cases hA : i ∈ A
  · simp only [facePoint, Finset.piecewise_eq_of_mem _ _ _ hA]
    fun_prop
  · simp only [facePoint, Finset.piecewise_eq_of_notMem _ _ _ hA]
    exact measurable_const

private theorem stronglyMeasurable_faceIntegrand (hD : ∀ A, StronglyMeasurable (D A))
    (S A : Finset ι) : StronglyMeasurable (faceIntegrand D a b ξ S A) := by
  have hset : {t : ι → ℝ | ∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i} =
      ⋂ i ∈ A, {t | a i + (b i - a i) * t i ≤ ξ i} := by
    ext
    simp
  refine StronglyMeasurable.ite ?_ ((hD A).comp_measurable (measurable_facePoint S A))
    stronglyMeasurable_const
  rw [hset]
  exact Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_le (by fun_prop) measurable_const

private theorem facePoint_insert_of_notMem {S A : Finset ι} {j : ι} (hjA : j ∉ A)
    (t : ι → ℝ) :
    facePoint a b ξ (insert j S) A t = update (facePoint a b ξ S A t) j (a j) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp [facePoint, hjA]
  · by_cases hA : i ∈ A <;> simp [facePoint, hA, hij, Finset.piecewise_insert]

private theorem facePoint_insert_insert_update {S A : Finset ι} {j : ι} (hjS : j ∉ S)
    (hjA : j ∉ A) (t : ι → ℝ) (s : ℝ) :
    facePoint a b ξ (insert j S) (insert j A) (update t j s) =
      update (facePoint a b ξ S A t) j (a j + (b j - a j) * s) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp [facePoint]
  · by_cases hA : i ∈ A <;> simp [facePoint, hA, hij, Finset.piecewise_insert]

/-- Along a new coordinate `j`, the cut-off for `insert j A` splits off the cut-off for `A`. -/
private theorem faceIntegrand_insert_insert_update {S A : Finset ι} {j : ι} (hjS : j ∉ S)
    (hjA : j ∉ A) (t : ι → ℝ) (s : ℝ) :
    faceIntegrand D a b ξ (insert j S) (insert j A) (update t j s) =
      if (∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i) ∧ a j + (b j - a j) * s ≤ ξ j then
        D (insert j A) (update (facePoint a b ξ S A t) j (a j + (b j - a j) * s)) else 0 := by
  have hcond : (∀ i ∈ insert j A, a i + (b i - a i) * update t j s i ≤ ξ i) ↔
      (∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i) ∧ a j + (b j - a j) * s ≤ ξ j := by
    rw [Finset.forall_mem_insert, update_self, and_comm]
    refine and_congr_left' (forall₂_congr fun i hi ↦ ?_)
    rw [update_of_ne (ne_of_mem_of_not_mem hi hjA)]
  simp only [faceIntegrand, facePoint_insert_insert_update hjS hjA, hcond]

section Fintype

variable [Fintype ι]

private theorem integrable_faceIntegrand (hξ : ξ ∈ Icc a b)
    (hD : ∀ A, StronglyMeasurable (D A)) (hbdd : ∀ A, ∃ M, ∀ x ∈ Icc a b, ‖D A x‖ ≤ M)
    (S A : Finset ι) :
    Integrable (faceIntegrand D a b ξ S A) (volume.restrict (Icc (0 : ι → ℝ) 1)) := by
  obtain ⟨M, hM⟩ := hbdd A
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ι → ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  refine Integrable.of_bound (stronglyMeasurable_faceIntegrand hD S A).aestronglyMeasurable
    (max M 0) ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_)
  unfold faceIntegrand
  split_ifs
  · exact (hM _ (facePoint_mem_Icc hξ S A ht)).trans (le_max_left _ _)
  · simp

variable [NormedSpace ℝ E]

/-- One coordinate step of the expansion: the fundamental theorem of calculus in the
coordinate `j` splits a face term into the term on the lower face `a j` and the term with
`j` added to the differentiated coordinates. The new integration variable is the coordinate
`j` of the unit cube, which the face term for `A` does not use. -/
private theorem integral_faceIntegrand_eq_add (hξ : ξ ∈ Icc a b)
    (hD : ∀ A, StronglyMeasurable (D A)) (hbdd : ∀ A, ∃ M, ∀ x ∈ Icc a b, ‖D A x‖ ≤ M)
    (hFTC : ∀ A i, i ∉ A → ∀ x ∈ Icc a b,
      D A x = D A (update x i (a i)) + ∫ y in a i..x i, D (insert i A) (update x i y))
    {S A : Finset ι} {j : ι} (hjS : j ∉ S) (hjA : j ∉ A) :
    ∫ t in Icc (0 : ι → ℝ) 1, faceIntegrand D a b ξ S A t =
      (∫ t in Icc (0 : ι → ℝ) 1, faceIntegrand D a b ξ (insert j S) A t) +
        (b j - a j) •
          ∫ t in Icc (0 : ι → ℝ) 1, faceIntegrand D a b ξ (insert j S) (insert j A) t := by
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  -- The unit cube carries the product of the uniform laws on `[0, 1]`, so the coordinate `j`
  -- can be refreshed by an independent uniform variable.
  have hμ : volume.restrict (Icc (0 : ι → ℝ) 1) = Measure.pi fun _ : ι ↦ ν := by
    rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    simp only [ν, Pi.zero_apply, Pi.one_apply]
  have hG := integrable_faceIntegrand hξ hD hbdd (insert j S) (insert j A)
  rw [hμ] at hG
  have hpt : ∀ᵐ t ∂volume.restrict (Icc (0 : ι → ℝ) 1),
      faceIntegrand D a b ξ S A t = faceIntegrand D a b ξ (insert j S) A t +
        (b j - a j) • ∫ s, faceIntegrand D a b ξ (insert j S) (insert j A) (update t j s) ∂ν := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [faceIntegrand_insert_insert_update hjS hjA]
    by_cases hA : ∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i
    · have hj : facePoint a b ξ S A t j = ξ j := by
        simp [facePoint, hjA, hjS]
      simp only [faceIntegrand, eq_true hA, true_and, ite_true]
      rw [hFTC A j hjA _ (facePoint_mem_Icc hξ S A ht), hj, facePoint_insert_of_notMem hjA,
        intervalIntegral.integral_eq_smul_setIntegral_Icc_ite _ (c := b j - a j) (hξ.1 j)
          (by linarith [hξ.2 j])]
    · simp [faceIntegrand, hA]
  have hint : Integrable (fun t ↦ (b j - a j) •
      ∫ s, faceIntegrand D a b ξ (insert j S) (insert j A) (update t j s) ∂ν)
      (volume.restrict (Icc (0 : ι → ℝ) 1)) := by
    rw [hμ]
    exact Integrable.smul (b j - a j) (integrable_comp_update_prod _ j hG).integral_prod_left
  rw [integral_congr_ae hpt, integral_add (integrable_faceIntegrand hξ hD hbdd _ _) hint,
    integral_smul, hμ, integral_integral_update_pi _ j hG]

variable [CompleteSpace E]

/-- The expansion after the coordinates in `S` have been processed. -/
private theorem eq_sum_powerset_integral_faceIntegrand (hξ : ξ ∈ Icc a b)
    (hD : ∀ A, StronglyMeasurable (D A)) (hbdd : ∀ A, ∃ M, ∀ x ∈ Icc a b, ‖D A x‖ ≤ M)
    (hFTC : ∀ A i, i ∉ A → ∀ x ∈ Icc a b,
      D A x = D A (update x i (a i)) + ∫ y in a i..x i, D (insert i A) (update x i y))
    (S : Finset ι) :
    D ∅ ξ = ∑ A ∈ S.powerset, (∏ i ∈ A, (b i - a i)) •
      ∫ t in Icc (0 : ι → ℝ) 1, faceIntegrand D a b ξ S A t := by
  induction S using Finset.induction_on with
  | empty => simp [faceIntegrand, facePoint, measureReal_def, Real.volume_Icc_pi]
  | insert j S hjS ih =>
    rw [Finset.sum_powerset_insert hjS, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hjA : j ∉ A := fun h ↦ hjS (Finset.mem_powerset.1 hA h)
    rw [integral_faceIntegrand_eq_add hξ hD hbdd hFTC hjS hjA, smul_add,
      Finset.prod_insert hjA, smul_smul, mul_comm (b j - a j)]

/-- **Face expansion of a function on a box.** Let `ξ` lie in the box `[a, b]` of `ι → ℝ`,
and let `D A` play the role of the mixed partial derivative of `D ∅` in the coordinates of
`A`: in each coordinate `i ∉ A`, `D A` is its value on the lower face `x i = a i` plus the
integral of `D (insert i A)` along the `i`-th coordinate (`hFTC`). Then `D ∅ ξ` is the sum
over all coordinate sets `A` of the integrals of `D A` over the face of the box through the
lower corner `a` spanned by the coordinates in `A`, cut off at `ξ`.

Each face is parametrized by the unit cube: its points have the coordinates
`a i + (b i - a i) * t i` for `i ∈ A` and `a i` otherwise, the coordinates of `t` outside `A`
are integrated out, and `ξ` enters only through the cut-off `a i + (b i - a i) * t i ≤ ξ i`
for `i ∈ A`. The derivatives need only be measurable and bounded on the box, and `hFTC` is
only assumed along coordinate segments in the box, so they may jump across coordinate
hyperplanes. -/
theorem eq_sum_smul_setIntegral_Icc_of_eq_add_intervalIntegral (hξ : ξ ∈ Icc a b)
    (hD : ∀ A, StronglyMeasurable (D A)) (hbdd : ∀ A, ∃ M, ∀ x ∈ Icc a b, ‖D A x‖ ≤ M)
    (hFTC : ∀ A i, i ∉ A → ∀ x ∈ Icc a b,
      D A x = D A (update x i (a i)) + ∫ y in a i..x i, D (insert i A) (update x i y)) :
    D ∅ ξ = ∑ A : Finset ι, (∏ i ∈ A, (b i - a i)) • ∫ t in Icc (0 : ι → ℝ) 1,
      if ∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i then
        D A (A.piecewise (fun i ↦ a i + (b i - a i) * t i) a) else 0 := by
  rw [eq_sum_powerset_integral_faceIntegrand hξ hD hbdd hFTC Finset.univ, Finset.powerset_univ]
  simp only [faceIntegrand, facePoint, Finset.piecewise_univ]

/-- **Face expansion of a piecewise differentiable function on a box.** The form of
`TauCeti.eq_sum_smul_setIntegral_Icc_of_eq_add_intervalIntegral` in which, along every
coordinate segment of the box in a coordinate `i ∉ A`, `D A` is continuous and has derivative
`D (insert i A)` off a countable set of points, which may depend on the segment. -/
theorem eq_sum_smul_setIntegral_Icc_of_hasDerivAt (hξ : ξ ∈ Icc a b)
    (hD : ∀ A, StronglyMeasurable (D A)) (hbdd : ∀ A, ∃ M, ∀ x ∈ Icc a b, ‖D A x‖ ≤ M)
    (hcont : ∀ A i, i ∉ A → ∀ x ∈ Icc a b,
      ContinuousOn (fun y ↦ D A (update x i y)) (Icc (a i) (b i)))
    (hderiv : ∀ A i, i ∉ A → ∀ x ∈ Icc a b, ∃ s : Set ℝ, s.Countable ∧
      ∀ y ∈ Ioo (a i) (b i) \ s,
        HasDerivAt (fun y ↦ D A (update x i y)) (D (insert i A) (update x i y)) y) :
    D ∅ ξ = ∑ A : Finset ι, (∏ i ∈ A, (b i - a i)) • ∫ t in Icc (0 : ι → ℝ) 1,
      if ∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i then
        D A (A.piecewise (fun i ↦ a i + (b i - a i) * t i) a) else 0 := by
  refine eq_sum_smul_setIntegral_Icc_of_eq_add_intervalIntegral hξ hD hbdd
    fun A i hi x hx ↦ ?_
  obtain ⟨s, hs, hds⟩ := hderiv A i hi x hx
  obtain ⟨M, hM⟩ := hbdd (insert i A)
  have hxi : x i ∈ Icc (a i) (b i) := ⟨hx.1 i, hx.2 i⟩
  have hsub : Icc (a i) (x i) ⊆ Icc (a i) (b i) := Icc_subset_Icc_right hxi.2
  have hupd {y : ℝ} (hy : y ∈ Icc (a i) (b i)) : update x i y ∈ Icc a b := by
    rw [← pi_univ_Icc] at hx ⊢
    exact (update_mem_pi_iff_of_mem hx).2 fun _ ↦ hy
  have hint : IntervalIntegrable (fun y ↦ D (insert i A) (update x i y)) volume (a i) (x i) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxi.1).2 <|
      IntegrableOn.of_bound measure_Icc_lt_top
        ((hD _).comp_measurable (measurable_update x)).aestronglyMeasurable M
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ hM _ (hupd (hsub hy)))
  rw [integral_eq_of_hasDerivAt_off_countable_of_le _ _ hxi.1 hs ((hcont A i hi x hx).mono hsub)
    (fun y hy ↦ hds y ⟨Ioo_subset_Ioo_right hxi.2 hy.1, hy.2⟩) hint, update_eq_self,
    add_sub_cancel]

end Fintype

end TauCeti
