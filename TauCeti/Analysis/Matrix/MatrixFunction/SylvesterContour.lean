/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Matrix
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Cycle
import TauCeti.Topology.Instances.Matrix

/-!
# The contour solution of the Sylvester equation

Let `A` and `B` be complex square matrices of sizes `m` and `n`, and suppose that a circle
separates their spectra: the spectrum of `A` lies inside, that of `B` outside the closed disc. Then
the solution of the Sylvester equation `A X - X B = C` is the contour integral

`X = (2πi)⁻¹ ∮ (z I - A)⁻¹ C (z I - B)⁻¹ dz`

over the circle, taken entry by entry (`Matrix.sylvesterMap_circleIntegral`). The spectra are
disjoint, so it is the only solution (`Matrix.sylvesterMap_eq_iff_eq_circleIntegral`).

Since `A (z I - A)⁻¹ = z (z I - A)⁻¹ - I`, and likewise for `B`, applying `X ↦ A X - X B` to the
integrand gives `(z I - A)⁻¹ C - C (z I - B)⁻¹`. The integral of the resolvent of `A` is `2πi I`,
the Cauchy integral formula for the constant function `1`, and that of the resolvent of `B` is
`0`, since it is holomorphic on the closed disc.

The orientation of the separation matters: for scalars `a`, `b` the integral is `c / (a - b)` for
`a` inside and `b` outside, but `-c / (a - b)` with the roles exchanged, and `0` when both points
are outside.

For disjoint spectra a separating circle need not exist: every disc containing both `-1`
and `1` also contains `0`. A cycle always exists. If its winding numbers are the constant
integers `j` and `k` on the respective spectra, the normalized integral solves the equation
with right hand side `(j - k) • C`. In particular, a common extra turn around both spectra
does not affect the solution. The circle formula is the case `j = 1` and `k = 0`.
The existence of a separating cycle applies to elements of two complex normed algebras
with summable geometric series.

## Main results

* `Matrix.sylvesterMap_circleIntegral`: the contour integral solves the Sylvester equation.
* `Matrix.sylvesterMap_eq_iff_eq_circleIntegral`: it is the only solution.
* `Matrix.sylvesterMap_cycleIntegral`: the formula with arbitrary constant winding numbers.
* `Matrix.sylvesterMap_eq_iff_eq_cycleIntegral`: the entrywise solution for a difference of one.
* `Matrix.exists_separating_cycle_of_disjoint_spectrum`: existence for all disjoint spectra.

## References

* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer, 2015: Lemma 15.4 and
  (15.4), p. 372, for `A X + X B = C` (here with `B` replaced by `-B`).
-/

public section

open Complex Metric
open scoped Real

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The Sylvester map sends `(z I - A)⁻¹ C (z I - B)⁻¹` to `(z I - A)⁻¹ C - C (z I - B)⁻¹`, for
`z` outside both spectra. -/
private theorem sylvesterMap_inv_mul_mul_inv (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (C : Matrix m n ℂ) {z : ℂ} (hA : z ∉ spectrum ℂ A) (hB : z ∉ spectrum ℂ B) :
    sylvesterMap A B ((z • (1 : Matrix m m ℂ) - A)⁻¹ * C * (z • (1 : Matrix n n ℂ) - B)⁻¹) =
      (z • (1 : Matrix m m ℂ) - A)⁻¹ * C - C * (z • (1 : Matrix n n ℂ) - B)⁻¹ := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det] at hA hB
  -- `A (z I - A)⁻¹ = z (z I - A)⁻¹ - I` and `(z I - B)⁻¹ B = z (z I - B)⁻¹ - I`.
  have hA' : A * (z • (1 : Matrix m m ℂ) - A)⁻¹ = z • (z • (1 : Matrix m m ℂ) - A)⁻¹ - 1 :=
    calc A * (z • (1 : Matrix m m ℂ) - A)⁻¹
        = z • (z • (1 : Matrix m m ℂ) - A)⁻¹ - (z • 1 - A) * (z • 1 - A)⁻¹ := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_sub_cancel]
      _ = z • (z • (1 : Matrix m m ℂ) - A)⁻¹ - 1 := by rw [mul_nonsing_inv _ hA]
  have hB' : (z • (1 : Matrix n n ℂ) - B)⁻¹ * B = z • (z • (1 : Matrix n n ℂ) - B)⁻¹ - 1 :=
    calc (z • (1 : Matrix n n ℂ) - B)⁻¹ * B
        = z • (z • (1 : Matrix n n ℂ) - B)⁻¹ - (z • 1 - B)⁻¹ * (z • 1 - B) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_sub_cancel]
      _ = z • (z • (1 : Matrix n n ℂ) - B)⁻¹ - 1 := by rw [nonsing_inv_mul _ hB]
  rw [sylvesterMap_apply, Matrix.mul_assoc (_ * C), hB', ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hA']
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  abel

section Cycle

open TauCeti.Contour
open scoped Matrix.Norms.L2Operator

/-- Moving the Sylvester map under the integral leaves a difference of resolvent integrals. -/
private theorem sylvesterMap_integral_resolvent_mul_mul_resolvent
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (C : Matrix m n ℂ)
    {Γ : Cycle} (hA : Γ.IsIn (resolventSet ℂ A)) (hB : Γ.IsIn (resolventSet ℂ B)) :
    sylvesterMap A B (Cycle.integral (fun z => resolvent A z * C * resolvent B z) Γ) =
      Cycle.integral (resolvent A) Γ * C - C * Cycle.integral (resolvent B) Γ := by
  have ha := Cycle.continuousOn_resolvent hA
  have hb := Cycle.continuousOn_resolvent hB
  have hac : ContinuousOn (fun z => resolvent A z * C) (Cycle.trace Γ) :=
    ha.matrix_mul continuousOn_const
  have hcb : ContinuousOn (fun z => C * resolvent B z) (Cycle.trace Γ) :=
    continuousOn_const.matrix_mul hb
  have hs := Cycle.integral_comp_comm_of_continuousOn (hac.matrix_mul hb)
    (sylvesterMap A B).toContinuousLinearMap
  have hr := Cycle.integral_comp_comm_of_continuousOn ha
    (mulRightLinearMap m ℂ C).toContinuousLinearMap
  have hl := Cycle.integral_comp_comm_of_continuousOn hb
    (mulLeftLinearMap n ℂ C).toContinuousLinearMap
  simp only [LinearMap.coe_toContinuousLinearMap', mulRightLinearMap_apply,
    mulLeftLinearMap_apply] at hs hr hl
  rw [← hs, ← hr, ← hl]
  rw [← Cycle.integral_sub hac hcb]
  refine Cycle.integral_congr fun z hz => ?_
  have ha' : z ∉ spectrum ℂ A := spectrum.notMem_iff.mpr (Cycle.isIn_iff.mp hA hz)
  have hb' : z ∉ spectrum ℂ B := spectrum.notMem_iff.mpr (Cycle.isIn_iff.mp hB hz)
  simpa only [resolvent, Algebra.algebraMap_eq_smul_one, nonsing_inv_eq_ringInverse] using
    sylvesterMap_inv_mul_mul_inv A B C ha' hb'

/-- **Sylvester equation on a general cycle.** If the winding numbers on the two spectra
are constant integers, the normalized integral solves the equation with right hand side
scaled by their difference. In particular, winding once around both spectra gives zero
after applying the Sylvester map. -/
theorem sylvesterMap_cycleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ) (C : Matrix m n ℂ)
    {Γ : Cycle} (hA : Γ.IsIn (resolventSet ℂ A)) (hB : Γ.IsIn (resolventSet ℂ B))
    {j k : ℤ} (hj : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ = j)
    (hk : ∀ z ∈ spectrum ℂ B, Cycle.windingNumber z Γ = k) :
    sylvesterMap A B ((2 * π * I)⁻¹ •
      Cycle.integral (fun z => resolvent A z * C * resolvent B z) Γ) = (j - k) • C := by
  rw [map_smul, sylvesterMap_integral_resolvent_mul_mul_resolvent A B C hA hB,
    Cycle.integral_resolvent_of_windingNumber_eq_int hA hj,
    Cycle.integral_resolvent_of_windingNumber_eq_int hB hk]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [← sub_smul, smul_comm _ (j - k), inv_smul_smul₀ two_pi_I_ne_zero]

/-- **Entrywise solution on a separating cycle.** The winding number on the spectrum of
`A` need only exceed the one on the spectrum of `B` by one. The usual choice is `k = 0`. -/
theorem sylvesterMap_eq_iff_eq_cycleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (C : Matrix m n ℂ) {Γ : Cycle} (hA : Γ.IsIn (resolventSet ℂ A))
    (hB : Γ.IsIn (resolventSet ℂ B)) {k : ℤ}
    (ha : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ = (k : ℂ) + 1)
    (hb : ∀ z ∈ spectrum ℂ B, Cycle.windingNumber z Γ = k) {X : Matrix m n ℂ} :
    sylvesterMap A B X = C ↔ X = (2 * π * I)⁻¹ • of fun i j =>
      Cycle.integral (fun z => (resolvent A z * C * resolvent B z) i j) Γ := by
  have hd : Disjoint (spectrum ℂ A) (spectrum ℂ B) := by
    refine Set.disjoint_left.mpr fun z h₁ h₂ => ?_
    simpa only [hb z h₂, left_eq_add, one_ne_zero] using ha z h₁
  have hu := ((bijective_sylvesterMap_iff A B).mpr hd).injective
  have hc : ContinuousOn (fun z => resolvent A z * C * resolvent B z) (Cycle.trace Γ) :=
    ((Cycle.continuousOn_resolvent hA).matrix_mul continuousOn_const).matrix_mul
      (Cycle.continuousOn_resolvent hB)
  have he : Cycle.integral (fun z => resolvent A z * C * resolvent B z) Γ =
      of fun i j => Cycle.integral (fun z => (resolvent A z * C * resolvent B z) i j) Γ := by
    ext i j
    simpa only [coe_entryContinuousLinearMap, of_apply] using
      (Cycle.integral_comp_comm_of_continuousOn hc (entryContinuousLinearMap ℂ ℂ i j)).symm
  have hs := sylvesterMap_cycleIntegral A B C hA hB (j := k + 1)
    (fun z hz => by rw [ha z hz, Int.cast_add, Int.cast_one]) hb
  rw [add_sub_cancel_left, one_smul] at hs
  rw [← he, ← hu.eq_iff (a := X), hs]

/-- **Existence of a separating cycle.** Disjoint spectra can always be separated by a
cycle with winding numbers one and zero, even if neither spectrum fits inside a disc
avoiding the other. -/
theorem exists_separating_cycle_of_disjoint_spectrum {E F : Type*}
    [NormedRing E] [NormedAlgebra ℂ E] [HasSummableGeomSeries E]
    [NormedRing F] [NormedAlgebra ℂ F] [HasSummableGeomSeries F] {A : E} {B : F}
    (h : Disjoint (spectrum ℂ A) (spectrum ℂ B)) :
    ∃ Γ : Cycle, Γ.IsIn (resolventSet ℂ A) ∧ Γ.IsIn (resolventSet ℂ B) ∧
      (∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ = 1) ∧
      ∀ z ∈ spectrum ℂ B, Cycle.windingNumber z Γ = 0 := by
  have hs : spectrum ℂ A ⊆ resolventSet ℂ B :=
    fun _ hz => spectrum.notMem_iff.mp (h.notMem_of_mem_left hz)
  obtain ⟨Γ, hi, hn, hw⟩ := (spectrum.isCompact (𝕜 := ℂ) A).exists_cycle_windingNumber_eq_one
    (isOpen_resolventSet ℂ B) hs
  exact ⟨Γ, hi.mono (fun _ hz => spectrum.notMem_iff.mp hz.2), hi.mono Set.sdiff_subset, hw,
    fun z hz => Cycle.isNullHomologous_iff.mp hn z hz⟩

/-- If the spectrum of `A` lies inside a circle and that of `B` outside the closed disc, the
entrywise contour integral is the unique solution of the Sylvester equation
`A X - X B = C`. -/
theorem sylvesterMap_eq_iff_eq_circleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (C : Matrix m n ℂ) {c : ℂ} {R : ℝ} (hA : spectrum ℂ A ⊆ ball c R)
    (hB : Disjoint (spectrum ℂ B) (closedBall c R)) {X : Matrix m n ℂ} :
    sylvesterMap A B X = C ↔ X = (2 * π * I)⁻¹ • of fun i j ↦ ∮ z in C(c, R),
      ((z • (1 : Matrix m m ℂ) - A)⁻¹ * C * (z • (1 : Matrix n n ℂ) - B)⁻¹) i j := by
  rcases isEmpty_or_nonempty m with hm | hm
  · exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  obtain ⟨μ, hμ⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
  have hR := pos_of_mem_ball (hA hμ)
  have ha : (circleCycle c R).IsIn (resolventSet ℂ A) := by
    rw [Cycle.isIn_circleCycle_iff hR.le]
    exact fun z hz ↦ spectrum.notMem_iff.mp fun h ↦
      (mem_ball.mp (hA h)).ne (mem_sphere.mp hz)
  have hb : (circleCycle c R).IsIn (resolventSet ℂ B) := by
    rw [Cycle.isIn_circleCycle_iff hR.le]
    exact fun z hz ↦ spectrum.notMem_iff.mp fun h ↦
      hB.notMem_of_mem_left h (sphere_subset_closedBall hz)
  have hw : ∀ z ∈ spectrum ℂ B, Cycle.windingNumber z (circleCycle c R) = 0 :=
    fun z hz ↦ Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le
      (lt_of_not_ge fun hle ↦ hB.notMem_of_mem_left hz (mem_closedBall.mpr hle))
  have hs := sylvesterMap_eq_iff_eq_cycleIntegral A B C ha hb (X := X) (k := 0)
    (fun z hz ↦ by
      rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (hA hz), Int.cast_zero, zero_add])
    (by simpa only [Int.cast_zero] using hw)
  simpa only [Cycle.integral_circleCycle, resolvent, Algebra.algebraMap_eq_smul_one,
    nonsing_inv_eq_ringInverse] using hs

/-- **The contour solution of the Sylvester equation.** If the spectrum of `A` lies inside a circle
and that of `B` outside the closed disc, then `X = (2πi)⁻¹ ∮ (z I - A)⁻¹ C (z I - B)⁻¹ dz`, the
integral over the circle being taken entry by entry, solves `A X - X B = C`. -/
theorem sylvesterMap_circleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ) (C : Matrix m n ℂ)
    {c : ℂ} {R : ℝ} (hA : spectrum ℂ A ⊆ ball c R)
    (hB : Disjoint (spectrum ℂ B) (closedBall c R)) :
    sylvesterMap A B ((2 * π * I)⁻¹ • of fun i j ↦ ∮ z in C(c, R),
      ((z • (1 : Matrix m m ℂ) - A)⁻¹ * C * (z • (1 : Matrix n n ℂ) - B)⁻¹) i j) = C :=
  (sylvesterMap_eq_iff_eq_circleIntegral A B C hA hB).mpr rfl

end Cycle

end Matrix
