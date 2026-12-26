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
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Analysis.Matrix.MatrixFunction.CircleIntegral
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Cycle
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Pseudo.Defs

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
does not affect the solution.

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

omit [DecidableEq m] [DecidableEq n] in
/-- The Sylvester map commutes with entrywise circle integrals. -/
private theorem sylvesterMap_of_circleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    {H : ℂ → Matrix m n ℂ} {c : ℂ} {R : ℝ} (hH : ContinuousOn H (sphere c |R|)) :
    sylvesterMap A B (of fun i j ↦ ∮ z in C(c, R), H z i j) =
      of fun i j ↦ ∮ z in C(c, R), sylvesterMap A B (H z) i j := by
  classical
  have h₁ := TauCeti.of_circleIntegral_mul_mul A (1 : Matrix n n ℂ)
    (TauCeti.circleIntegrable_apply hH)
  have h₂ := TauCeti.of_circleIntegral_mul_mul (1 : Matrix m m ℂ) B
    (TauCeti.circleIntegrable_apply hH)
  simp only [Matrix.mul_one] at h₁
  simp only [Matrix.one_mul] at h₂
  simp only [sylvesterMap_apply]
  rw [← h₁, ← h₂, ← TauCeti.of_circleIntegral_sub
    (TauCeti.circleIntegrable_apply (continuousOn_const.matrix_mul hH))
    (TauCeti.circleIntegrable_apply (hH.matrix_mul continuousOn_const))]

/-- **The contour solution of the Sylvester equation.** If the spectrum of `A` lies inside a circle
and that of `B` outside the closed disc, then `X = (2πi)⁻¹ ∮ (z I - A)⁻¹ C (z I - B)⁻¹ dz`, the
integral over the circle being taken entry by entry, solves `A X - X B = C`. -/
theorem sylvesterMap_circleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ) (C : Matrix m n ℂ)
    {c : ℂ} {R : ℝ} (hA : spectrum ℂ A ⊆ ball c R)
    (hB : Disjoint (spectrum ℂ B) (closedBall c R)) :
    sylvesterMap A B ((2 * π * I)⁻¹ • of fun i j ↦ ∮ z in C(c, R),
      ((z • (1 : Matrix m m ℂ) - A)⁻¹ * C * (z • (1 : Matrix n n ℂ) - B)⁻¹) i j) = C := by
  rcases isEmpty_or_nonempty m with hm | hm
  · exact Subsingleton.elim _ _
  obtain ⟨μ, hμ⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
  have hR := pos_of_mem_ball (hA hμ)
  -- The circle passes through neither spectrum.
  have hA' : ∀ z ∈ sphere c |R|, z ∉ spectrum ℂ A := fun z hz h ↦
    sphere_abs_disjoint_ball.notMem_of_mem_left hz (hA h)
  have hB' : ∀ z ∈ sphere c |R|, z ∉ spectrum ℂ B := fun z hz h ↦
    hB.notMem_of_mem_left h (sphere_abs_subset_closedBall hR.le hz)
  set P : ℂ → Matrix m m ℂ := fun z ↦ (z • (1 : Matrix m m ℂ) - A)⁻¹
  set Q : ℂ → Matrix n n ℂ := fun z ↦ (z • (1 : Matrix n n ℂ) - B)⁻¹
  have hP : ContinuousOn P (sphere c |R|) := TauCeti.continuousOn_inv_smul_one_sub hA'
  have hQ : ContinuousOn Q (sphere c |R|) := TauCeti.continuousOn_inv_smul_one_sub hB'
  have hPC : ContinuousOn (fun z ↦ P z * C) (sphere c |R|) :=
    hP.matrix_mul continuousOn_const
  have hCQ : ContinuousOn (fun z ↦ C * Q z) (sphere c |R|) :=
    continuousOn_const.matrix_mul hQ
  have hH : ContinuousOn (fun z ↦ P z * C * Q z) (sphere c |R|) := hPC.matrix_mul hQ
  -- Apply the Sylvester map under the integral sign.
  have hmap : sylvesterMap A B (of fun i j ↦ ∮ z in C(c, R), (P z * C * Q z) i j) =
      of fun i j ↦ ∮ z in C(c, R), (P z * C - C * Q z) i j := by
    rw [sylvesterMap_of_circleIntegral A B hH]
    ext i j
    simp only [of_apply]
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    rw [← abs_of_pos hR] at hz
    exact congrFun₂ (sylvesterMap_inv_mul_mul_inv A B C (hA' z hz) (hB' z hz)) i j
  -- The two integrals that remain are those of the resolvents of `A` and `B`.
  have hintA : (of fun i j ↦ ∮ z in C(c, R), (P z * C) i j) = (2 * π * I) • C := by
    have h := TauCeti.of_circleIntegral_mul_mul (1 : Matrix m m ℂ) C
      (TauCeti.circleIntegrable_apply hP)
    simpa only [Matrix.one_mul, TauCeti.of_circleIntegral_inv_smul_one_sub A hA, P,
      Matrix.smul_mul] using h
  have hintB : (of fun i j ↦ ∮ z in C(c, R), (C * Q z) i j) = 0 := by
    have h := TauCeti.of_circleIntegral_mul_mul C (1 : Matrix n n ℂ)
      (TauCeti.circleIntegrable_apply hQ)
    simpa only [Matrix.mul_one, TauCeti.of_circleIntegral_inv_smul_one_sub_eq_zero B hR.le hB, Q,
      Matrix.mul_zero] using h
  rw [map_smul, hmap, TauCeti.of_circleIntegral_sub (TauCeti.circleIntegrable_apply hPC)
    (TauCeti.circleIntegrable_apply hCQ), hintA, hintB, sub_zero,
    inv_smul_smul₀ two_pi_I_ne_zero]

/-- If the spectrum of `A` lies inside a circle and that of `B` outside the closed disc, the contour
integral of `Matrix.sylvesterMap_circleIntegral` is the only solution of the Sylvester equation
`A X - X B = C`. -/
theorem sylvesterMap_eq_iff_eq_circleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (C : Matrix m n ℂ) {c : ℂ} {R : ℝ} (hA : spectrum ℂ A ⊆ ball c R)
    (hB : Disjoint (spectrum ℂ B) (closedBall c R)) {X : Matrix m n ℂ} :
    sylvesterMap A B X = C ↔ X = (2 * π * I)⁻¹ • of fun i j ↦ ∮ z in C(c, R),
      ((z • (1 : Matrix m m ℂ) - A)⁻¹ * C * (z • (1 : Matrix n n ℂ) - B)⁻¹) i j := by
  have hinj := ((bijective_sylvesterMap_iff A B).2
    (hB.symm.mono_left (hA.trans ball_subset_closedBall))).injective
  rw [← hinj.eq_iff (a := X), sylvesterMap_circleIntegral A B C hA hB]

section Cycle

open TauCeti.Contour
open scoped Matrix.Norms.L2Operator

/-- Compare with an integer multiple of a cycle enclosing the spectrum once. -/
private theorem integral_resolvent_of_windingNumber_eq_int
    {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] {a : E} {Γ : Cycle}
    (hΓ : Γ.IsIn (resolventSet ℂ a)) {j : ℤ}
    (hw : ∀ z ∈ spectrum ℂ a, Cycle.windingNumber z Γ = j) :
    Cycle.integral (resolvent a) Γ = j • ((2 * π * I) • (1 : E)) := by
  obtain ⟨Δ, hd, -, hδ⟩ := (spectrum.isCompact (𝕜 := ℂ) a).exists_cycle_windingNumber_eq_one
    isOpen_univ (Set.subset_univ _)
  have hd' : Δ.IsIn (resolventSet ℂ a) :=
    hd.mono fun _ hz => spectrum.notMem_iff.mp hz.2
  have hn : (Γ - j • Δ).IsNullHomologous (resolventSet ℂ a) := by
    rw [Cycle.isNullHomologous_iff]
    intro z hz
    have h : z ∈ spectrum ℂ a := hz
    rw [map_sub, map_zsmul, hw z h, hδ z h, zsmul_eq_mul, mul_one, sub_self]
  have h := Cycle.homologyCauchyTheorem (isOpen_resolventSet ℂ a)
    (hΓ.sub (hd'.zsmul j)) (spectrum.differentiableOn_resolvent a) hn
  rwa [map_sub, map_zsmul, Cycle.integral_resolvent hd' hδ, sub_eq_zero] at h

/-- A continuous linear map commutes with a cycle integral of a continuous integrand. -/
private theorem map_cycleIntegral {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Γ : Cycle} {f : ℂ → E} (hf : ContinuousOn f (Cycle.trace Γ)) (L : E →L[ℂ] F) :
    L (Cycle.integral f Γ) = Cycle.integral (fun z => L (f z)) Γ :=
  (Cycle.integral_comp_comm (fun _ h => Cycle.intervalIntegrable_of_mem_support hf h) L).symm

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
  change (sylvesterMap A B).toContinuousLinearMap _ =
    (mulRightLinearMap m ℂ C).toContinuousLinearMap _ -
    (mulLeftLinearMap n ℂ C).toContinuousLinearMap _
  rw [map_cycleIntegral (hac.matrix_mul hb), map_cycleIntegral ha, map_cycleIntegral hb]
  change Cycle.integral (fun z => sylvesterMap A B (resolvent A z * C * resolvent B z)) Γ =
    Cycle.integral (fun z => resolvent A z * C) Γ - Cycle.integral (fun z => C * resolvent B z) Γ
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
    integral_resolvent_of_windingNumber_eq_int hA hj,
    integral_resolvent_of_windingNumber_eq_int hB hk, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, smul_sub,
    smul_comm _ j, smul_comm _ k, inv_smul_smul₀ two_pi_I_ne_zero, sub_smul]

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
    exact map_cycleIntegral hc (entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have hs := sylvesterMap_cycleIntegral A B C hA hB (j := k + 1)
    (fun z hz => by rw [ha z hz, Int.cast_add, Int.cast_one]) hb
  rw [add_sub_cancel_left, one_smul] at hs
  rw [← he, ← hu.eq_iff (a := X), hs]

/-- **Existence of a separating cycle.** Disjoint spectra can always be separated by a
cycle with winding numbers one and zero, even if neither spectrum fits inside a disc
avoiding the other. -/
theorem exists_separating_cycle_of_disjoint_spectrum {A : Matrix m m ℂ} {B : Matrix n n ℂ}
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

end Cycle

end Matrix
