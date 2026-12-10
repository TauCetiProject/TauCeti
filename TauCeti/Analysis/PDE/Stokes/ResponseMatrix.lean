/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.PDE.Stokes.BoxBoundaryWork
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import TauCeti.MeasureTheory.Constructions.Pi.Restriction

/-! # Stokes boundary-response matrix on a coordinate box

The entries of `boxBoundaryResponse` are ordered so that a column gives the work of one
Stokes traction against the velocities indexing the rows. The box work identity identifies
these entries with integrated strain pairings, giving reciprocity and positive semidefiniteness.
Since boundary work is bilinear, replacing the family by the linear combinations given by the
columns of a matrix `C` changes the response matrix `R` to the congruent matrix `Cᵀ * R * C`.
For divergence-free velocities, constant pressure shifts leave the matrix unchanged.
For the work and reciprocity identities, see Kim and Karrila, *Microhydrodynamics*, §§2.2–2.3.
-/

public section

open scoped BigOperators
open Matrix MeasureTheory Set TauCeti.PDE

namespace TauCeti.Stokes

variable {n : ℕ} {κ : Type*}

/-- The box boundary-response matrix: entry `(i, j)` is the work of the traction of
`(u j, p j)` against the velocity `u i`. The family need not be finite to define its entries. -/
noncomputable def boxBoundaryResponse (a b : Fin (n + 1) → ℝ) (μ : ℝ)
    (u : κ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (p : κ → (Fin (n + 1) → ℝ) → ℝ) : Matrix κ κ ℝ :=
  fun i j ↦ boxBoundaryWork a b μ (u j) (p j) (u i)

/-- The `(i, j)` entry of the response matrix is box boundary work against velocity `u i`. -/
@[simp] theorem boxBoundaryResponse_apply (a b : Fin (n + 1) → ℝ) (μ : ℝ)
    (u : κ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (p : κ → (Fin (n + 1) → ℝ) → ℝ) (i j : κ) :
    boxBoundaryResponse a b μ u p i j = boxBoundaryWork a b μ (u j) (p j) (u i) := by
  rw [boxBoundaryResponse]

variable {a b : Fin (n + 1) → ℝ} {μ : ℝ}
  {u : κ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
  {p : κ → (Fin (n + 1) → ℝ) → ℝ}

/-- On an ordered box, the response entry is an integrated strain pairing if the column stress
is divergence-free and the row velocity is incompressible in the open box. The fields are smooth
to the stated orders at points of the closed box. -/
theorem boxBoundaryResponse_apply_eq_setIntegral (hab : a ≤ b) (i j : κ)
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 (u j) x)
    (hp : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (p j) x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (u i) x)
    (hm : ∀ x ∈ pi univ (fun k ↦ Ioo (a k) (b k)),
      stressDivergence (stress μ (u j) (p j)) x = 0)
    (hd : ∀ x ∈ pi univ (fun k ↦ Ioo (a k) (b k)), (velocityGradient (u i) x).trace = 0) :
    boxBoundaryResponse a b μ u p i j = ∫ x in Icc a b, 2 * μ *
      ((coefficientSymmetricPart (velocityGradient (u i) x))ᵀ *
        coefficientSymmetricPart (velocityGradient (u j) x)).trace := by
  rw [boxBoundaryResponse_apply,
    boxBoundaryWork_eq_setIntegral_of_stressDivergence_eq_zero hab μ hu hp hv hm]
  apply integral_congr_ae
  refine ae_restrict_Icc_mem_pi_Ioo.mono fun x hx ↦ ?_
  simp only [hd x hx, mul_zero, sub_zero, Matrix.trace_transpose_mul_comm]

/-- For a family of force-free Stokes solutions, the response matrix on an ordered box is
symmetric. Velocity and pressure are regular on the closed box; the equations hold in its
open interior. -/
theorem boxBoundaryResponse_isSymm (hab : a ≤ b)
    (hu : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 2 (u i) x)
    (hp : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (p i) x)
    (hsol : ∀ i x, x ∈ pi univ (fun k ↦ Ioo (a k) (b k)) →
      IsStokesSolutionAt μ (u i) (p i) 0 x) :
    (boxBoundaryResponse a b μ u p).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simpa only [boxBoundaryResponse_apply] using
    boxBoundaryWork_reciprocity_of_force_eq_zero hab μ (hu i) (hp i) (hu j) (hp j) (hsol i) (hsol j)

/-- The quadratic form of the response matrix is the viscous dissipation of the
coefficient-weighted velocity: `2 * μ` times its integrated strain square. The Stokes
equations are required only in the open box. -/
theorem dotProduct_boxBoundaryResponse_mulVec [Fintype κ] (hab : a ≤ b)
    (hu : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 2 (u i) x)
    (hp : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (p i) x)
    (hsol : ∀ i x, x ∈ pi univ (fun k ↦ Ioo (a k) (b k)) →
      IsStokesSolutionAt μ (u i) (p i) 0 x) (c : κ → ℝ) :
    c ⬝ᵥ (boxBoundaryResponse a b μ u p *ᵥ c) = 2 * μ * ∫ x in Icc a b,
      ((coefficientSymmetricPart (velocityGradient (fun y ↦ ∑ i, c i • u i y) x))ᵀ *
        coefficientSymmetricPart (velocityGradient (fun y ↦ ∑ i, c i • u i y) x)).trace := by
  let e (i : κ) (x : Fin (n + 1) → ℝ) := coefficientSymmetricPart (velocityGradient (u i) x)
  let g (i j : κ) (x : Fin (n + 1) → ℝ) := 2 * μ * ((e i x)ᵀ * e j x).trace
  have hu₁ i x (hx : x ∈ Icc a b) : ContDiffAt ℝ 1 (u i) x :=
    (hu i x hx).of_le (by norm_num)
  have hentry i j : boxBoundaryResponse a b μ u p i j = ∫ x in Icc a b, g i j x :=
    boxBoundaryResponse_apply_eq_setIntegral hab i j (hu j) (hp j) (hu₁ i)
      (fun x hx ↦ by
         simpa only [Pi.zero_apply, add_zero] using (hsol j x hx).stressDivergence_add_eq_zero)
      (fun x hx ↦ (hsol i x hx).trace_velocityGradient_eq_zero)
  have hg (i j : κ) : IntegrableOn (fun x ↦ c i * (g i j x * c j)) (Icc a b) := by
    have hi : IntegrableOn (g i j) (Icc a b) := by
      simpa only [g, e, zero_mul, sub_zero] using
        integrableOn_two_mul_trace_sub_mul_trace_velocityGradient (ρ := volume)
          (p := fun _ ↦ 0) isCompact_Icc μ (hu₁ i) continuousOn_const (hu₁ j)
    exact (hi.mul_const (c j)).const_mul (c i)
  calc
    _ = ∑ i, ∑ j, ∫ x in Icc a b, c i * (g i j x * c j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, hentry, integral_const_mul, integral_mul_const]
    _ = ∫ x in Icc a b, ∑ i, ∑ j, c i * (g i j x * c j) := by
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hg i j)]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hg i j).symm
    _ = _ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      have hd i : DifferentiableAt ℝ (u i) x := (hu₁ i x hx).differentiableAt one_ne_zero
      have hgrad : velocityGradient (fun y ↦ ∑ i, c i • u i y) x =
          ∑ i, c i • velocityGradient (u i) x := by
        have hsum : fderiv ℝ (fun y ↦ ∑ i, c i • u i y) x =
            ∑ i, fderiv ℝ (c i • u i) x :=
          fderiv_fun_sum (A := fun i y ↦ c i • u i y) (fun i _ ↦ (hd i).const_smul (c i))
        ext k l
        simp only [← velocityGradient_const_smul, velocityGradient_apply, hsum, sum_apply,
          Finset.sum_apply, Matrix.sum_apply]
      simp only [hgrad, coefficientSymmetricPart_sum, coefficientSymmetricPart_smul,
        Matrix.transpose_sum, Matrix.transpose_smul]
      rw [Matrix.sum_mul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
        Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, g, e]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Congruence of the response matrix.** Replacing the family `(u i, p i)` by the linear
combinations `∑ i, C i j • u i` and `∑ i, C i j • p i` turns the response matrix `R` into
`Cᵀ * R * C`. The velocities need only be `C¹` and the pressures continuous on the closed box;
no Stokes equations are assumed. -/
theorem boxBoundaryResponse_sum_smul [Fintype κ] {ι : Type*} (hab : a ≤ b)
    (hu : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (u i) x)
    (hp : ∀ i, ContinuousOn (p i) (Icc a b)) (C : Matrix κ ι ℝ) :
    boxBoundaryResponse a b μ (fun j ↦ ∑ i, C i j • u i) (fun j ↦ ∑ i, C i j • p i) =
      Cᵀ * boxBoundaryResponse a b μ u p * C := by
  have huc i : ContinuousOn (u i) (Icc a b) :=
    fun x hx ↦ (hu i x hx).continuousAt.continuousWithinAt
  have hsu j x (hx : x ∈ Icc a b) : ContDiffAt ℝ 1 (∑ i, C i j • u i) x := by
    rw [Finset.sum_fn]
    exact ContDiffAt.sum fun i _ ↦ (hu i x hx).const_smul (C i j)
  have hsp j : ContinuousOn (∑ i, C i j • p i) (Icc a b) := by
    rw [Finset.sum_fn]
    exact continuousOn_finsetSum _ fun i _ ↦ (hp i).const_smul (C i j)
  ext k l
  simp only [boxBoundaryResponse_apply, Matrix.mul_apply, transpose_apply]
  calc
    _ = ∑ i, C i k * ∑ j, C j l * boxBoundaryWork a b μ (u j) (p j) (u i) := by
      rw [boxBoundaryWork_finsetSum_right hab μ _ _ fun i _ ↦
        continuousOn_stress_mulVec μ (hsu l) (hsp l) ((huc i).const_smul (C i k))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [boxBoundaryWork_smul_right, smul_eq_mul,
        boxBoundaryWork_finsetSum_left hab μ (u := fun j ↦ C j l • u j) (fun j ↦ C j l • p j) _
          (fun j _ x hx ↦ ((hu j x hx).const_smul (C j l)).differentiableAt one_ne_zero)
          (fun j _ ↦ continuousOn_stress_mulVec μ
            (fun x hx ↦ (hu j x hx).const_smul (C j l)) ((hp j).const_smul (C j l)) (huc i))]
      simp only [boxBoundaryWork_smul_left, smul_eq_mul]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Pressure-gauge invariance of the response matrix.** Shifting each pressure `p i` by a
constant `c i` leaves the response matrix unchanged when every velocity of the family is `C¹`
on the closed box and divergence-free in its interior. -/
theorem boxBoundaryResponse_add_pressure_of_trace_velocityGradient_eq_zero (hab : a ≤ b)
    (c : κ → ℝ)
    (hu : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (u i) x)
    (hp : ∀ i, ContinuousOn (p i) (Icc a b))
    (hd : ∀ i x, x ∈ pi univ (fun k ↦ Ioo (a k) (b k)) → (velocityGradient (u i) x).trace = 0) :
    boxBoundaryResponse a b μ u (fun i x ↦ p i x + c i) = boxBoundaryResponse a b μ u p := by
  have huc i : ContinuousOn (u i) (Icc a b) :=
    fun x hx ↦ (hu i x hx).continuousAt.continuousWithinAt
  ext i j
  simp only [boxBoundaryResponse_apply]
  exact boxBoundaryWork_add_pressure_of_trace_velocityGradient_eq_zero hab μ (c j) (u j) (p j)
    (continuousOn_stress_mulVec μ (hu j) (hp j) (huc i)) (huc i)
    (fun x hx ↦ (hu i x (Ioo_subset_Icc_self (Set.pi_univ_Ioo_subset a b hx))).differentiableAt
      one_ne_zero) (hd i)

/-- A family of force-free Stokes solutions at nonnegative viscosity has a positive
semidefinite response matrix on an ordered box. -/
theorem boxBoundaryResponse_posSemidef (hab : a ≤ b) (hμ : 0 ≤ μ)
    (hu : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 2 (u i) x)
    (hp : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (p i) x)
    (hsol : ∀ i x, x ∈ pi univ (fun k ↦ Ioo (a k) (b k)) →
      IsStokesSolutionAt μ (u i) (p i) 0 x) :
    (boxBoundaryResponse a b μ u p).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_submatrix_finset]
  intro s
  have hs : (boxBoundaryResponse a b μ u p).submatrix (↑) (↑) =
      boxBoundaryResponse a b μ (fun i : s ↦ u i) (fun i : s ↦ p i) := by
    ext i j
    simp only [Matrix.submatrix_apply, boxBoundaryResponse_apply]
  rw [hs]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (boxBoundaryResponse_isSymm (κ := s) hab (fun i ↦ hu i) (fun i ↦ hp i) (fun i ↦ hsol i))) ?_
  intro c
  rw [star_trivial, dotProduct_boxBoundaryResponse_mulVec (κ := s) hab
    (fun i ↦ hu i) (fun i ↦ hp i) (fun i ↦ hsol i)]
  exact mul_nonneg (mul_nonneg zero_le_two hμ)
    (integral_nonneg fun _ ↦ Matrix.trace_transpose_mul_self_nonneg _)

end TauCeti.Stokes
