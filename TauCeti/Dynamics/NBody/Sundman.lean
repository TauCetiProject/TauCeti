/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.NBody.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.InnerPairings

/-!
# Sundman's inequality

The angular momentum of a system of `n` bodies is the bivector `C = Σ mⱼ xⱼ ∧ vⱼ`. Its squared
Euclidean norm

`|C|² = Σⱼ Σₖ mⱼ mₖ (⟪xⱼ, xₖ⟫ ⟪vⱼ, vₖ⟫ - ⟪xⱼ, vₖ⟫ ⟪vⱼ, xₖ⟫)`

is defined by this double sum, for a space of any dimension
(`TauCeti.NBody.angularMomentumSq`); in finite dimension it is the squared norm of the vector
`Σ mⱼ xⱼ ∧ vⱼ` of the exterior square (`TauCeti.NBody.angularMomentumSq_eq_norm_sq`). For
nonnegative masses **Sundman's inequality** reads

`|C|² + (Σ mⱼ ⟪xⱼ, vⱼ⟫)² ≤ 2 I T`

with the moment of inertia `I = Σ mⱼ ‖xⱼ‖²` and the kinetic energy `T = ½ Σ mⱼ ‖vⱼ‖²`. Along a
motion `Σ mⱼ ⟪xⱼ, vⱼ⟫` is half the derivative of `I`
(`TauCeti.NBody.hasDerivWithinAt_inertia`).

The left side is the sum over all pairs of bodies of
`mⱼ mₖ (⟪xⱼ, xₖ⟫ ⟪vⱼ, vₖ⟫ - ⟪xⱼ, vₖ⟫ ⟪xₖ, vⱼ⟫ + ⟪xⱼ, vⱼ⟫ ⟪xₖ, vₖ⟫)`. Each term is at most
`mⱼ mₖ ‖xⱼ‖ ‖vⱼ‖ ‖xₖ‖ ‖vₖ‖` (`TauCeti.inner_mul_inner_sub_add_le_norm_mul_norm`), so the sum is at
most `(Σ mⱼ ‖xⱼ‖ ‖vⱼ‖)²`, and the Cauchy–Schwarz inequality finishes the proof. No basis is chosen,
and the space may have any dimension.

## Main declarations

* `TauCeti.NBody.angularMomentumSq`: the squared norm of the angular momentum.

## Main results

* `TauCeti.NBody.angularMomentumSq_eq_norm_sq`: `|C|² = ‖Σ mⱼ xⱼ ∧ vⱼ‖²`.
* `TauCeti.NBody.angularMomentumSq_eq_sum_sq`: in an orthonormal basis `|C|²` is half the sum of the
  squares of the entries of the angular-momentum matrix.
* `TauCeti.NBody.angularMomentumSq_nonneg`: `0 ≤ |C|²`, for all real masses.
* `TauCeti.NBody.sundman_inequality`: Sundman's inequality;
  `TauCeti.NBody.sundman_eq_of_one_body`: equality for one body.
* `TauCeti.NBody.angularMomentumSq_le`: the weak form `|C|² ≤ 2 I T`.

## References

* S. B. Volchan, *Some insights from total collapse*, arXiv:0803.2258v1 (2008), lemma on p. 8, for
  the weak form in `ℝ³`.
* H. Suzuki, Y. Nakamura and S. Yamada, *General relativistic effects on Hill stability of
  multi-body systems I*, arXiv:2009.06999v2 (2020), (1) and Appendix A, for the strong form in `ℝ³`.
* A. Chenciner, *The Lagrange reduction of the N-body problem, a survey*, arXiv:1111.1334 (2011),
  Section 3, for Euclidean spaces of any dimension. The norm `|C|` there is the sum `Σ |ωᵢ|` over
  the eigenvalues `± i ωᵢ` of the angular-momentum matrix, while `|C|²` here is `Σ ωᵢ²`; the two
  agree up to dimension three.
-/

public section

noncomputable section

namespace TauCeti.NBody

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The squared norm `|C|²` of the angular momentum bivector `C = Σ mⱼ xⱼ ∧ vⱼ`:
`Σⱼ Σₖ mⱼ mₖ (⟪xⱼ, xₖ⟫ ⟪vⱼ, vₖ⟫ - ⟪xⱼ, vₖ⟫ ⟪vⱼ, xₖ⟫)`. -/
def angularMomentumSq (m : Fin n → ℝ) (x v : Fin n → E) : ℝ :=
  ∑ j, ∑ k, m j * m k * (⟪x j, x k⟫ * ⟪v j, v k⟫ - ⟪x j, v k⟫ * ⟪v j, x k⟫)

theorem angularMomentumSq_def (m : Fin n → ℝ) (x v : Fin n → E) :
    angularMomentumSq m x v =
      ∑ j, ∑ k, m j * m k * (⟪x j, x k⟫ * ⟪v j, v k⟫ - ⟪x j, v k⟫ * ⟪v j, x k⟫) :=
  (rfl)

/-- In a finite-dimensional space `|C|²` is the squared norm of the vector `Σ mⱼ xⱼ ∧ vⱼ` of the
exterior square. -/
theorem angularMomentumSq_eq_norm_sq [FiniteDimensional ℝ E] (m : Fin n → ℝ) (x v : Fin n → E) :
    angularMomentumSq m x v = ‖∑ j, m j • exteriorPower.ιMulti ℝ 2 ![x j, v j]‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, angularMomentumSq_def]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, exteriorPower.inner_ιMulti_two, mul_assoc]

/-- In an orthonormal basis `e` the squared norm of the angular momentum is half the sum of the
squares of the entries `angularMomentum m x v (e a) (e b)` of the antisymmetric angular-momentum
matrix. -/
theorem angularMomentumSq_eq_sum_sq {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (m : Fin n → ℝ) (x v : Fin n → E) :
    angularMomentumSq m x v = (∑ a, ∑ b, angularMomentum m x v (e a) (e b) ^ 2) / 2 := by
  have h (y z : E) : ∑ a, ⟪y, e a⟫ * ⟪z, e a⟫ = ⟪y, z⟫ := by
    simpa only [real_inner_comm z] using e.sum_inner_mul_inner y z
  -- The sum over `a, b` of the products of the contributions of the bodies `j` and `k`.
  have hjk (j k : Fin n) :
      ∑ a, ∑ b, (⟪x j, e a⟫ * ⟪v j, e b⟫ - ⟪x j, e b⟫ * ⟪v j, e a⟫) *
        (⟪x k, e a⟫ * ⟪v k, e b⟫ - ⟪x k, e b⟫ * ⟪v k, e a⟫) =
      2 * (⟪x j, x k⟫ * ⟪v j, v k⟫ - ⟪x j, v k⟫ * ⟪v j, x k⟫) := by
    have h4 (p q r s : E) : ∑ a, ∑ b, ⟪p, e a⟫ * ⟪q, e a⟫ * (⟪r, e b⟫ * ⟪s, e b⟫) =
        ⟪p, q⟫ * ⟪r, s⟫ := by simp only [← mul_sum, ← sum_mul, h]
    calc _ = ∑ a, ∑ b, (⟪x j, e a⟫ * ⟪x k, e a⟫ * (⟪v j, e b⟫ * ⟪v k, e b⟫) -
          ⟪x j, e a⟫ * ⟪v k, e a⟫ * (⟪v j, e b⟫ * ⟪x k, e b⟫) -
          ⟪v j, e a⟫ * ⟪x k, e a⟫ * (⟪x j, e b⟫ * ⟪v k, e b⟫) +
          ⟪v j, e a⟫ * ⟪v k, e a⟫ * (⟪x j, e b⟫ * ⟪x k, e b⟫)) :=
          sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
      _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, h4]; ring
  have hsq (a b : ι) : angularMomentum m x v (e a) (e b) ^ 2 =
      ∑ j, ∑ k, m j * m k * ((⟪x j, e a⟫ * ⟪v j, e b⟫ - ⟪x j, e b⟫ * ⟪v j, e a⟫) *
        (⟪x k, e a⟫ * ⟪v k, e b⟫ - ⟪x k, e b⟫ * ⟪v k, e a⟫)) := by
    rw [angularMomentum_apply, sq, sum_mul_sum]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
  have hswap : ∑ a, ∑ b, angularMomentum m x v (e a) (e b) ^ 2 =
      ∑ j, ∑ k, m j * m k * ∑ a, ∑ b, ((⟪x j, e a⟫ * ⟪v j, e b⟫ - ⟪x j, e b⟫ * ⟪v j, e a⟫) *
        (⟪x k, e a⟫ * ⟪v k, e b⟫ - ⟪x k, e b⟫ * ⟪v k, e a⟫)) := by
    simp only [hsq, mul_sum]
    rw [sum_congr rfl fun a _ ↦ sum_comm, sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_congr rfl fun a _ ↦ sum_comm, sum_comm]
  rw [hswap, angularMomentumSq_def, eq_div_iff two_ne_zero, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun k _ ↦ by rw [hjk]; ring

/-- The squared norm of the angular momentum is nonnegative, for all real masses. -/
theorem angularMomentumSq_nonneg (m : Fin n → ℝ) (x v : Fin n → E) :
    0 ≤ angularMomentumSq m x v := by
  -- The positions and velocities span a finite-dimensional subspace, in which `|C|²` is a square.
  set W : Submodule ℝ E := Submodule.span ℝ (Set.range x ∪ Set.range v)
  have : FiniteDimensional ℝ W :=
    .span_of_finite ℝ ((Set.finite_range x).union (Set.finite_range v))
  let x' (j : Fin n) : W := ⟨x j, Submodule.subset_span (.inl ⟨j, rfl⟩)⟩
  let v' (j : Fin n) : W := ⟨v j, Submodule.subset_span (.inr ⟨j, rfl⟩)⟩
  have h : angularMomentumSq m x v = angularMomentumSq m x' v' := by
    simp [angularMomentumSq_def, x', v']
  rw [h, angularMomentumSq_eq_norm_sq]
  positivity

/-- **Sundman's inequality**: for nonnegative masses `|C|² + (Σ mⱼ ⟪xⱼ, vⱼ⟫)² ≤ 2 I T`. -/
theorem sundman_inequality {m : Fin n → ℝ} (hm : ∀ j, 0 ≤ m j) (x v : Fin n → E) :
    angularMomentumSq m x v + (∑ j, m j * ⟪x j, v j⟫) ^ 2 ≤
      2 * inertia m x * kineticEnergy m v := by
  calc angularMomentumSq m x v + (∑ j, m j * ⟪x j, v j⟫) ^ 2
      = ∑ j, ∑ k, m j * m k *
          (⟪x j, x k⟫ * ⟪v j, v k⟫ - ⟪x j, v k⟫ * ⟪x k, v j⟫ + ⟪x j, v j⟫ * ⟪x k, v k⟫) := by
        rw [angularMomentumSq_def, sq, sum_mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun k _ ↦ by rw [real_inner_comm (x k) (v j)]; ring
    _ ≤ ∑ j, ∑ k, m j * m k * (‖x j‖ * ‖x k‖ * ‖v j‖ * ‖v k‖) :=
        sum_le_sum fun j _ ↦ sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (inner_mul_inner_sub_add_le_norm_mul_norm _ _ _ _) (mul_nonneg (hm j) (hm k))
    _ = (∑ j, m j * (‖x j‖ * ‖v j‖)) ^ 2 := by
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
    _ ≤ (∑ j, m j * ‖x j‖ ^ 2) * ∑ j, m j * ‖v j‖ ^ 2 :=
        sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ ↦ mul_nonneg (hm j) (sq_nonneg _))
          (fun j _ ↦ mul_nonneg (hm j) (sq_nonneg _)) fun j _ ↦ le_of_eq (by ring)
    _ = 2 * inertia m x * kineticEnergy m v := by
        rw [inertia_def, kineticEnergy_def]
        ring

/-- The weak form of Sundman's inequality: for nonnegative masses `|C|² ≤ 2 I T`. -/
theorem angularMomentumSq_le {m : Fin n → ℝ} (hm : ∀ j, 0 ≤ m j) (x v : Fin n → E) :
    angularMomentumSq m x v ≤ 2 * inertia m x * kineticEnergy m v :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (sundman_inequality hm x v)

/-- For one body Sundman's inequality is an equality, for every real mass. -/
theorem sundman_eq_of_one_body (m : Fin 1 → ℝ) (x v : Fin 1 → E) :
    angularMomentumSq m x v + (∑ j, m j * ⟪x j, v j⟫) ^ 2 =
      2 * inertia m x * kineticEnergy m v := by
  simp only [angularMomentumSq_def, inertia_def, kineticEnergy_def, Fin.sum_univ_one,
    real_inner_self_eq_norm_sq, real_inner_comm (x 0) (v 0)]
  ring

end TauCeti.NBody
