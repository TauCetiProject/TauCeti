/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.NBody.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Trace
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
* `TauCeti.NBody.angularMomentumSq_congr`, `TauCeti.NBody.angularMomentumSq_eq`: `|C|²` depends only
  on the angular momentum as a bilinear form, so it is constant along a solution.
* `TauCeti.NBody.angularMomentumSq_nonneg`, `TauCeti.NBody.angularMomentumSq_eq_zero_iff`:
  `0 ≤ |C|²`, for all real masses, with equality exactly if the bilinear form vanishes.
* `TauCeti.NBody.sundman_inequality`: Sundman's inequality;
  `TauCeti.NBody.angularMomentumSq_add_sq_fin_one`: equality for one body.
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
def angularMomentumSq {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    (m : Fin n → ℝ) (x v : Fin n → F) : ℝ :=
  ∑ j, ∑ k, m j * m k * (⟪x j, x k⟫ * ⟪v j, v k⟫ - ⟪x j, v k⟫ * ⟪v j, x k⟫)

theorem angularMomentumSq_def {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    (m : Fin n → ℝ) (x v : Fin n → F) :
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

/-- The entries of the angular-momentum matrix are the coordinates of the vector `Σ mⱼ xⱼ ∧ vⱼ`. -/
private theorem inner_sum_smul_ιMulti_two [FiniteDimensional ℝ E] (m : Fin n → ℝ)
    (x v : Fin n → E) (a b : E) :
    ⟪∑ j, m j • exteriorPower.ιMulti ℝ 2 ![x j, v j], exteriorPower.ιMulti ℝ 2 ![a, b]⟫ =
      angularMomentum m x v a b := by
  simp only [sum_inner, real_inner_smul_left, exteriorPower.inner_ιMulti_two,
    angularMomentum_apply]

/-- In an orthonormal basis `e` the squared norm of the angular momentum is half the sum of the
squares of the entries `angularMomentum m x v (e a) (e b)` of the antisymmetric angular-momentum
matrix. -/
theorem angularMomentumSq_eq_sum_sq {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (m : Fin n → ℝ) (x v : Fin n → E) :
    angularMomentumSq m x v = (∑ a, ∑ b, angularMomentum m x v (e a) (e b) ^ 2) / 2 := by
  have := e.toBasis.finiteDimensional_of_finite
  have h := e.sum_sum_inner_ιMulti_two_mul_inner_ιMulti_two
    (∑ j, m j • exteriorPower.ιMulti ℝ 2 ![x j, v j])
    (∑ j, m j • exteriorPower.ιMulti ℝ 2 ![x j, v j])
  simp only [inner_sum_smul_ιMulti_two, ← sq, real_inner_self_eq_norm_sq,
    ← angularMomentumSq_eq_norm_sq] at h
  rw [h, mul_div_cancel_left₀ _ two_ne_zero]

/-- The squared norm of the angular momentum in terms of the bilinear form, without a basis:
`|C|² = Σₖ mₖ C(xₖ, vₖ)`. -/
theorem angularMomentumSq_eq_sum_mul_angularMomentum (m : Fin n → ℝ) (x v : Fin n → E) :
    angularMomentumSq m x v = ∑ k, m k * angularMomentum m x v (x k) (v k) := by
  rw [angularMomentumSq_def, sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [angularMomentum_apply, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The number `|C|²` depends only on the bilinear form: two systems, possibly with different
masses and numbers of bodies, with the same angular momentum have the same `|C|²`. -/
theorem angularMomentumSq_congr {n' : ℕ} {m : Fin n → ℝ} {x v : Fin n → E} {m' : Fin n' → ℝ}
    {x' v' : Fin n' → E} (h : angularMomentum m x v = angularMomentum m' x' v') :
    angularMomentumSq m x v = angularMomentumSq m' x' v' := by
  have h₁ := angularMomentumSq_eq_sum_mul_angularMomentum m x v
  have h₂ := angularMomentumSq_eq_sum_mul_angularMomentum m' x' v'
  rw [h] at h₁
  rw [← h] at h₂
  rw [h₁, h₂]
  simp only [angularMomentum_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  refine sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (x j) (x' k), real_inner_comm (v j) (v' k), real_inner_comm (v j) (x' k),
    real_inner_comm (x j) (v' k)]
  ring

/-- **Conservation of `|C|²`**: on an interval it is constant along a solution of Newton's
equations. -/
theorem angularMomentumSq_eq {m : Fin n → ℝ} {x v : ℝ → Fin n → E} {s : Set ℝ}
    (h : IsSolutionOn m x v s) (hs : s.OrdConnected) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    angularMomentumSq m (x t) (v t) = angularMomentumSq m (x t₀) (v t₀) :=
  angularMomentumSq_congr (angularMomentum_eq h hs ht₀ ht)

/-- The positions and velocities lie in a finite-dimensional subspace. -/
private theorem exists_finiteDimensional (x v : Fin n → E) :
    ∃ (W : Submodule ℝ E) (_ : FiniteDimensional ℝ W) (x' v' : Fin n → W),
      (∀ j, (x' j : E) = x j) ∧ ∀ j, (v' j : E) = v j :=
  ⟨.span ℝ (Set.range x ∪ Set.range v),
    .span_of_finite ℝ ((Set.finite_range x).union (Set.finite_range v)),
    fun j ↦ ⟨x j, Submodule.subset_span (.inl ⟨j, rfl⟩)⟩,
    fun j ↦ ⟨v j, Submodule.subset_span (.inr ⟨j, rfl⟩)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `|C|² = 0` exactly when the angular momentum vanishes as a bilinear form, for all real
masses. -/
@[simp]
theorem angularMomentumSq_eq_zero_iff {m : Fin n → ℝ} {x v : Fin n → E} :
    angularMomentumSq m x v = 0 ↔ angularMomentum m x v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [angularMomentumSq_eq_sum_mul_angularMomentum, h]⟩
  obtain ⟨W, _, x', v', hx, hv⟩ := exists_finiteDimensional x v
  have h' : angularMomentumSq m x' v' = 0 := by
    simpa only [angularMomentumSq_def, Submodule.coe_inner, hx, hv] using h
  rw [angularMomentumSq_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h'
  ext a b
  -- The form takes the same value at the orthogonal projections of `a` and `b`.
  have hP : angularMomentum m x v a b =
      angularMomentum m x' v' (W.orthogonalProjectionOnto a) (W.orthogonalProjectionOnto b) := by
    simp only [angularMomentum_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hx,
      hv]
  rw [hP, ← inner_sum_smul_ιMulti_two, h', inner_zero_left]
  rfl

/-- The squared norm of the angular momentum is nonnegative, for all real masses. -/
theorem angularMomentumSq_nonneg {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    (m : Fin n → ℝ) (x v : Fin n → F) : 0 ≤ angularMomentumSq m x v := by
  -- In a finite-dimensional subspace of the separation quotient `|C|²` is a square.
  obtain ⟨W, _, x', v', hx, hv⟩ := exists_finiteDimensional
    (fun j ↦ SeparationQuotient.mk (x j)) fun j ↦ SeparationQuotient.mk (v j)
  have h : angularMomentumSq m x v = angularMomentumSq m x' v' := by
    simp only [angularMomentumSq_def, Submodule.coe_inner, hx, hv,
      SeparationQuotient.inner_mk_mk]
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
theorem angularMomentumSq_add_sq_fin_one (m : Fin 1 → ℝ) (x v : Fin 1 → E) :
    angularMomentumSq m x v + (∑ j, m j * ⟪x j, v j⟫) ^ 2 =
      2 * inertia m x * kineticEnergy m v := by
  simp only [angularMomentumSq_def, inertia_def, kineticEnergy_def, Fin.sum_univ_one,
    real_inner_self_eq_norm_sq, real_inner_comm (x 0) (v 0)]
  ring

end TauCeti.NBody
