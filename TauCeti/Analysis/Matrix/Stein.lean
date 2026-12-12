/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.DiscreteLyapunov
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Star

/-!
# Schur stability and the Stein equation

A real matrix `A` is Schur stable if its complex eigenvalues lie in the open unit disc.
For the iteration `x (k + 1) = A x k`, the Stein equation `Aᵀ * P * A - P = -Q` says that
the quadratic form of `P` decreases by the quadratic form of `Q` in one step.

When `A` is Schur stable, summing those decrements along each orbit gives the solution
`P = ∑' k, Aᵀ ^ k * Q * A ^ k`. The series converges even for nonsymmetric `Q`. The positivity
and stability implications then follow from the discrete Lyapunov inequalities.

## Main results

* `Matrix.isSchurStable_iff_isTopologicallyNilpotent`: a real matrix is Schur stable exactly
  when its powers tend to zero.
* `Matrix.IsSchurStable.stein_eq_iff`: the series gives the unique solution.
* `Matrix.isSchurStable_iff_forall_posDef_exists_posDef`: Schur stability is equivalent to
  existence of a positive definite solution for every positive definite `Q`.

## References

* E. D. Sontag, *Mathematical Control Theory*, second edition, Lemma/Exercise 5.7.19, p. 231.
-/

public section

open Filter Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- A real square matrix is *Schur stable* if every complex eigenvalue has modulus below one. -/
def IsSchurStable (A : Matrix n n ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖μ‖ < 1

/-- The spectral condition for Schur stability. -/
theorem isSchurStable_iff :
    A.IsSchurStable ↔ ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖μ‖ < 1 :=
  Iff.rfl

/-- A real matrix is Schur stable if and only if its powers tend to zero. -/
theorem isSchurStable_iff_isTopologicallyNilpotent :
    A.IsSchurStable ↔ IsTopologicallyNilpotent A := by
  classical
  rw [isSchurStable_iff, Complex.coe_algebraMap,
    isTopologicallyNilpotent_iff_spectralRadius_map_lt_one, spectralRadius_eq_of_unital]
  let s := (A.map ((↑) : ℝ → ℂ)).finite_spectrum.toFinset
  have hs : (s : Set ℂ) = spectrum ℂ (A.map Complex.ofReal) := Set.Finite.coe_toFinset _
  rw [← hs]
  simp only [Finset.mem_coe]
  rw [← Finset.sup_eq_iSup, Finset.sup_lt_iff (by simp)]
  simp only [← ofReal_norm, ENNReal.ofReal_lt_one]

open scoped Matrix.Norms.Operator in
/-- The series defining the solution of the Stein equation converges for every right-hand
side, without a symmetry or positivity assumption. -/
theorem IsSchurStable.summable_transpose_pow_mul_mul_pow (hA : A.IsSchurStable)
    (Q : Matrix n n ℝ) : Summable fun k : ℕ ↦ Aᵀ ^ k * Q * A ^ k := by
  have h := isSchurStable_iff_isTopologicallyNilpotent.mp hA
  have hr := TauCeti.isTopologicallyNilpotent_iff_gelfandRadius_lt_one.mp h
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hr
  have hr₀ := (gelfandRadius_nonneg A).trans hr₁.le
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hr₁
  refine Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one hr₀ hr₂).mul_left C) ?_
  rw [Nat.cofinite_eq_atTop]
  unfold IsTopologicallyNilpotent at h
  have ht : Tendsto (fun k : ℕ ↦ Aᵀ ^ k * Q) atTop (𝓝 0) := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_pow,
      transpose_zero, zero_mul] using h.star.mul_const Q
  filter_upwards [ht.norm.eventually (gt_mem_nhds (by simp : ‖(0 : Matrix n n ℝ)‖ < 1))]
    with k hk
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hk.le).trans (hC k))

/-- For a Schur stable matrix, the Stein equation has a unique solution given by a series. -/
theorem IsSchurStable.stein_eq_iff (hA : A.IsSchurStable) (P Q : Matrix n n ℝ) :
    Aᵀ * P * A - P = -Q ↔ P = ∑' k : ℕ, Aᵀ ^ k * Q * A ^ k := by
  have hs := hA.summable_transpose_pow_mul_mul_pow Q
  let S := ∑' k : ℕ, Aᵀ ^ k * Q * A ^ k
  -- Removing the zeroth term amounts to multiplying the sum on the left and right.
  have hS : S - Aᵀ * S * A = Q := by
    rw [sub_eq_iff_eq_add]
    unfold S
    conv_lhs => rw [hs.tsum_eq_zero_add]
    rw [← hs.tsum_mul_left, ← (hs.mul_left Aᵀ).tsum_mul_right]
    simp only [pow_zero, one_mul, mul_one, pow_succ' Aᵀ, pow_succ A, mul_assoc]
  rw [← neg_sub, neg_inj]
  refine ⟨fun hP ↦ sub_eq_zero.mp ?_, fun h ↦ h.symm ▸ hS⟩
  -- The difference of any two solutions is fixed by the congruence.
  apply (isSchurStable_iff_isTopologicallyNilpotent.mp hA).eq_zero_of_star_mul_mul_eq
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul]
  exact (sub_eq_sub_iff_sub_eq_sub.mp (hP.trans hS.symm)).symm

/-- **Stein's theorem.** A real matrix is Schur stable if and only if every positive definite
right-hand side admits a positive definite solution of the Stein equation. -/
theorem isSchurStable_iff_forall_posDef_exists_posDef (A : Matrix n n ℝ) :
    A.IsSchurStable ↔
      ∀ Q : Matrix n n ℝ, Q.PosDef → ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P * A - P = -Q := by
  constructor
  · intro hA Q hQ
    have h := (hA.stein_eq_iff _ Q).mpr rfl
    refine ⟨_, ?_, h⟩
    have hpow := isSchurStable_iff_isTopologicallyNilpotent.mp hA
    apply hpow.posDef_of_posDef_sub_conjTranspose_mul_mul
    rw [conjTranspose_eq_transpose_of_trivial, ← neg_sub, h, neg_neg]
    exact hQ
  · intro h
    obtain ⟨P, hP, he⟩ := h 1 PosDef.one
    apply isSchurStable_iff_isTopologicallyNilpotent.mpr
    apply isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul hP.posSemidef
    rw [conjTranspose_eq_transpose_of_trivial, ← neg_sub, he, neg_neg]
    exact PosDef.one

end Matrix
