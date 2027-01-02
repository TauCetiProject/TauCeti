/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Hyperbolic
import TauCeti.Analysis.Matrix.Exponential.Lyapunov.Basic
import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Lyapunov
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# An indefinite Lyapunov equation

Let `A` be a real square matrix with a complex eigenvalue of positive real part. Then there are a
symmetric matrix `P`, a real `c > 0` and a positive definite matrix `Q` with
`Aᵀ * P + P * A = c • P + Q`, and `P` is positive at some vector
(`Matrix.exists_lyapunov_eq_smul_add_of_re_pos`). The quadratic form of `P` is the function used
to prove instability from the linearization: along solutions of `x' = A x` its derivative is
`c` times its value plus a positive definite form.

Let `μ` be an eigenvalue of `A` with positive real part. Since `A` has finitely many eigenvalues,
there is `s` with `0 < s < re μ` that is not the real part of an eigenvalue. So `B = A - s • 1` has
no eigenvalue on the imaginary axis, and the inertia theorem of Ostrowski and Schneider, in its
matrix form `Matrix.exists_isSymm_and_lyapunov_posDef_iff_re_ne_zero`, gives a symmetric `P` for
which `Q = Bᵀ * P + P * B` is positive definite. This is the equation with `c = 2 * s`. If
`v + i w` is an eigenvector of `A` for `μ`, then the sum of the values of the form of `Q` at `v`
and `w` is `2 * (re μ - s)` times the sum of those of `P`, so `P` is positive at `v` or at `w`.

Conversely, suppose every eigenvalue of `A` has real part less than `c / 2`, as is the case when
`c > 0` and no eigenvalue has positive real part. Then `A - (c / 2) • 1` is Hurwitz, and `-P` solves
its Lyapunov equation with right side `-Q`. So `P` is negative definite
(`Matrix.posDef_neg_of_lyapunov_eq_smul_add`), and it is positive at no vector.

## Main results

* `Matrix.exists_isSymm_and_lyapunov_posDef_iff_re_ne_zero`: some symmetric `P` makes
  `Aᵀ * P + P * A` positive definite if and only if no eigenvalue of the real matrix `A` lies on
  the imaginary axis. The existence half is the operator theorem
  `ContinuousLinearMap.hasLyapunovForm_iff_forall_eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul`.
* `Matrix.exists_lyapunov_eq_smul_add_of_re_pos`: the indefinite Lyapunov equation for a real
  matrix with an eigenvalue of positive real part.
* `Matrix.posDef_neg_of_lyapunov_eq_smul_add`: if every eigenvalue of `A` has real part less than
  `c / 2`, then every solution `P` of `Aᵀ * P + P * A = c • P + Q` with `Q` positive definite is
  negative definite.
* `Matrix.exists_re_pos_iff_exists_lyapunov_eq_smul_add`: the indefinite Lyapunov equation has a
  solution as above if and only if `A` has an eigenvalue of positive real part.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, second
  edition, Texts in Applied Mathematics 6, Springer, 1998, Proposition 5.8.5.
* A. Ostrowski and H. Schneider, *Some theorems on the inertia of general matrices*, J. Math. Anal.
  Appl. **4** (1962), 72–84.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n]

/-- **The Ostrowski–Schneider theorem for real matrices.** Some symmetric `P` makes
`Aᵀ * P + P * A` positive definite if and only if no complex eigenvalue of the real matrix `A`
lies on the imaginary axis. -/
theorem exists_isSymm_and_lyapunov_posDef_iff_re_ne_zero [DecidableEq n] (A : Matrix n n ℝ) :
    (∃ P : Matrix n n ℝ, P.IsSymm ∧ (Aᵀ * P + P * A).PosDef) ↔
      ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re ≠ 0 := by
  rw [Complex.coe_algebraMap]
  constructor
  · rintro ⟨P, -, hQ⟩ μ hμ hre
    -- The Lyapunov form of `P` vanishes at an eigenvector for an eigenvalue with zero real part.
    obtain ⟨z, hz0, hz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hμ
    have h := re_star_dotProduct_lyapunov_mulVec (P.map ((↑) : ℝ → ℂ)) hz
    rw [add_eq_zero_iff_eq_neg.1 (TauCeti.Matrix.map_ofReal_lyapunov_iff.2
      (neg_neg (Aᵀ * P + P * A)).symm), Matrix.map_neg _ Complex.ofReal_neg, neg_neg,
      RCLike.re_to_complex, RCLike.re_to_complex, hre, mul_zero, zero_mul] at h
    exact (Complex.pos_iff.1 (hQ.map_ofReal.dotProduct_mulVec_pos hz0)).1.ne' h
  · intro hs
    obtain ⟨S, hS, κ, hκ, hκS⟩ := ContinuousLinearMap.hasLyapunovForm_iff.1 <|
      (ContinuousLinearMap.hasLyapunovForm_iff_forall_eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul
        (A := toEuclideanCLM (𝕜 := ℝ) A)).2 fun ω v w hv hw ↦ by
      -- Otherwise `v + i w` is an eigenvector of `A` for `i ω`.
      replace hv := congrArg WithLp.ofLp hv
      replace hw := congrArg WithLp.ofLp hw
      rw [ofLp_toEuclideanCLM] at hv hw
      by_contra h
      refine hs ⟨0, ω⟩ (mem_spectrum_iff_exists_mulVec_eq_smul.2
        ⟨fun i ↦ ⟨v.ofLp i, w.ofLp i⟩, fun h0 ↦ h ⟨?_, ?_⟩,
          map_ofReal_mulVec_eq_smul_iff.2 ⟨?_, ?_⟩⟩) rfl
      · ext i
        exact congrArg Complex.re (congrFun h0 i)
      · ext i
        exact congrArg Complex.im (congrFun h0 i)
      · simpa using hv
      · simpa using hw
    set P := (toEuclideanCLM (n := n) (𝕜 := ℝ)).symm S
    have hP : P.IsSymm := by
      have h : IsSelfAdjoint P := hS.isSelfAdjoint.map (toEuclideanCLM (n := n) (𝕜 := ℝ)).symm
      rwa [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    refine ⟨P, hP, .of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_⟩
    · rw [isHermitian_iff_isSymm, IsSymm, transpose_add, transpose_mul, transpose_mul,
        transpose_transpose, hP.eq, add_comm]
    · have hx' : WithLp.toLp 2 x ≠ 0 := by simpa using hx
      have h := hκS (WithLp.toLp 2 x)
      rw [hS.apply_clm, ← (toEuclideanCLM (n := n) (𝕜 := ℝ)).apply_symm_apply S,
        inner_toEuclideanCLM, ofLp_toEuclideanCLM] at h
      have hpos := (by positivity : 0 < κ * ‖WithLp.toLp 2 x‖ ^ 2).trans_le h
      rw [star_trivial, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec x Aᵀ, vecMul_transpose, hP.dotProduct_mulVec_comm (x := x)]
      exact add_pos hpos hpos

/-- **An indefinite Lyapunov equation.** If the real matrix `A` has a complex eigenvalue with
positive real part, then there are a symmetric matrix `P`, a real `c > 0` and a positive definite
matrix `Q` with `Aᵀ * P + P * A = c • P + Q`, and `P` is positive at some vector. -/
theorem exists_lyapunov_eq_smul_add_of_re_pos [DecidableEq n] (A : Matrix n n ℝ)
    (hA : ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re) :
    ∃ (P : Matrix n n ℝ) (c : ℝ) (Q : Matrix n n ℝ), P.IsSymm ∧ 0 < c ∧ Q.PosDef ∧
      Aᵀ * P + P * A = c • P + Q ∧ ∃ x, 0 < x ⬝ᵥ P *ᵥ x := by
  obtain ⟨μ, hμ, hμre⟩ := hA
  obtain ⟨s, ⟨hs0, hsμ⟩, hs⟩ := (Set.Ioo_infinite hμre).exists_notMem_finite
    ((finite_spectrum (A.map (algebraMap ℝ ℂ))).image Complex.re)
  -- `A - s • 1` has no eigenvalue on the imaginary axis.
  obtain ⟨P, hP, hQ⟩ := (exists_isSymm_and_lyapunov_posDef_iff_re_ne_zero
    (A - s • 1)).2 fun ν hν hre ↦ by
    rw [map_sub_smul_one, ← Algebra.algebraMap_eq_smul_one, ← spectrum.sub_singleton_eq] at hν
    obtain ⟨ν', hν', _, rfl, rfl⟩ := hν
    exact hs ⟨ν', hν', by simpa [sub_eq_zero] using hre⟩
  set Q := (A - s • 1)ᵀ * P + P * (A - s • 1)
  have h : Aᵀ * P + P * A = (2 * s) • P + Q := by
    simp only [Q, transpose_sub, transpose_smul, transpose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  refine ⟨P, 2 * s, Q, hP, by positivity, hQ, h, ?_⟩
  -- The form of `P` is positive at the real or the imaginary part of an eigenvector for `μ`.
  rw [Complex.coe_algebraMap] at hμ
  obtain ⟨z, hz0, hz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hμ
  have hR : ((2 * s) • P + Q).IsHermitian :=
    isHermitian_iff_isSymm.2 ((hP.smul _).add (isHermitian_iff_isSymm.1 hQ.isHermitian))
  have hre := re_star_dotProduct_lyapunov_mulVec (P.map ((↑) : ℝ → ℂ)) hz
  rw [add_eq_zero_iff_eq_neg.1 (TauCeti.Matrix.map_ofReal_lyapunov_iff.2 (by rw [neg_neg, h])),
    Matrix.map_neg _ Complex.ofReal_neg, neg_neg, dotProduct_map_ofReal_mulVec hR,
    dotProduct_map_ofReal_mulVec (isHermitian_iff_isSymm.2 hP)] at hre
  have hq := hQ.map_ofReal.dotProduct_mulVec_pos hz0
  rw [dotProduct_map_ofReal_mulVec hQ.isHermitian, Complex.zero_lt_real] at hq
  simp only [RCLike.re_to_complex, Complex.ofReal_re, add_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hre
  by_contra! hneg
  nlinarith [hneg fun i ↦ (z i).re, hneg fun i ↦ (z i).im]

/-- If every complex eigenvalue of the real matrix `A` has real part less than `c / 2` and `Q` is
positive definite, then every solution `P` of `Aᵀ * P + P * A = c • P + Q` is negative definite; in
particular it is symmetric, although that is not assumed. -/
theorem posDef_neg_of_lyapunov_eq_smul_add [DecidableEq n] {A P Q : Matrix n n ℝ} {c : ℝ}
    (hA : ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < c / 2) (hQ : Q.PosDef)
    (h : Aᵀ * P + P * A = c • P + Q) : (-P).PosDef := by
  refine (isHurwitz_sub_smul_one_iff.2 hA).posDef_of_lyapunov_eq_neg hQ ?_
  simp only [transpose_sub, transpose_smul, transpose_one, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul]
  linear_combination (norm := module) -h

/-- **The indefinite Lyapunov equation characterizes an eigenvalue of positive real part.** The
real matrix `A` has a complex eigenvalue with positive real part if and only if
`Aᵀ * P + P * A = c • P + Q` for some symmetric matrix `P` that is positive at some vector, some
`c > 0` and some positive definite matrix `Q`. -/
theorem exists_re_pos_iff_exists_lyapunov_eq_smul_add [DecidableEq n] (A : Matrix n n ℝ) :
    (∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re) ↔
      ∃ (P : Matrix n n ℝ) (c : ℝ) (Q : Matrix n n ℝ), P.IsSymm ∧ 0 < c ∧ Q.PosDef ∧
        Aᵀ * P + P * A = c • P + Q ∧ ∃ x, 0 < x ⬝ᵥ P *ᵥ x := by
  refine ⟨exists_lyapunov_eq_smul_add_of_re_pos A, ?_⟩
  rintro ⟨P, c, Q, -, hc, hQ, h, x, hx⟩
  by_contra! hA
  have hP := posDef_neg_of_lyapunov_eq_smul_add (fun μ hμ ↦ (hA μ hμ).trans_lt (half_pos hc)) hQ h
  have := hP.posSemidef.dotProduct_mulVec_nonneg x
  rw [star_trivial, neg_mulVec, dotProduct_neg] at this
  linarith

end Matrix
