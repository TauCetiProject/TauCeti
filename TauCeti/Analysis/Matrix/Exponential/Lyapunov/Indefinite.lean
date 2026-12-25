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
import TauCeti.LinearAlgebra.Eigenspace.Matrix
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
no eigenvalue on the imaginary axis, and the inertia theorem of Ostrowski and Schneider
(`ContinuousLinearMap.hasLyapunovForm_iff_forall_eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul`)
gives a symmetric `P` for which `Q = Bᵀ * P + P * B` is positive definite. This is the equation
with `c = 2 * s`. If `v + i w` is an eigenvector of `A` for `μ`, then the sum of the values of the
form of `Q` at `v` and `w` is `2 * (re μ - s)` times the sum of those of `P`, so `P` is positive at
`v` or at `w`.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, second
  edition, Texts in Applied Mathematics 6, Springer, 1998, Proposition 5.8.5.
* A. Ostrowski and H. Schneider, *Some theorems on the inertia of general matrices*, J. Math. Anal.
  Appl. **4** (1962), 72–84.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n]

/-- If no eigenvalue of the real matrix `A` has real part `s`, then some symmetric `P` makes the
quadratic form `x ↦ ((A - s • 1) *ᵥ x) ⬝ᵥ P *ᵥ x` positive at every nonzero vector. This is the
matrix form of the Ostrowski–Schneider theorem for `A - s • 1`. -/
private theorem exists_isSymm_forall_pos_of_re_ne [DecidableEq n] {A : Matrix n n ℝ} {s : ℝ}
    (hs : ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re ≠ s) :
    ∃ P : Matrix n n ℝ, P.IsSymm ∧
      ∀ x, x ≠ 0 → 0 < ((A - s • (1 : Matrix n n ℝ)) *ᵥ x) ⬝ᵥ P *ᵥ x := by
  obtain ⟨S, hS, κ, hκ, hκS⟩ := ContinuousLinearMap.hasLyapunovForm_iff.1 <|
    (ContinuousLinearMap.hasLyapunovForm_iff_forall_eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul
      (A := toEuclideanCLM (𝕜 := ℝ) (A - s • 1))).2 fun ω v w hv hw ↦ by
    -- Otherwise `v + i w` is an eigenvector of `A` for `s + i ω`.
    replace hv := congrArg WithLp.ofLp hv
    replace hw := congrArg WithLp.ofLp hw
    rw [ofLp_toEuclideanCLM, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add'] at hv hw
    by_contra h
    refine hs ⟨s, ω⟩ (mem_spectrum_iff_exists_mulVec_eq_smul.2
      ⟨fun i ↦ ⟨v.ofLp i, w.ofLp i⟩, fun h0 ↦ h ⟨?_, ?_⟩,
        map_ofReal_mulVec_eq_smul_iff.2 ⟨?_, hw⟩⟩) rfl
    · ext i
      exact congrArg Complex.re (congrFun h0 i)
    · ext i
      exact congrArg Complex.im (congrFun h0 i)
    · simpa [sub_eq_add_neg] using hv
  refine ⟨(toEuclideanCLM (n := n) (𝕜 := ℝ)).symm S, ?_, fun x hx ↦ ?_⟩
  · have h : IsSelfAdjoint ((toEuclideanCLM (n := n) (𝕜 := ℝ)).symm S) :=
      hS.isSelfAdjoint.map (toEuclideanCLM (n := n) (𝕜 := ℝ)).symm
    rwa [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have hx' : WithLp.toLp 2 x ≠ 0 := by simpa using hx
    have h := hκS (WithLp.toLp 2 x)
    rw [hS.apply_clm, ← (toEuclideanCLM (n := n) (𝕜 := ℝ)).apply_symm_apply S,
      inner_toEuclideanCLM, ofLp_toEuclideanCLM] at h
    exact (by positivity : 0 < κ * ‖WithLp.toLp 2 x‖ ^ 2).trans_le h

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
  obtain ⟨P, hP, hpos⟩ := exists_isSymm_forall_pos_of_re_ne (A := A) (s := s)
    fun ν hν h ↦ hs ⟨ν, hν, h⟩
  refine ⟨P, 2 * s, (A - s • 1)ᵀ * P + P * (A - s • 1), hP, by positivity,
    .of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_mul,
      transpose_mul, transpose_transpose, hP.eq, add_comm]
  · have h := hpos x hx
    rw [star_trivial, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec x (A - s • 1)ᵀ, vecMul_transpose, hP.dotProduct_mulVec_comm (x := x)]
    exact add_pos h h
  · simp only [transpose_sub, transpose_smul, transpose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  · -- The form of `P` is positive at the real or the imaginary part of an eigenvector for `μ`.
    obtain ⟨z, hz0, hz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hμ
    obtain ⟨hv, hw⟩ := map_ofReal_mulVec_eq_smul_iff.1 hz
    set v : n → ℝ := fun i ↦ (z i).re
    set w : n → ℝ := fun i ↦ (z i).im
    have hsum : ((A - s • (1 : Matrix n n ℝ)) *ᵥ v) ⬝ᵥ P *ᵥ v +
        ((A - s • (1 : Matrix n n ℝ)) *ᵥ w) ⬝ᵥ P *ᵥ w =
          (μ.re - s) * (v ⬝ᵥ P *ᵥ v + w ⬝ᵥ P *ᵥ w) := by
      simp only [sub_mulVec, smul_mulVec, one_mulVec, hv, hw, sub_dotProduct, add_dotProduct,
        smul_dotProduct, smul_eq_mul, hP.dotProduct_mulVec_comm (x := w) (y := v)]
      ring
    have hnonneg (x : n → ℝ) : 0 ≤ ((A - s • (1 : Matrix n n ℝ)) *ᵥ x) ⬝ᵥ P *ᵥ x := by
      obtain rfl | hx := eq_or_ne x 0
      · simp
      · exact (hpos x hx).le
    have hvw : v ≠ 0 ∨ w ≠ 0 := by
      by_contra! h
      exact hz0 (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
    have hlt : 0 < (μ.re - s) * (v ⬝ᵥ P *ᵥ v + w ⬝ᵥ P *ᵥ w) := by
      rw [← hsum]
      obtain h | h := hvw
      · exact add_pos_of_pos_of_nonneg (hpos v h) (hnonneg w)
      · exact add_pos_of_nonneg_of_pos (hnonneg v) (hpos w h)
    by_contra! hneg
    nlinarith [hneg v, hneg w]

end Matrix
