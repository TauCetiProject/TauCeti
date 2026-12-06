/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Trace estimates for changes of orthogonal projection

The trace of a block diagonal matrix against a change of projection is quadratic in the
projection displacement. For the trace of a product of two off-diagonal blocks, the change
is bounded by the displacement times the sizes of the off-diagonal blocks that contribute.
These dimension-independent bounds control the change of projection in the exponent of a
compressed determinant.

The application to principal minors of the reduced exponential is
`New.DiscreteSeries.exists_principalMinor_conj_reducedExp_eq_cexp` in `OneMinor.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries).
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The trace pairing is bounded by the product of the Frobenius norms. -/
theorem norm_trace_mul_le_frobenius (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    ‖(A * B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  simpa only [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_conjTranspose,
    frobenius_norm_conjTranspose] using norm_inner_le_norm (𝕜 := 𝕜) Aᴴ B

/-- Left multiplication by an orthogonal projection contracts the Frobenius norm. -/
theorem frobenius_norm_mul_left_le_of_isStarProjection
    (A : Matrix m n 𝕜) {P : Matrix m m 𝕜} (hP : IsStarProjection P) : ‖P * A‖ ≤ ‖A‖ := by
  classical
  have hsum : P * P + (1 - P) * (1 - P) = (1 : Matrix m m 𝕜) := by
    rw [hP.isIdempotentElem.eq, hP.one_sub.isIdempotentElem.eq]
    abel
  have hsplit : (P * A)ᴴ * (P * A) + ((1 - P) * A)ᴴ * ((1 - P) * A) = Aᴴ * A := by
    calc
      _ = Aᴴ * ((P * P + (1 - P) * (1 - P)) * A) := by
        simp only [conjTranspose_mul, hP.isSelfAdjoint.isHermitian.eq,
          hP.one_sub.isSelfAdjoint.isHermitian.eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = _ := by rw [hsum, Matrix.one_mul]
  have hsq := congrArg (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) hsplit
  simp only [trace_add, map_add, re_trace_conjTranspose_mul_self] at hsq
  nlinarith [sq_nonneg ‖(1 - P) * A‖, norm_nonneg (P * A), norm_nonneg A]

/-- Right multiplication by an orthogonal projection contracts the Frobenius norm. -/
theorem frobenius_norm_mul_right_le_of_isStarProjection
    (A : Matrix m n 𝕜) {P : Matrix n n 𝕜} (hP : IsStarProjection P) : ‖A * P‖ ≤ ‖A‖ := by
  rw [← frobenius_norm_conjTranspose (A * P), conjTranspose_mul,
    hP.isSelfAdjoint.isHermitian.eq, ← frobenius_norm_conjTranspose A]
  exact frobenius_norm_mul_left_le_of_isStarProjection Aᴴ hP

/-- If `D` commutes with the reference projection `P`, moving `P` to an idempotent
`Q` changes `tr(PD)` by at most `‖D‖ ‖Q - P‖²`, in the Frobenius norm. -/
theorem norm_trace_sub_mul_le_of_commute (P Q D : Matrix n n 𝕜)
    (hP : IsStarProjection P) (hQ : IsIdempotentElem Q) (hD : Commute P D) :
    ‖((Q - P) * D).trace‖ ≤ ‖D‖ * ‖Q - P‖ ^ 2 := by
  classical
  let E := Q - P
  let U : unitaryGroup n 𝕜 := ⟨2 * P - 1, hP.two_mul_sub_one_mem_unitary⟩
  have hE : E * E = Q + P - Q * P - P * Q := by
    simp only [E, sub_mul, mul_sub, hP.isIdempotentElem.eq, hQ.eq]
    abel
  have hEP : E * E * P = P - P * Q * P := by
    rw [hE]
    simp only [sub_mul, add_mul, Matrix.mul_assoc Q, hP.isIdempotentElem.eq]
    abel
  have hu : E * E * (U : Matrix n n 𝕜) = E * E * P + E * E * P - E * E := by
    dsimp [U]
    rw [two_mul, mul_sub, mul_add, mul_one]
  have hsplit : E = -(E * E * (U : Matrix n n 𝕜)) + P * Q * (1 - P) + (1 - P) * Q * P := by
    rw [hu, hEP, hE]
    dsimp [E]
    noncomm_ring
  have hz₁ : (P * Q * (1 - P) * D).trace = 0 := by
    rw [Matrix.mul_assoc (P * Q), Matrix.mul_assoc P, trace_mul_comm P,
      Matrix.mul_assoc Q, Matrix.mul_assoc (1 - P), ← hD.eq,
      ← Matrix.mul_assoc (1 - P), hP.one_sub_mul_self, zero_mul, mul_zero, trace_zero]
  have hz₂ : ((1 - P) * Q * P * D).trace = 0 := by
    rw [Matrix.mul_assoc ((1 - P) * Q), Matrix.mul_assoc (1 - P), trace_mul_comm (1 - P),
      Matrix.mul_assoc Q, hD.eq, Matrix.mul_assoc D,
      hP.mul_one_sub_self, mul_zero, mul_zero, trace_zero]
  have ht : (E * D).trace = -(E * (E * ((U : Matrix n n 𝕜) * D))).trace := by
    conv_lhs => rw [hsplit]
    simp only [add_mul, neg_mul, trace_add, trace_neg, hz₁, hz₂, add_zero]
    simp only [Matrix.mul_assoc]
  rw [ht, norm_neg]
  calc
    _ ≤ ‖E‖ * ‖E * ((U : Matrix n n 𝕜) * D)‖ := norm_trace_mul_le_frobenius _ _
    _ ≤ ‖E‖ * (‖E‖ * ‖(U : Matrix n n 𝕜) * D‖) := by
      gcongr
      exact frobenius_norm_mul _ _
    _ = ‖D‖ * ‖Q - P‖ ^ 2 := by
      rw [UnitaryGroup.frobenius_norm_mul_left]
      simp only [E]
      ring

variable [DecidableEq n]

/-- A crossing block of an orthogonal projection has Frobenius norm at most that of
its commutator with the matrix. -/
theorem frobenius_norm_mul_one_sub_le_norm_lie (P A : Matrix n n 𝕜) (hP : IsStarProjection P) :
    ‖P * A * (1 - P)‖ ≤ ‖⁅P, A⁆‖ := by
  have h : P * ⁅P, A⁆ = P * A * (1 - P) := by
    simp only [Ring.lie_def, mul_sub, mul_one, ← Matrix.mul_assoc, hP.isIdempotentElem.eq]
  rw [← h]
  exact frobenius_norm_mul_left_le_of_isStarProjection _ hP

/-- The difference of crossing blocks is bounded by twice the projection displacement
times the Frobenius norm of the matrix. -/
theorem frobenius_norm_mul_one_sub_sub_le (P Q A : Matrix n n 𝕜)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ‖Q * A * (1 - Q) - P * A * (1 - P)‖ ≤ 2 * ‖Q - P‖ * ‖A‖ := by
  have h : Q * A * (1 - Q) - P * A * (1 - P) = (Q - P) * (A * (1 - Q)) + (P * A) * (P - Q) := by
    noncomm_ring
  rw [h]
  calc
    _ ≤ ‖(Q - P) * (A * (1 - Q))‖ + ‖(P * A) * (P - Q)‖ := norm_add_le _ _
    _ ≤ ‖Q - P‖ * ‖A * (1 - Q)‖ + ‖P * A‖ * ‖P - Q‖ := by
      gcongr <;> apply frobenius_norm_mul
    _ ≤ ‖Q - P‖ * ‖A‖ + ‖A‖ * ‖P - Q‖ := by
      gcongr
      · exact A.frobenius_norm_mul_right_le_of_isStarProjection hQ.one_sub
      · exact A.frobenius_norm_mul_left_le_of_isStarProjection hP
    _ = _ := by rw [norm_sub_rev P Q]; ring

/-- Moving the cut in a quadratic crossing trace has an error controlled by the
projection displacement and the two commutators. All matrix norms are Frobenius norms. -/
theorem norm_trace_crossing_sub_le (P Q A B : Matrix n n 𝕜)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ‖(Q * A * (1 - Q) * B).trace - (P * A * (1 - P) * B).trace‖ ≤
      2 * ‖Q - P‖ * (‖A‖ * ‖⁅Q, B⁆‖ + ‖⁅P, A⁆‖ * ‖B‖) := by
  let X (R : Matrix n n 𝕜) := R * A * (1 - R)
  let Y (R : Matrix n n 𝕜) := (1 - R) * B * R
  have htrace {R : Matrix n n 𝕜} (hR : IsStarProjection R) :
      (X R * Y R).trace = (R * A * (1 - R) * B).trace := by
    have h : X R * Y R = (R * A * (1 - R) * B) * R := by
      simp only [X, Y, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - R) (1 - R),
        hR.one_sub.isIdempotentElem.eq]
    rw [h, trace_mul_comm _ R]
    simp only [← Matrix.mul_assoc, hR.isIdempotentElem.eq]
  have hY : ‖Y Q‖ ≤ ‖⁅Q, B⁆‖ := by
    have hlie : ⁅1 - Q, B⁆ = -⁅Q, B⁆ := by
      simp only [Ring.lie_def]
      noncomm_ring
    simpa only [Y, sub_sub_cancel, hlie, norm_neg] using
      frobenius_norm_mul_one_sub_le_norm_lie (1 - Q) B hQ.one_sub
  have hdY : ‖Y Q - Y P‖ ≤ 2 * ‖Q - P‖ * ‖B‖ := by
    simpa only [Y, sub_sub_cancel, sub_sub_sub_cancel_left, norm_sub_rev] using
      frobenius_norm_mul_one_sub_sub_le (1 - P) (1 - Q) B hP.one_sub hQ.one_sub
  rw [← htrace hQ, ← htrace hP, ← trace_sub]
  have hsplit : X Q * Y Q - X P * Y P = (X Q - X P) * Y Q + X P * (Y Q - Y P) := by
    noncomm_ring
  rw [hsplit, trace_add]
  calc
    _ ≤ ‖((X Q - X P) * Y Q).trace‖ + ‖(X P * (Y Q - Y P)).trace‖ := norm_add_le _ _
    _ ≤ ‖X Q - X P‖ * ‖Y Q‖ + ‖X P‖ * ‖Y Q - Y P‖ := by
      gcongr <;> apply norm_trace_mul_le_frobenius
    _ ≤ (2 * ‖Q - P‖ * ‖A‖) * ‖⁅Q, B⁆‖ + ‖⁅P, A⁆‖ * (2 * ‖Q - P‖ * ‖B‖) :=
      add_le_add
        (mul_le_mul (frobenius_norm_mul_one_sub_sub_le P Q A hP hQ) hY
          (norm_nonneg _) (by positivity))
        (mul_le_mul (frobenius_norm_mul_one_sub_le_norm_lie P A hP) hdY
          (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- If both matrices have Frobenius norm at most `δ` and their commutators with `P`
have norm at most `ζ`, the change of a crossing trace is at most
`4δ‖Q - P‖(ζ + δ‖Q - P‖)`. -/
theorem norm_trace_crossing_sub_le_of_le (P Q A B : Matrix n n 𝕜)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) {δ ζ : ℝ}
    (hA : ‖A‖ ≤ δ) (hB : ‖B‖ ≤ δ) (hPA : ‖⁅P, A⁆‖ ≤ ζ) (hPB : ‖⁅P, B⁆‖ ≤ ζ) :
    ‖(Q * A * (1 - Q) * B).trace - (P * A * (1 - P) * B).trace‖ ≤
      4 * δ * ‖Q - P‖ * (ζ + δ * ‖Q - P‖) := by
  have hcomm : ‖⁅Q, B⁆‖ ≤ ζ + 2 * ‖Q - P‖ * δ := by
    have heq : ⁅Q, B⁆ = ⁅P, B⁆ + ((Q - P) * B - B * (Q - P)) := by
      simp only [Ring.lie_def]
      noncomm_ring
    rw [heq]
    calc
      _ ≤ ‖⁅P, B⁆‖ + (‖(Q - P) * B‖ + ‖B * (Q - P)‖) := norm_add_le_of_le le_rfl (norm_sub_le ..)
      _ ≤ ζ + (‖Q - P‖ * δ + δ * ‖Q - P‖) := by
        gcongr
        · exact (frobenius_norm_mul _ _).trans (by gcongr)
        · exact (frobenius_norm_mul _ _).trans (by gcongr)
      _ = _ := by ring
  have hδ : 0 ≤ δ := (norm_nonneg A).trans hA
  have hζ : 0 ≤ ζ := (norm_nonneg _).trans hPA
  refine (norm_trace_crossing_sub_le P Q A B hP hQ).trans ?_
  calc
    _ ≤ 2 * ‖Q - P‖ * (δ * (ζ + 2 * ‖Q - P‖ * δ) + ζ * δ) := by gcongr
    _ = _ := by ring

/-- Conjugating a matrix by a unitary moves it by the Frobenius norm of the commutator.
In particular this computes the displacement when the matrix is an orthogonal projection. -/
theorem UnitaryGroup.frobenius_norm_conj_sub_eq_norm_lie (U : unitaryGroup n 𝕜) (P : Matrix n n 𝕜) :
    ‖(U : Matrix n n 𝕜) * P * (U : Matrix n n 𝕜)ᴴ - P‖ = ‖⁅P, (U : Matrix n n 𝕜)⁆‖ := by
  have hU : (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 :=
    (mem_unitaryGroup_iff.mp U.property)
  have heq : (U : Matrix n n 𝕜) * P * (U : Matrix n n 𝕜)ᴴ - P =
      ⁅(U : Matrix n n 𝕜), P⁆ * (U : Matrix n n 𝕜)ᴴ := by
    rw [Ring.lie_def, sub_mul, Matrix.mul_assoc P, hU, mul_one]
  rw [heq, ← star_eq_conjTranspose, ← UnitaryGroup.inv_val,
    UnitaryGroup.frobenius_norm_mul_right]
  simp only [Ring.lie_def, norm_sub_rev]

end Matrix
