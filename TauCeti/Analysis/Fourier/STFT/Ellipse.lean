/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.DilationChirp
import TauCeti.Analysis.Matrix.LDL

/-!
# Concentration on ellipses in the time-frequency plane

A nondegenerate open ellipse in the plane is a set `{w | Q (w - u) < r}` for a positive definite
quadratic form `Q`, a center `u` and a level `r > 0`. The Cholesky factorization of the matrix of
`Q` writes `Q` as a positive multiple of the squared Euclidean norm composed with the inverse of a
lower triangular map

    S(x, ω) = (x / a, a ω + b x / a),    a > 0,

which preserves area. The ellipse is therefore `u + S B_R` for a centered disk `B_R`, and the
concentration operator on the ellipse is unitarily conjugate to the one on the disk. The window on
the ellipse is the transformed window `U g`, where `U f(t) = √a e(b t²/2) f(a t)`.

The plane is the product `ℝ × ℝ`, whose norm in Mathlib is the supremum norm. Disks use the
Euclidean norm `‖WithLp.toLp 2 z‖`.

## Main declarations

* `QuadraticMap.PosDef.exists_dilationShear_apply_eq`: the factorization of a positive definite
  form.
* `QuadraticMap.PosDef.exists_setOf_sub_lt_eq_vadd_image`: every nondegenerate open ellipse is
  `u + S B_R`.
* `QuadraticMap.PosDef.exists_concentration_setOf_sub_lt_eq`: concentration on an ellipse is
  unitarily conjugate to concentration on a disk.

## References

* Ingrid Daubechies, [*Time-frequency localization operators: a geometric phase space
  approach*](https://sites.math.duke.edu/~ingrid/publications/ieee34-1988.pdf), IEEE Trans. Inform.
  Theory 34 (1988), §V.B, pp. 611–612, for ellipses with axes parallel to the coordinate axes.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped Matrix Pointwise

namespace TauCeti.TimeFrequencyAnalysis

/-- **Factorization of a positive definite form on the plane.** After a lower triangular
area-preserving change of coordinates, a positive definite quadratic form is a positive multiple of
the squared Euclidean norm. -/
theorem _root_.QuadraticMap.PosDef.exists_dilationShear_apply_eq {Q : QuadraticForm ℝ (ℝ × ℝ)}
    (hQ : Q.PosDef) :
    ∃ (a : ℝ) (ha : 0 < a) (b κ : ℝ), 0 < κ ∧
      ∀ z, Q (dilationShear a b ha.ne' z) = κ * ‖WithLp.toLp 2 z‖ ^ 2 := by
  -- Take the Cholesky factor `B` of the matrix of `Q` with the frequency as first coordinate.
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ := (LinearEquiv.finTwoArrow ℝ ℝ).trans (.prodComm ℝ ℝ ℝ)
  have hQe : (Q.comp e.toLinearMap).PosDef := fun v hv ↦ hQ _ (e.map_ne_zero_iff.2 hv)
  obtain ⟨B, hU, hpos, hB⟩ :=
    (QuadraticForm.posDef_toMatrix' hQe).exists_isUpperTriangular_conjTranspose_mul_self_eq
  have h10 : B 1 0 = 0 := hU (by simp)
  have hform (x y : ℝ) : Q (x, y) = (B 0 0 * y + B 0 1 * x) ^ 2 + (B 1 1 * x) ^ 2 := by
    have h : Q.comp e.toLinearMap ![y, x] = ![y, x] ⬝ᵥ (Bᴴ * B) *ᵥ ![y, x] := by
      rw [hB, ← Matrix.toLinearMap₂'_apply', QuadraticForm.toMatrix',
        Matrix.toLinearMap₂'_toMatrix', QuadraticMap.associated_eq_self_apply]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    simpa [e, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, sq] using h
  have h00 := hpos 0
  have h11 := hpos 1
  have ha : 0 < √(B 1 1 / B 0 0) := Real.sqrt_pos.2 (by positivity)
  have ha2 : √(B 1 1 / B 0 0) ^ 2 = B 1 1 / B 0 0 := Real.sq_sqrt (by positivity)
  generalize √(B 1 1 / B 0 0) = a at ha ha2
  refine ⟨a, ha, -B 0 1 / B 0 0, B 0 0 * B 1 1, by positivity, fun ⟨x, ω⟩ ↦ ?_⟩
  rw [dilationShear_apply, hform, WithLp.prod_norm_sq_eq_of_L2]
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, WithLp.toLp_fst, WithLp.toLp_snd]
  have h₁ : B 0 0 * (a * ω + -B 0 1 / B 0 0 * a⁻¹ * x) + B 0 1 * (a⁻¹ * x) = B 0 0 * (a * ω) := by
    field_simp
    ring
  rw [h₁, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, ha2]
  field_simp
  ring

/-- **Every nondegenerate open ellipse is a translated triangular image of a disk.** For a positive
definite form `Q`, a center `u` and a level `r > 0`, the ellipse `{w | Q (w - u) < r}` is
`u + S B_R` for a lower triangular area-preserving map `S` and a centered disk of radius `R > 0`. -/
theorem _root_.QuadraticMap.PosDef.exists_setOf_sub_lt_eq_vadd_image {Q : QuadraticForm ℝ (ℝ × ℝ)}
    (hQ : Q.PosDef) (u : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ (a : ℝ) (ha : 0 < a) (b R : ℝ), 0 < R ∧ {w | Q (w - u) < r} =
      u +ᵥ dilationShear a b ha.ne' '' {z | ‖WithLp.toLp 2 z‖ < R} := by
  obtain ⟨a, ha, b, κ, hκ, h⟩ := hQ.exists_dilationShear_apply_eq
  refine ⟨a, ha, b, √(r / κ), Real.sqrt_pos.2 (by positivity), ?_⟩
  ext w
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    ContinuousLinearEquiv.image_eq_preimage_symm, Set.mem_preimage, Set.mem_ofPred_eq,
    Set.mem_ofPred_eq, Real.lt_sqrt (norm_nonneg _), lt_div_iff₀' hκ, ← h,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **Concentration on an ellipse is unitarily conjugate to concentration on a disk.** The ellipse
`{w | Q (w - u) < r}` is `u + S B_R` as in
`QuadraticMap.PosDef.exists_setOf_sub_lt_eq_vadd_image`, and for every window `g` the concentration
operator on the ellipse with the window `U g` is the conjugate by `π(u) U` of the concentration
operator on the disk `B_R` with the window `g`. -/
theorem _root_.QuadraticMap.PosDef.exists_concentration_setOf_sub_lt_eq
    {Q : QuadraticForm ℝ (ℝ × ℝ)} (hQ : Q.PosDef) (u : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ (a : ℝ) (ha : 0 < a) (b R : ℝ), 0 < R ∧
      {w | Q (w - u) < r} = u +ᵥ dilationShear a b ha.ne' '' {z | ‖WithLp.toLp 2 z‖ < R} ∧
      ∀ (hΩ : MeasurableSet {w | Q (w - u) < r})
        (hD : MeasurableSet {z : ℝ × ℝ | ‖WithLp.toLp 2 z‖ < R}) (g : Lp ℂ 2 (volume : Measure ℝ)),
        concentration (dilationChirp a b ha g) hΩ =
          (shift u).toContinuousLinearMap ∘L
            (dilationChirp a b ha).conjStarAlgEquiv (concentration g hD) ∘L
              (shift u).toContinuousLinearMap.adjoint := by
  obtain ⟨a, ha, b, R, hR, h⟩ := hQ.exists_setOf_sub_lt_eq_vadd_image u hr
  refine ⟨a, ha, b, R, hR, h, fun hΩ hD g ↦ ?_⟩
  simp only [h]
  exact concentration_dilationChirp a b ha u g hD

end TauCeti.TimeFrequencyAnalysis
