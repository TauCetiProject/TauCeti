/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.AffineInvariantDistance
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.WeightedGeometricMean

/-!
# Nonpositive curvature of the positive definite cone

The cone of positive definite matrices with the affine-invariant distance `δ = Matrix.riemDist`
is nonpositively curved in the sense of Alexandrov: along the geodesic `t ↦ A #ₜ B` the squared
distance from any third point `C` lies below its Euclidean value,

`δ(C, A #ₜ B)² ≤ (1 - t) δ(C, A)² + t δ(C, B)² - t (1 - t) δ(A, B)²` for `t ∈ [0, 1]`

(`Matrix.riemDist_wgm_sq_le`, the **semiparallelogram law**). In Euclidean space this is an
equality for the point `(1 - t) a + t b` of the segment from `a` to `b`. The inequality is the
starting point of the theory of barycenters on the cone: it makes `X ↦ δ(C, X)²` strongly convex
along geodesics.

The proof moves `A #ₜ B` to the identity by a congruence. With `P = A^(-1/2) B A^(-1/2)` and
`Y = P^(t/2) A^(1/2)`, the congruence `X ↦ Yᴴ X Y` maps `1`, `P^(-t)` and `P^(1-t)` to `A #ₜ B`,
`A` and `B`, and `δ` is invariant under it (`Matrix.riemDist_conjTranspose_mul_mul`). The
logarithms of `P^(-t)` and `P^(1-t)` are `-t L` and `(1 - t) L` for `L = log P`, so the identity is
the point `(1 - t) (-t L) + t ((1 - t) L) = 0` of the segment between them in logarithmic
coordinates, and the distance between them is `δ(A, B) = ‖L‖_F`. The exponential metric increasing
property `‖log X - log Z‖_F ≤ δ(X, Z)` (`Matrix.frobenius_norm_cfc_log_sub_cfc_log_le_riemDist`)
bounds `δ(C, A)` and `δ(C, B)` from below by Frobenius distances of logarithms, while `δ(C, 1)` is
the Frobenius norm of the logarithm. The claim then follows from the Euclidean identity for the
Frobenius inner product.

## References

* J. Jost, *Nonpositive Curvature: Geometric and Analytic Aspects*, Lectures in Mathematics ETH
  Zürich, Birkhäuser (1997), Definition 2.3.1, p. 54.
* R. Bhatia, *Positive Definite Matrices*, Princeton University Press (2007), Section 6.1.
-/

public section

open NormedSpace
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The weighted geometric mean `A #ₜ B`, `A` and `B` are simultaneously congruent to `1`,
`P^(-t)` and `P^(1-t)` for `P = A^(-1/2) B A^(-1/2)`, by the congruence with
`Y = P^(t/2) A^(1/2)`. -/
private theorem exists_isUnit_conjTranspose_mul_eq_wgm {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (t : ℝ) :
    ∃ Y : Matrix n n 𝕜, IsUnit Y ∧ Yᴴ * Y = TauCeti.wgm t A B ∧
      Yᴴ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) ^ (-t) * Y = A ∧
      Yᴴ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) ^ (1 - t) * Y = B := by
  set S := CFC.sqrt A
  have hS : S.PosDef := isStrictlyPositive_iff_posDef.1 (hA.isStrictlyPositive.sqrt A)
  have hdetS := (isUnit_iff_isUnit_det S).1 hS.isUnit
  set P := S⁻¹ * B * S⁻¹
  have hPs := (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB).isStrictlyPositive
  -- Products of real powers of `P` add their exponents.
  have hmul (x y z : ℝ) : P ^ x * P ^ y * P ^ z = P ^ (x + y + z) := by
    rw [CFC.rpow_add hPs.isUnit, CFC.rpow_add hPs.isUnit]
  set F := P ^ (t / 2)
  have hF : F.PosDef := isStrictlyPositive_iff_posDef.1 (hPs.rpow P _)
  have hYh : (F * S)ᴴ = S * F := by rw [conjTranspose_mul, hF.isHermitian.eq, hS.isHermitian.eq]
  refine ⟨F * S, hF.isUnit.mul hS.isUnit, ?_, ?_, ?_⟩
  · have hFF : F * F = P ^ t := by rw [← CFC.rpow_add hPs.isUnit, add_halves]
    calc (F * S)ᴴ * (F * S) = S * (F * F) * S := by simp only [hYh, Matrix.mul_assoc]
      _ = TauCeti.wgm t A B := by
          rw [hFF, TauCeti.wgm_eq_sqrt_mul_rpow_mul_sqrt t hB.posSemidef.nonneg,
            ← nonsing_inv_eq_ringInverse]
  · have h := hmul (t / 2) (-t) (t / 2)
    rw [show t / 2 + -t + t / 2 = 0 by ring, CFC.rpow_zero P] at h
    calc (F * S)ᴴ * P ^ (-t) * (F * S) = S * (F * P ^ (-t) * F) * S := by
          simp only [hYh, Matrix.mul_assoc]
      _ = A := by rw [h, Matrix.mul_one, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  · have h := hmul (t / 2) (1 - t) (t / 2)
    rw [show t / 2 + (1 - t) + t / 2 = 1 by ring, CFC.rpow_one P] at h
    calc (F * S)ᴴ * P ^ (1 - t) * (F * S) = S * (F * P ^ (1 - t) * F) * S := by
          simp only [hYh, Matrix.mul_assoc]
      _ = B := by
          rw [h]
          simp only [P, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hdetS,
            nonsing_inv_mul _ hdetS, Matrix.mul_one]

/-- **The semiparallelogram law**: for positive definite `A`, `B`, `C` and `t ∈ [0, 1]`,
`δ(C, A #ₜ B)² ≤ (1 - t) δ(C, A)² + t δ(C, B)² - t (1 - t) δ(A, B)²`. The cone of positive definite
matrices with the affine-invariant distance is nonpositively curved. -/
theorem riemDist_wgm_sq_le {A B C : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hC : C.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    riemDist C (TauCeti.wgm t A B) ^ 2 ≤
      (1 - t) * riemDist C A ^ 2 + t * riemDist C B ^ 2 - t * (1 - t) * riemDist A B ^ 2 := by
  -- The congruence `X ↦ Yᴴ X Y` maps `1`, `P^(-t)` and `P^(1-t)` to `A #ₜ B`, `A` and `B`.
  obtain ⟨Y, hYu, hX, hXA, hXB⟩ := exists_isUnit_conjTranspose_mul_eq_wgm hA hB t
  rw [← Matrix.mul_one Yᴴ] at hX
  set P := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹
  have hP : P.PosDef := hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB
  have hrpow (r : ℝ) : (P ^ r).PosDef :=
    isStrictlyPositive_iff_posDef.1 (hP.isStrictlyPositive.rpow P r)
  -- `C` is the image of `C' = (Y⁻¹)ᴴ C Y⁻¹`.
  have hdetY := (isUnit_iff_isUnit_det Y).1 hYu
  set C' := (Y⁻¹)ᴴ * C * Y⁻¹
  have hC' : C'.PosDef :=
    hC.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 (isUnit_nonsing_inv_iff.2 hYu))
  have hXC : Yᴴ * C' * Y = C := by
    calc Yᴴ * C' * Y = (Y⁻¹ * Y)ᴴ * C * (Y⁻¹ * Y) := by
          simp only [C', conjTranspose_mul, Matrix.mul_assoc]
      _ = C := by rw [nonsing_inv_mul _ hdetY, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  -- The four distances, in logarithmic coordinates `c = log C'` and `L = log P`.
  set c := cfc Real.log C'
  set L := cfc Real.log P
  have hdX : riemDist C (TauCeti.wgm t A B) = ‖c‖ := by
    rw [← hXC, ← hX, riemDist_conjTranspose_mul_mul hC'.posSemidef isHermitian_one hYu,
      riemDist_comm hC' PosDef.one, riemDist_one_left]
  have hdA : ‖c - (-t) • L‖ ≤ riemDist C A := by
    rw [← hXC, ← hXA, riemDist_conjTranspose_mul_mul hC'.posSemidef (hrpow _).isHermitian hYu,
      ← hP.posSemidef.cfc_log_rpow]
    exact frobenius_norm_cfc_log_sub_cfc_log_le_riemDist hC' (hrpow _)
  have hdB : ‖c - (1 - t) • L‖ ≤ riemDist C B := by
    rw [← hXC, ← hXB, riemDist_conjTranspose_mul_mul hC'.posSemidef (hrpow _).isHermitian hYu,
      ← hP.posSemidef.cfc_log_rpow]
    exact frobenius_norm_cfc_log_sub_cfc_log_le_riemDist hC' (hrpow _)
  have hdAB : riemDist A B = ‖L‖ := by
    rw [← hXA, ← hXB, riemDist_conjTranspose_mul_mul (hrpow _).posSemidef (hrpow _).isHermitian hYu,
      hP.riemDist_rpow_rpow, show -t - (1 - t) = -1 by ring, abs_neg, abs_one, one_mul]
  -- The Euclidean identity
  -- `(1 - t) ‖c + t L‖² + t ‖c - (1 - t) L‖² - t (1 - t) ‖L‖² = ‖c‖²` in the Frobenius norm.
  have hsq (s : ℝ) :
      ‖c - s • L‖ ^ 2 = ‖c‖ ^ 2 - 2 * s * RCLike.re (inner 𝕜 c L) + s ^ 2 * ‖L‖ ^ 2 := by
    rw [@norm_sub_sq 𝕜, RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_right, norm_smul,
      RCLike.re_ofReal_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
    ring
  rw [hdX, hdAB]
  have h1 : (1 - t) * ‖c - (-t) • L‖ ^ 2 ≤ (1 - t) * riemDist C A ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdA 2) (sub_nonneg.2 ht.2)
  have h2 : t * ‖c - (1 - t) • L‖ ^ 2 ≤ t * riemDist C B ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdB 2) ht.1
  rw [hsq] at h1 h2
  linarith

end Matrix
