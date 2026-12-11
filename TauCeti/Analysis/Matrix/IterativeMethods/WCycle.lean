/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.IterativeMethods.CoarseGridBound
public import TauCeti.Analysis.Matrix.IterativeMethods.Multigrid
public import TauCeti.Analysis.Matrix.IterativeMethods.SmoothingProperty
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# W-cycle convergence

The convergence proof of the multigrid W-cycle by perturbation of the two-grid bound reduces to a
scalar recursive inequality: if `ζ` bounds the two-grid iteration matrix and `C` the perturbation
caused by solving the coarse problem approximately with `γ` cycles, the norms `z ℓ` of the
multigrid iteration matrices satisfy `z 0 = 0` and `z (ℓ + 1) ≤ ζ + C * z ℓ ^ γ`. This file
proves that such a sequence stays bounded, uniformly in the level `ℓ`, once `ζ` is below an
explicit threshold. The smoothing and approximation properties, together with uniform bounds
on the smoother powers and prolongation, then give arbitrarily small multigrid iteration matrix
norms with sufficiently many pre-smoothing steps, uniformly in the level.

## Main declarations

* `TauCeti.le_of_wCycle_recursion`: if `γ ≥ 2`, `C γ > 1` and
  `ζ ≤ ((γ - 1) / γ) (C γ)^(-1 / (γ - 1))`, every nonnegative sequence with `z 0 = 0` and
  `z (ℓ + 1) ≤ ζ + C * z ℓ ^ γ` satisfies `z ℓ ≤ γ ζ / (γ - 1)` for every `ℓ`, and this bound is
  less than `1`.
* `TauCeti.LevelHierarchy.norm_multigridMatrix_succ_le`: the one-level perturbation estimate
  for a cycle with pre-smoothing only.
* `TauCeti.LevelHierarchy.norm_multigridMatrix_le_of_wCycle`: uniform convergence for cycles
  with at least two recursive coarse solves.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Applied
  Mathematical Sciences 95, Springer, 2016, Lemma 11.40 with (11.68c), p. 302, and
  (11.68a) and Theorem 11.42, p. 303.
* lean-NASC (B. J. Braams, Apache-2.0), `NASC/Multilevel.lean`, whose
  `NASC.exists_wCycle_uniform_bound` is a uniform bound for a W-cycle recursion of this kind.
-/

public section

namespace TauCeti

/-- **The W-cycle recursion** (Hackbusch, Lemma 11.40). Let `γ ≥ 2` and `C γ > 1`, and let
`ζ ≤ ((γ - 1) / γ) (C γ)^(-1 / (γ - 1))`. Every sequence `z` of nonnegative reals with `z 0 = 0`
and `z (ℓ + 1) ≤ ζ + C * z ℓ ^ γ` for all `ℓ` satisfies `z ℓ ≤ γ / (γ - 1) * ζ` for all `ℓ`, and
`γ / (γ - 1) * ζ < 1`. -/
theorem le_of_wCycle_recursion {γ : ℕ} (hγ : 2 ≤ γ) {C ζ : ℝ} (hC : 1 < C * γ)
    (hζC : ζ ≤ ((γ - 1) / γ) * (C * γ) ^ (-(1 / ((γ : ℝ) - 1)))) {z : ℕ → ℝ}
    (hz : ∀ ℓ, 0 ≤ z ℓ) (hz0 : z 0 = 0) (hrec : ∀ ℓ, z (ℓ + 1) ≤ ζ + C * z ℓ ^ γ) :
    (∀ ℓ, z ℓ ≤ γ / (γ - 1) * ζ) ∧ (γ : ℝ) / (γ - 1) * ζ < 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, γ = n + 2 := ⟨γ - 2, by omega⟩
  have hζ : 0 ≤ ζ := by simpa [hz0] using (hz 1).trans (hrec 0)
  -- Write `γ - 1 = n + 1` and `b = γ ζ / (γ - 1)` for the claimed bound.
  have hk : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
  rw [hk] at hζC ⊢
  set b : ℝ := ((n + 2 : ℕ) : ℝ) / (n + 1) * ζ with hb_def
  have hb : 0 ≤ b := by positivity
  have hCγ : 0 < C * (n + 2 : ℕ) := one_pos.trans hC
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left hCγ.le (by positivity)
  -- The threshold on `ζ` says exactly `b ≤ (C γ)^(-1 / (γ - 1))`.
  have hbr : b ≤ (C * (n + 2 : ℕ)) ^ (-(1 / ((n : ℝ) + 1))) := by
    calc b = ((n + 2 : ℕ) : ℝ) / (n + 1) * ζ := hb_def
      _ ≤ ((n + 2 : ℕ) : ℝ) / (n + 1) *
          ((n + 1) / (n + 2 : ℕ) * (C * (n + 2 : ℕ)) ^ (-(1 / ((n : ℝ) + 1)))) := by gcongr
      _ = (C * (n + 2 : ℕ)) ^ (-(1 / ((n : ℝ) + 1))) := by field_simp
  -- Hence `C γ b^(γ - 1) ≤ 1`, which makes `[0, b]` invariant under `t ↦ ζ + C t^γ`.
  have hpow : C * (n + 2 : ℕ) * b ^ (n + 1) ≤ 1 := by
    have h := pow_le_pow_left₀ hb hbr (n + 1)
    -- `Real.rpow_mul_natCast` multiplies the exponent by the cast `((n + 1 : ℕ) : ℝ)`, so the
    -- product `-1 / (γ - 1) * (γ - 1)` must be simplified to `-1` with that cast pushed in.
    have hexp : -(1 / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) = -1 := by
      push_cast
      field_simp
    rw [← Real.rpow_mul_natCast hCγ.le, hexp, Real.rpow_neg_one] at h
    calc C * (n + 2 : ℕ) * b ^ (n + 1) ≤ C * (n + 2 : ℕ) * (C * (n + 2 : ℕ))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hCγ.ne'
  have hstep : ζ + C * b ^ (n + 2) ≤ b := by
    have hζb : ζ = b - b / (n + 2 : ℕ) := by
      rw [hb_def]
      field_simp
      push_cast
      ring
    have hCb : C * b ^ (n + 2) ≤ b / (n + 2 : ℕ) := by
      rw [le_div_iff₀ (by positivity)]
      calc C * b ^ (n + 2) * (n + 2 : ℕ) = C * (n + 2 : ℕ) * b ^ (n + 1) * b := by ring
        _ ≤ 1 * b := by gcongr
        _ = b := one_mul b
    linarith
  refine ⟨fun ℓ => ?_, hbr.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hC (by
    rw [neg_lt_zero]; positivity))⟩
  induction ℓ with
  | zero => rw [hz0]; exact hb
  | succ ℓ ih =>
    calc z (ℓ + 1) ≤ ζ + C * z ℓ ^ (n + 2) := hrec ℓ
      _ ≤ ζ + C * b ^ (n + 2) := by gcongr; exact hz ℓ
      _ ≤ b := hstep

namespace LevelHierarchy

open Matrix
open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] (H : LevelHierarchy 𝕜)

/-- With no post-smoothing, the multigrid matrix norm is bounded
by the two-grid norm plus a perturbation. If the smoother power is bounded by `C_S` and
prolongation has lower bound `‖x‖ ≤ C_p ‖p x‖`, the coefficient of the coarse
multigrid norm to the power `γ` is at most `‖p‖ C_p (C_S + ‖M^TG(ν, 0)‖)`. -/
theorem norm_multigridMatrix_succ_le {ℓ ν γ : ℕ} {C_S C_p : ℝ}
    (hS : ‖H.smoother (ℓ + 1) ^ ν‖ ≤ C_S)
    (hp : ∀ x : EuclideanSpace 𝕜 (Fin (H.size ℓ)),
      ‖x‖ ≤ C_p * ‖WithLp.toLp 2 (H.prol ℓ *ᵥ WithLp.ofLp x)‖) :
    ‖H.multigridMatrix ν 0 γ (ℓ + 1)‖ ≤ ‖H.twoGridMatrix ν 0 ℓ‖ +
      ‖H.prol ℓ‖ * C_p * (C_S + ‖H.twoGridMatrix ν 0 ℓ‖) *
        ‖H.multigridMatrix ν 0 γ ℓ‖ ^ γ := by
  let B := (H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν
  have hpert : H.multigridMatrix ν 0 γ (ℓ + 1) =
      H.twoGridMatrix ν 0 ℓ + H.prol ℓ * H.multigridMatrix ν 0 γ ℓ ^ γ * B := by
    simp only [multigridMatrix_succ_eq_twoGridMatrix_add, pow_zero, Matrix.one_mul,
      Matrix.mul_assoc, B]
  rw [hpert]
  by_cases hCp : C_p < 0
  · -- A negative prolongation constant is possible only for an empty coarse space.
    have hP : H.prol ℓ = 0 := by
      ext i j
      have h := hp (EuclideanSpace.single j (1 : 𝕜))
      rw [PiLp.norm_single, norm_one] at h
      have hn := mul_nonpos_of_nonpos_of_nonneg hCp.le (norm_nonneg
        (WithLp.toLp 2 (H.prol ℓ *ᵥ WithLp.ofLp (EuclideanSpace.single j (1 : 𝕜)))))
      linarith
    simp [hP]
  · have hB : ‖B‖ ≤ C_p * (C_S + ‖H.twoGridMatrix ν 0 ℓ‖) :=
      H.norm_coarseSolve_le (le_of_not_gt hCp) hS hp
    calc
      _ ≤ ‖H.twoGridMatrix ν 0 ℓ‖ + ‖H.prol ℓ * H.multigridMatrix ν 0 γ ℓ ^ γ * B‖ :=
        norm_add_le _ _
      _ ≤ ‖H.twoGridMatrix ν 0 ℓ‖ +
          ‖H.prol ℓ‖ * ‖H.multigridMatrix ν 0 γ ℓ‖ ^ γ * ‖B‖ := by
        gcongr
        exact (l2_opNorm_mul _ _).trans (mul_le_mul
          ((l2_opNorm_mul _ _).trans (by gcongr; exact l2_opNorm_pow_le _ _))
          le_rfl (norm_nonneg _) (by positivity))
      _ ≤ _ := by
        calc
          _ ≤ ‖H.twoGridMatrix ν 0 ℓ‖ +
              ‖H.prol ℓ‖ * ‖H.multigridMatrix ν 0 γ ℓ‖ ^ γ *
                (C_p * (C_S + ‖H.twoGridMatrix ν 0 ℓ‖)) := by gcongr
          _ = _ := by ring

/-- **W-cycle convergence** (Hackbusch, Theorem 11.42). Suppose `γ ≥ 2`, every fine system
matrix is invertible, and the smoothing and approximation properties hold. If positive powers
of the smoother are uniformly bounded by `C_S` and prolongation satisfies the uniform bounds
`‖x‖ ≤ C_p ‖p x‖` and `‖p x‖ ≤ Cbar_p ‖x‖`, then for every `ζ > 0` sufficiently many
pre-smoothing steps and no post-smoothing give multigrid matrix norms at most `ζ` on every
level. -/
theorem norm_multigridMatrix_le_of_wCycle {η : ℕ → ℝ} {C_A C_S C_p Cbar_p : ℝ} {γ : ℕ}
    (hγ : 2 ≤ γ) (hunit : ∀ ℓ, IsUnit (H.A (ℓ + 1))) (hsm : H.HasSmoothingProperty η)
    (happ : H.HasApproximationProperty C_A)
    (hS : ∀ ℓ ν, 1 ≤ ν → ‖H.smoother (ℓ + 1) ^ ν‖ ≤ C_S)
    (hp : ∀ ℓ (x : EuclideanSpace 𝕜 (Fin (H.size ℓ))),
      ‖x‖ ≤ C_p * ‖WithLp.toLp 2 (H.prol ℓ *ᵥ WithLp.ofLp x)‖ ∧
      ‖WithLp.toLp 2 (H.prol ℓ *ᵥ WithLp.ofLp x)‖ ≤ Cbar_p * ‖x‖) :
    ∀ ζ : ℝ, 0 < ζ → ∃ ν₀, ∀ ν ≥ ν₀, ∀ ℓ, ‖H.multigridMatrix ν 0 γ ℓ‖ ≤ ζ := by
  intro ζ hζ
  have hCS : 0 ≤ C_S := (norm_nonneg _).trans (hS 0 1 le_rfl)
  -- Enlarge the prolongation constants to accommodate empty vector spaces as well.
  have hp' (ℓ) (x : EuclideanSpace 𝕜 (Fin (H.size ℓ))) :
      ‖x‖ ≤ max 0 C_p * ‖WithLp.toLp 2 (H.prol ℓ *ᵥ WithLp.ofLp x)‖ :=
    (hp ℓ x).1.trans (by gcongr; exact le_max_right _ _)
  have hP (ℓ) : ‖H.prol ℓ‖ ≤ max 0 Cbar_p := by
    refine Matrix.l2_opNorm_le_of_forall_norm_mulVec_le _ (le_max_left _ _) fun x ↦ ?_
    exact (hp ℓ x).2.trans (by gcongr; exact le_max_right _ _)
  -- Choose a common perturbation coefficient and a two-grid tolerance below the threshold.
  let C := max 1 (max 0 Cbar_p * max 0 C_p * (C_S + 1))
  have hC : 1 ≤ C := le_max_left _ _
  have hγr : (2 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hCγ : 1 < C * γ := by nlinarith
  let t := ((γ - 1) / (γ : ℝ)) * (C * γ) ^ (-(1 / ((γ : ℝ) - 1)))
  have ht : 0 < t :=
    mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)
  let δ := min (min 1 (ζ / 2)) t
  have hδ : 0 < δ := lt_min (lt_min one_pos (by positivity)) ht
  obtain ⟨n, hn⟩ := (norm_twoGridMatrix_le hunit hsm happ).2 δ hδ
  refine ⟨max 1 n, fun ν hν ℓ ↦ ?_⟩
  have hTG (j) : ‖H.twoGridMatrix ν 0 j‖ ≤ δ := hn ν ((le_max_right _ _).trans hν) j
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrec (j) : ‖H.multigridMatrix ν 0 γ (j + 1)‖ ≤
      δ + C * ‖H.multigridMatrix ν 0 γ j‖ ^ γ := by
    refine (H.norm_multigridMatrix_succ_le (γ := γ)
      (hS j ν ((le_max_left _ _).trans hν)) (hp' j)).trans ?_
    refine add_le_add (hTG j) (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc
      _ ≤ max 0 Cbar_p * max 0 C_p * (C_S + 1) := by
        gcongr
        · exact hP j
        · exact (hTG j).trans hδ1
      _ ≤ C := le_max_right _ _
  -- Apply the scalar recursion to the sequence of multigrid norms at fixed smoothing count.
  have hb := (le_of_wCycle_recursion hγ hCγ (min_le_right _ _)
    (fun j ↦ norm_nonneg (H.multigridMatrix ν 0 γ j)) (by simp) hrec).1 ℓ
  have hfrac : (γ : ℝ) / (γ - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc
    _ ≤ (γ : ℝ) / (γ - 1) * δ := hb
    _ ≤ 2 * (ζ / 2) := mul_le_mul hfrac
      ((min_le_left _ _).trans (min_le_right _ _)) hδ.le (by norm_num)
    _ = ζ := by ring

end LevelHierarchy

end TauCeti
