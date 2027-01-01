/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Helly
import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.FinitePi

/-!
# Copies of finite ℓ¹ spaces in a dual space

If the dual of a real or complex normed space `E` contains copies of `ℓ¹_m` for large `m`, then
`E` contains a copy of `ℓ¹_n`, with almost the same distortion. The dimension `m` depends on
`n`, the scalar field and the two distortions, but not on `E`. Thus uniform containment of the
finite `ℓ¹` spaces passes from the dual to the space.

The unit vectors of `ℓ¹_m` in the dual are functionals `f₁, …, fₘ`, which together map `E` to
`ℓ∞_m`. By Helly's lemma every point of `ℓ∞_m` is the image of a vector of `E` of controlled norm.
Since a linear map on `ℓ¹_n` is bounded by its values on the unit vectors, every operator from
`ℓ¹_n` to `ℓ∞_m` therefore lifts to `E`. Apply this to an embedding of `ℓ¹_n` into some `ℓ∞_m`.

## Main results

* `TauCeti.exists_continuousLinearMap_piLp_one_forall_apply_eq`: the lifting of operators from
  `ℓ¹_n` to `ℓ∞_m` through functionals that are bounded below on `ℓ¹_m`.
* `TauCeti.exists_forall_continuousLinearMap_piLp_one_of_strongDual`: copies of `ℓ¹_m` in the
  dual give copies of `ℓ¹_n` in the space.

## References

* D. P. Giesy, *On a convexity condition in normed linear spaces*, Trans. Amer. Math. Soc. 125
  (1966), 114–146.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 60–61, and §7.3, pp. 96–98.
-/

public section

namespace TauCeti

universe u

/-- **Lifting from `ℓ¹`.** Let `f j` be finitely many continuous linear functionals on `E` with
`∑ j, ‖a j‖ ≤ M * ‖∑ j, a j • f j‖` for all scalars `a j`. Then every operator `J` from a
finite-dimensional `ℓ¹` space to the supremum space on the index set of `f` lifts to an operator
`R` into `E`, in the sense that `f j (R x) = J x j`, and the norm of `R` can be taken arbitrarily
close to `M * ‖J‖`. -/
theorem exists_continuousLinearMap_piLp_one_forall_apply_eq {𝕜 E ι κ : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] [Fintype κ]
    (f : κ → StrongDual 𝕜 E) {M : ℝ} (hf : ∀ a : κ → 𝕜, ∑ j, ‖a j‖ ≤ M * ‖∑ j, a j • f j‖)
    (J : PiLp 1 (fun _ : ι ↦ 𝕜) →L[𝕜] (κ → 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : PiLp 1 (fun _ : ι ↦ 𝕜) →L[𝕜] E, ‖R‖ ≤ M * ‖J‖ + ε ∧ ∀ x j, f j (R x) = J x j := by
  classical
  have hM : 0 ≤ M * ‖J‖ := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j⟩⟩
    · simp [Subsingleton.elim J 0]
    · have h := hf (Pi.single j 1)
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by simp +contextual),
        Pi.single_eq_same, norm_one] at h
      exact mul_nonneg (pos_of_mul_pos_left (one_pos.trans_le h) (norm_nonneg _)).le
        (norm_nonneg J)
  -- Solve for the image of each unit vector by Helly's lemma.
  have hsolve (i : ι) : ∃ y : E, ‖y‖ < M * ‖J‖ + ε ∧ ∀ j, f j y = J (PiLp.single 1 i 1) j := by
    refine (exists_norm_lt_and_forall_apply_eq_iff f _ hM).2 (fun a ↦ ?_) ε hε
    have hJ (j : κ) : ‖J (PiLp.single 1 i 1) j‖ ≤ ‖J‖ :=
      (norm_le_pi_norm _ j).trans ((J.le_opNorm _).trans_eq (by simp))
    calc
      ‖∑ j, a j * J (PiLp.single 1 i 1) j‖ ≤ ∑ j, ‖a j‖ * ‖J‖ :=
        norm_sum_le_of_le _ fun j _ ↦ (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hJ j) (norm_nonneg _))
      _ ≤ M * ‖∑ j, a j • f j‖ * ‖J‖ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hf a) (norm_nonneg _)
      _ = M * ‖J‖ * ‖∑ j, a j • f j‖ := by ring
  choose y hy hfy using hsolve
  refine ⟨∑ i, (PiLp.proj 1 (fun _ : ι ↦ 𝕜) i).smulRight (y i),
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_, fun x j ↦ ?_⟩
  · simp only [sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
    rw [PiLp.norm_eq_of_L1, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ ↦ ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hy i).le (norm_nonneg _)
  · have hx : J x = ∑ i, x i • J (PiLp.single 1 i 1) := by
      conv_lhs => rw [← PiLp.univ_sum_single x, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ J.apply_piLpSingle i (x i)
    simp [hx, hfy]

/-- **Copies of `ℓ¹` in the dual give copies in the space.** For every `n` and all distortions
`D < D'` there is a dimension `m` such that every normed space `E` whose dual contains a copy
of `ℓ¹_m` with distortion at most `D` contains a copy of `ℓ¹_n` with distortion at most `D'`. The
space `E` need not be complete. -/
theorem exists_forall_continuousLinearMap_piLp_one_of_strongDual (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    {D D' : ℝ} (hDD' : D < D') :
    ∃ m : ℕ, ∀ (E : Type u) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E],
      (∃ (T : PiLp 1 (fun _ : Fin m ↦ 𝕜) →L[𝕜] StrongDual 𝕜 E) (b : ℝ), 0 < b ∧
        ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖) →
      ∃ (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] E) (b : ℝ), 0 < b ∧
        ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D' * b * ‖x‖ := by
  rcases le_or_gt D 0 with hD | hD
  · -- No space contains a copy of `ℓ¹_1` with nonpositive distortion.
    refine ⟨1, fun E _ _ ⟨T, b, hb, hT⟩ ↦ ?_⟩
    have h := (hT (PiLp.single 1 0 1)).1.trans (hT (PiLp.single 1 0 1)).2
    simp only [PiLp.norm_single, norm_one, mul_one] at h
    exact absurd (hb.trans_le h) (mul_nonpos_of_nonpos_of_nonneg hD hb.le).not_gt
  -- Split the admissible loss `D' / D` between the embedding into `ℓ∞_m` and the lifting.
  obtain ⟨C, hC, hCD⟩ : ∃ C : ℝ, 1 < C ∧ D' = C * C * D := by
    refine ⟨√(D' / D), Real.lt_sqrt_of_sq_lt (by rwa [one_pow, one_lt_div hD]), ?_⟩
    rw [Real.mul_self_sqrt (div_pos (hD.trans hDD') hD).le, div_mul_cancel₀ _ hD.ne']
  have hC₀ : 0 < C := one_pos.trans hC
  obtain ⟨m, J, hJ⟩ := exists_continuousLinearMap_fin_pi 𝕜 (PiLp 1 (fun _ : Fin n ↦ 𝕜)) hC
  refine ⟨m, fun E _ _ ⟨T, b, hb, hT⟩ ↦ ?_⟩
  have hsum (a : Fin m → 𝕜) :
      ∑ j, a j • T (PiLp.single 1 j 1) = T (WithLp.toLp 1 a) := by
    rw [← PiLp.univ_sum_single (WithLp.toLp 1 a), map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (T.apply_piLpSingle j (a j)).symm
  obtain ⟨R, hR, hTR⟩ := exists_continuousLinearMap_piLp_one_forall_apply_eq
    (fun j ↦ T (PiLp.single 1 j 1)) (M := b⁻¹) (fun a ↦ by
      rw [hsum, le_inv_mul_iff₀ hb]
      simpa only [PiLp.norm_eq_of_L1] using (hT (WithLp.toLp 1 a)).1)
    J (div_pos (sub_pos.2 hC) hb)
  have hJ₁ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun x ↦ by simpa using (hJ x).1
  have hJR (x : PiLp 1 (fun _ : Fin n ↦ 𝕜)) : ‖J x‖ ≤ D * b * ‖R x‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    rw [← hTR]
    exact (T (PiLp.single 1 j 1)).le_of_opNorm_le (by simpa using (hT (PiLp.single 1 j 1)).2) _
  refine ⟨R, (C * (D * b))⁻¹, by positivity, fun x ↦ ⟨?_, R.le_of_opNorm_le (hR.trans ?_) x⟩⟩
  · rw [inv_mul_le_iff₀ (by positivity), mul_assoc]
    exact (hJ x).2.trans (mul_le_mul_of_nonneg_left (hJR x) hC₀.le)
  · calc
      b⁻¹ * ‖J‖ + (C - 1) / b ≤ b⁻¹ * 1 + (C - 1) / b := by gcongr
      _ = D' * (C * (D * b))⁻¹ := by
        rw [hCD]
        field_simp
        ring

end TauCeti
