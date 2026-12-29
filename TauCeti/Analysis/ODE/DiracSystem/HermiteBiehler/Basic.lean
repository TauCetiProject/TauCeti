/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Norm
import TauCeti.Analysis.ODE.DiracSystem.ChainRule
import TauCeti.Analysis.ODE.DiracSystem.Constant
import TauCeti.Analysis.ODE.VariationOfConstants

/-!
# The Hermite–Biehler functions of a Dirac system

Let `M_q(t, z) = [[A, B], [C, D]]` be the fundamental matrix of the Dirac system with potential
`q = f + ig` (`TauCeti.diracFundamentalMatrix`). Its **Hermite–Biehler functions** are

`E(t, z) = A(t, z) - i C(t, z)` and `E~(t, z) = B(t, z) - i D(t, z)`

(`TauCeti.diracHermiteBiehler`, `TauCeti.diracHermiteBiehlerDirichlet`; `E~` is the E-tilde of the
literature), built from the Neumann column `(A, C)` and the Dirichlet column `(B, D)` of `M`
(Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, §2).

* `E(0, ·) = 1` and `E~(0, ·) = -i` (`TauCeti.diracHermiteBiehler_zero`,
  `TauCeti.diracHermiteBiehlerDirichlet_zero`).
* Restricting `q` to any set containing `uIoc 0 t` preserves both columns
  (`TauCeti.diracHermiteBiehler_indicator_of_uIoc_subset`,
  `TauCeti.diracHermiteBiehlerDirichlet_indicator_of_uIoc_subset`), in particular for `[0, t]`
  (`TauCeti.diracHermiteBiehler_indicator`, `TauCeti.diracHermiteBiehlerDirichlet_indicator`).
* `E(t, ·)` and `E~(t, ·)` are entire when `q` is integrable between `0` and `t`
  (`TauCeti.differentiable_diracHermiteBiehler`,
  `TauCeti.differentiable_diracHermiteBiehlerDirichlet`).
* `t ↦ E(t, z)` and `t ↦ E~(t, z)` are continuous on `[0, T]` when `q` is integrable there
  (`TauCeti.continuousOn_diracHermiteBiehler`, `TauCeti.continuousOn_diracHermiteBiehlerDirichlet`),
  and `E(t, z)` is jointly continuous in `(t, z)` on `[0, T] × ℂ`
  (`TauCeti.continuousOn_diracHermiteBiehler_prod`).
* For `q` integrable on `[0, t]` and `t ≥ 0`, the entrywise bound on `M_q(t, z)`
  (`TauCeti.norm_diracFundamentalMatrix_apply_le`) gives
  `|E(t, z)|, |E~(t, z)| ≤ 2 exp(t|z| + ∫₀ᵗ |q|)` (`TauCeti.norm_diracHermiteBiehler_le`,
  `TauCeti.norm_diracHermiteBiehlerDirichlet_le`), so `|E(t, z)| ≤ C e^{t|z|}` for a constant `C`
  (`TauCeti.exists_norm_diracHermiteBiehler_le_mul_exp`,
  `TauCeti.exists_norm_diracHermiteBiehlerDirichlet_le_mul_exp`), and likewise for `E~`. With the
  differentiability above, `E(t, ·)` and `E~(t, ·)` are entire of order at most one and exponential
  type at most `t`.
* The integral equations `E(t, z) = 1 + ∫₀ᵗ (-izE(s, z) + q(s)(A(s, z) + iC(s, z))) ds` and
  `E~(t, z) = -i + ∫₀ᵗ (-iz E~(s, z) + q(s)(B(s, z) + iD(s, z))) ds`
  (`TauCeti.diracHermiteBiehler_eq_one_add_integral`,
  `TauCeti.diracHermiteBiehlerDirichlet_eq_neg_I_add_integral`). The second factor `A + iC` is the
  reflection `E#(z) = conj E(conj z)` once `A` and `C` are known to be real entire functions.
  Variation of constants between two times gives the free kernel `exp (-iz(t-s))`
  (`TauCeti.diracFundamentalMatrix_sub_I_mul_eq_exp_mul_add_integral`). In particular, if `q`
  vanishes almost everywhere on `[T₀, ∞)`, then `E(t, z) = e^{-iz(t - T₀)} E(T₀, z)` for `t ≥ T₀`,
  and likewise for `E~` (`TauCeti.diracHermiteBiehler_eq_exp_mul_of_ae_eq_zero`,
  `TauCeti.diracHermiteBiehlerDirichlet_eq_exp_mul_of_ae_eq_zero`).
* For the zero potential, `E(t, z) = e^{-itz}` and `E~(t, z) = -i e^{-itz}`
  (`TauCeti.diracHermiteBiehler_zero_potential`,
  `TauCeti.diracHermiteBiehlerDirichlet_zero_potential`).
* For a real constant potential `c` and `κ ≠ 0` with `κ² = c² - z²`,
  `E(t, z) = cosh κt + (c - iz) sinh κt / κ` and `E~(t, z) = -i (cosh κt - (c + iz) sinh κt / κ)`
  (`TauCeti.diracHermiteBiehler_ofReal_const`, `TauCeti.diracHermiteBiehlerDirichlet_ofReal_const`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286,
  §3.1.
-/

public section

open MeasureTheory Set Matrix Complex
open scoped Matrix

namespace TauCeti

/-- The **Hermite–Biehler function** `E(t, z) = A(t, z) - i C(t, z)` of the Dirac system with
potential `q`, from the Neumann column `(A, C)` of the fundamental matrix `M_q(t, z)`. -/
noncomputable def diracHermiteBiehler (q : ℝ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  diracFundamentalMatrix q t z 0 0 - I * diracFundamentalMatrix q t z 1 0

/-- The **Dirichlet Hermite–Biehler function** `E~(t, z) = B(t, z) - i D(t, z)` of the Dirac system
with potential `q`, from the Dirichlet column `(B, D)` of the fundamental matrix `M_q(t, z)`. -/
noncomputable def diracHermiteBiehlerDirichlet (q : ℝ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  diracFundamentalMatrix q t z 0 1 - I * diracFundamentalMatrix q t z 1 1

/-- `E(t, z) = A(t, z) - i C(t, z)`, from the Neumann column of the fundamental matrix. -/
theorem diracHermiteBiehler_def (q : ℝ → ℂ) (t : ℝ) (z : ℂ) :
    diracHermiteBiehler q t z =
      diracFundamentalMatrix q t z 0 0 - I * diracFundamentalMatrix q t z 1 0 :=
  (rfl)

/-- `E~(t, z) = B(t, z) - i D(t, z)`, from the Dirichlet column of the fundamental matrix. -/
theorem diracHermiteBiehlerDirichlet_def (q : ℝ → ℂ) (t : ℝ) (z : ℂ) :
    diracHermiteBiehlerDirichlet q t z =
      diracFundamentalMatrix q t z 0 1 - I * diracFundamentalMatrix q t z 1 1 :=
  (rfl)

/-- At time `0`, `E = 1`. -/
@[simp]
theorem diracHermiteBiehler_zero (q : ℝ → ℂ) (z : ℂ) : diracHermiteBiehler q 0 z = 1 := by
  simp [diracHermiteBiehler_def]

/-- At time `0`, `E~ = -i`. -/
@[simp]
theorem diracHermiteBiehlerDirichlet_zero (q : ℝ → ℂ) (z : ℂ) :
    diracHermiteBiehlerDirichlet q 0 z = -I := by
  simp [diracHermiteBiehlerDirichlet_def]

variable {q : ℝ → ℂ} {t T₀ : ℝ}

/-- Cutting off the potential on a set containing the time interval preserves `E(t, ·)`. -/
theorem diracHermiteBiehler_indicator_of_uIoc_subset {S : Set ℝ} (hS : uIoc 0 t ⊆ S) :
    diracHermiteBiehler (S.indicator q) t = diracHermiteBiehler q t := by
  ext z
  simp only [diracHermiteBiehler_def, diracFundamentalMatrix_indicator_of_uIoc_subset hS]

/-- Cutting off the potential on a set containing the time interval preserves `E~(t, ·)`. -/
theorem diracHermiteBiehlerDirichlet_indicator_of_uIoc_subset {S : Set ℝ} (hS : uIoc 0 t ⊆ S) :
    diracHermiteBiehlerDirichlet (S.indicator q) t = diracHermiteBiehlerDirichlet q t := by
  ext z
  simp only [diracHermiteBiehlerDirichlet_def, diracFundamentalMatrix_indicator_of_uIoc_subset hS]

/-- Truncating the potential to `[0, T]` preserves `E(t, ·)` for `0 ≤ t ≤ T`. -/
theorem diracHermiteBiehler_indicator_Icc_of_le {T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    diracHermiteBiehler ((Icc 0 T).indicator q) t = diracHermiteBiehler q t :=
  diracHermiteBiehler_indicator_of_uIoc_subset
    (uIoc_of_le ht ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT))

/-- Truncating the potential to `[0, T]` preserves `E~(t, ·)` for `0 ≤ t ≤ T`. -/
theorem diracHermiteBiehlerDirichlet_indicator_Icc_of_le {T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    diracHermiteBiehlerDirichlet ((Icc 0 T).indicator q) t = diracHermiteBiehlerDirichlet q t :=
  diracHermiteBiehlerDirichlet_indicator_of_uIoc_subset
    (uIoc_of_le ht ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT))

/-- Truncating the potential to `[0, t]` preserves `E(t, ·)`. -/
theorem diracHermiteBiehler_indicator (ht : 0 ≤ t) (z : ℂ) :
    diracHermiteBiehler ((Icc 0 t).indicator q) t z = diracHermiteBiehler q t z :=
  congrFun (diracHermiteBiehler_indicator_Icc_of_le ht le_rfl) z

/-- Truncating the potential to `[0, t]` preserves `E~(t, ·)`. -/
theorem diracHermiteBiehlerDirichlet_indicator (ht : 0 ≤ t) (z : ℂ) :
    diracHermiteBiehlerDirichlet ((Icc 0 t).indicator q) t z =
      diracHermiteBiehlerDirichlet q t z :=
  congrFun (diracHermiteBiehlerDirichlet_indicator_Icc_of_le ht le_rfl) z

/-- `E(t, ·)` is entire when `q` is integrable between `0` and `t`. -/
theorem differentiable_diracHermiteBiehler (hq : IntegrableOn q (uIcc 0 t)) :
    Differentiable ℂ (diracHermiteBiehler q t) :=
  (differentiable_diracFundamentalMatrix_apply hq 0 0).sub
    ((differentiable_diracFundamentalMatrix_apply hq 1 0).const_mul I)

/-- `E~(t, ·)` is entire when `q` is integrable between `0` and `t`. -/
theorem differentiable_diracHermiteBiehlerDirichlet (hq : IntegrableOn q (uIcc 0 t)) :
    Differentiable ℂ (diracHermiteBiehlerDirichlet q t) :=
  (differentiable_diracFundamentalMatrix_apply hq 0 1).sub
    ((differentiable_diracFundamentalMatrix_apply hq 1 1).const_mul I)

/-- `t ↦ E(t, z)` is continuous on `[0, T]` when `q` is integrable there. -/
theorem continuousOn_diracHermiteBiehler {T : ℝ} (hq : IntegrableOn q (Icc 0 T)) (z : ℂ) :
    ContinuousOn (fun s ↦ diracHermiteBiehler q s z) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  simp_rw [diracHermiteBiehler_def]
  have hc (i : Fin 2) := continuousOn_diracFundamentalMatrix_apply hq (left_mem_Icc.2 hT) z i 0
  exact (hc 0).sub (continuousOn_const.mul (hc 1))

/-- `t ↦ E~(t, z)` is continuous on `[0, T]` when `q` is integrable there. -/
theorem continuousOn_diracHermiteBiehlerDirichlet {T : ℝ} (hq : IntegrableOn q (Icc 0 T))
    (z : ℂ) : ContinuousOn (fun s ↦ diracHermiteBiehlerDirichlet q s z) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  simp_rw [diracHermiteBiehlerDirichlet_def]
  have hc (i : Fin 2) := continuousOn_diracFundamentalMatrix_apply hq (left_mem_Icc.2 hT) z i 1
  exact (hc 0).sub (continuousOn_const.mul (hc 1))

/-- **Joint continuity of `E`.** If `q` is integrable on `[0, T]`, `E(t, z)` is continuous in
`(t, z)` on `[0, T] × ℂ`. -/
theorem continuousOn_diracHermiteBiehler_prod {T : ℝ} (hq : IntegrableOn q (Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℂ ↦ diracHermiteBiehler q p.1 p.2) (Icc 0 T ×ˢ univ) := by
  simp_rw [diracHermiteBiehler_def]
  exact (continuousOn_diracFundamentalMatrix_apply_prod hq 0 0).sub
    (continuousOn_const.mul (continuousOn_diracFundamentalMatrix_apply_prod hq 1 0))

/-- **Growth of `E`.** If `q` is integrable on `[0, t]` and `t ≥ 0`, then
`|E(t, z)| ≤ 2 exp(t|z| + ∫₀ᵗ |q|)`. -/
theorem norm_diracHermiteBiehler_le (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (z : ℂ) :
    ‖diracHermiteBiehler q t z‖ ≤ 2 * Real.exp (t * ‖z‖ + ∫ s in (0 : ℝ)..t, ‖q s‖) := by
  rw [diracHermiteBiehler_def]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul, two_mul]
  exact add_le_add (norm_diracFundamentalMatrix_apply_le hq ht z 0 0)
    (norm_diracFundamentalMatrix_apply_le hq ht z 1 0)

/-- **Growth of `E~`.** If `q` is integrable on `[0, t]` and `t ≥ 0`, then
`|E~(t, z)| ≤ 2 exp(t|z| + ∫₀ᵗ |q|)`. -/
theorem norm_diracHermiteBiehlerDirichlet_le (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    (z : ℂ) :
    ‖diracHermiteBiehlerDirichlet q t z‖ ≤
      2 * Real.exp (t * ‖z‖ + ∫ s in (0 : ℝ)..t, ‖q s‖) := by
  rw [diracHermiteBiehlerDirichlet_def]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul, two_mul]
  exact add_le_add (norm_diracFundamentalMatrix_apply_le hq ht z 0 1)
    (norm_diracFundamentalMatrix_apply_le hq ht z 1 1)

/-- **`E(t, ·)` has exponential type at most `t`**: `|E(t, z)| ≤ C e^{t|z|}` for a constant `C`.
Together with `TauCeti.differentiable_diracHermiteBiehler`, `E(t, ·)` is entire of order at most
one. -/
theorem exists_norm_diracHermiteBiehler_le_mul_exp (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    ∃ C, ∀ z, ‖diracHermiteBiehler q t z‖ ≤ C * Real.exp (t * ‖z‖) :=
  ⟨2 * Real.exp (∫ s in (0 : ℝ)..t, ‖q s‖), fun z ↦ by
    rw [mul_assoc, ← Real.exp_add, add_comm (∫ s in (0 : ℝ)..t, ‖q s‖)]
    exact norm_diracHermiteBiehler_le hq ht z⟩

/-- **`E~(t, ·)` has exponential type at most `t`**: `|E~(t, z)| ≤ C e^{t|z|}` for a constant
`C`. Together with `TauCeti.differentiable_diracHermiteBiehlerDirichlet`, `E~(t, ·)` is entire of
order at most one. -/
theorem exists_norm_diracHermiteBiehlerDirichlet_le_mul_exp (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) : ∃ C, ∀ z, ‖diracHermiteBiehlerDirichlet q t z‖ ≤ C * Real.exp (t * ‖z‖) :=
  ⟨2 * Real.exp (∫ s in (0 : ℝ)..t, ‖q s‖), fun z ↦ by
    rw [mul_assoc, ← Real.exp_add, add_comm (∫ s in (0 : ℝ)..t, ‖q s‖)]
    exact norm_diracHermiteBiehlerDirichlet_le hq ht z⟩

/-- The functional `x ↦ x₀ - i x₁` and the Dirac equation it satisfies: the value at
`-Ω (z - Q_q(s)) x` is `-iz (x₀ - i x₁) + q(s) (x₀ + i x₁)`. -/
private theorem hermiteBiehler_diracCoeff (z : ℂ) (s : ℝ) (x : Fin 2 → ℂ) :
    (diracCoeff q z s *ᵥ x) 0 - I * (diracCoeff q z s *ᵥ x) 1 =
      -I * z * (x 0 - I * x 1) + q s * (x 0 + I * x 1) := by
  have hq := Complex.re_add_im (q s)
  have h0 : (diracCoeff q z s *ᵥ x) 0 = (q s).re * x 0 + (-z - (q s).im) * x 1 := by
    simp [diracCoeff_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (diracCoeff q z s *ᵥ x) 1 = (z - (q s).im) * x 0 - (q s).re * x 1 := by
    simp [diracCoeff_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  rw [h0, h1]
  linear_combination (-(z + (q s).im) * x 1) * I_sq + (x 0 + I * x 1) * hq

/-- The integral equation of `x ↦ x₀ - i x₁` along a column of the fundamental matrix. -/
private theorem hermiteBiehler_column_eq_add_integral (hq : IntegrableOn q (uIcc 0 t)) (z : ℂ)
    (j : Fin 2) :
    diracFundamentalMatrix q t z 0 j - I * diracFundamentalMatrix q t z 1 j =
      (diracFundamentalMatrix q 0 z 0 j - I * diracFundamentalMatrix q 0 z 1 j) +
        ∫ s in (0 : ℝ)..t, (-I * z * (diracFundamentalMatrix q s z 0 j -
            I * diracFundamentalMatrix q s z 1 j) +
          q s * (diracFundamentalMatrix q s z 0 j + I * diracFundamentalMatrix q s z 1 j)) := by
  set v : Fin 2 → ℂ := Pi.single j 1
  -- The functional `x ↦ x₀ - i x₁`.
  let ℓ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0 - I • ContinuousLinearMap.proj 1
  have hℓ (x : Fin 2 → ℂ) : ℓ x = x 0 - I * x 1 := by simp [ℓ]
  have key := congrArg ℓ
    (diracFundamentalMatrix_mulVec_eq_add_integral hq left_mem_uIcc right_mem_uIcc z v)
  rw [map_add, ← ℓ.intervalIntegral_comp_comm
    (intervalIntegrable_diracCoeff_mulVec_diracFundamentalMatrix_mulVec hq z v)] at key
  simpa only [hℓ, hermiteBiehler_diracCoeff, v, Matrix.mulVec_single_one, Matrix.col_apply,
    diracFundamentalMatrix_zero, Matrix.one_apply, Pi.single_apply, eq_comm]
    using key

/-- **The integral equation of `E`.** If `q` is integrable between `0` and `t`, then
`E(t, z) = 1 + ∫₀ᵗ (-iz E(s, z) + q(s) (A(s, z) + i C(s, z))) ds`. -/
theorem diracHermiteBiehler_eq_one_add_integral (hq : IntegrableOn q (uIcc 0 t)) (z : ℂ) :
    diracHermiteBiehler q t z =
      1 + ∫ s in (0 : ℝ)..t, (-I * z * diracHermiteBiehler q s z +
        q s * (diracFundamentalMatrix q s z 0 0 + I * diracFundamentalMatrix q s z 1 0)) := by
  simpa [diracHermiteBiehler_def] using hermiteBiehler_column_eq_add_integral hq z 0

/-- **The integral equation of `E~`.** If `q` is integrable between `0` and `t`, then
`E~(t, z) = -i + ∫₀ᵗ (-iz E~(s, z) + q(s) (B(s, z) + i D(s, z))) ds`. -/
theorem diracHermiteBiehlerDirichlet_eq_neg_I_add_integral (hq : IntegrableOn q (uIcc 0 t))
    (z : ℂ) :
    diracHermiteBiehlerDirichlet q t z =
      -I + ∫ s in (0 : ℝ)..t, (-I * z * diracHermiteBiehlerDirichlet q s z +
        q s * (diracFundamentalMatrix q s z 0 1 + I * diracFundamentalMatrix q s z 1 1)) := by
  simpa [diracHermiteBiehlerDirichlet_def, sub_eq_add_neg] using
    hermiteBiehler_column_eq_add_integral hq z 1

/-- Variation of constants between two times in a closed interval containing `0` on which `q`
is integrable. For the `j`-th column `(u, v)`, the free evolution of `u - iv` has kernel
`exp (-iz(t-r))` and forcing `q(r)(u + iv)`. -/
theorem diracFundamentalMatrix_sub_I_mul_eq_exp_mul_add_integral
    {a b s : ℝ} (hq : IntegrableOn q (Icc a b)) (h0 : 0 ∈ Icc a b) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (z : ℂ) (j : Fin 2) :
    diracFundamentalMatrix q t z 0 j - I * diracFundamentalMatrix q t z 1 j =
      exp (-I * z * (t - s)) *
        (diracFundamentalMatrix q s z 0 j - I * diracFundamentalMatrix q s z 1 j) +
      ∫ r in s..t, exp (-I * z * (t - r)) * (q r *
        (diracFundamentalMatrix q r z 0 j + I * diracFundamentalMatrix q r z 1 j)) := by
  let X (r : ℝ) := diracFundamentalMatrix q r z 0 j - I * diracFundamentalMatrix q r z 1 j
  let F (r : ℝ) := q r * (diracFundamentalMatrix q r z 0 j + I * diracFundamentalMatrix q r z 1 j)
  let k := -I * z
  let P (_ : ℝ) := k • (1 : ℂ →L[ℂ] ℂ)
  have hc (i : Fin 2) := continuousOn_diracFundamentalMatrix_apply hq h0 z i j
  have hX : ContinuousOn X (Icc a b) := (hc 0).sub (continuousOn_const.mul (hc 1))
  have hF : IntegrableOn F (Icc a b) :=
    hq.mul_continuousOn ((hc 0).add (continuousOn_const.mul (hc 1))) isCompact_Icc
  have hint (r : ℝ) (hr : r ∈ Icc a b) :
      IntervalIntegrable (fun u ↦ k * X u + F u) volume 0 r :=
    (IntegrableOn.mono_set ((hX.integrableOn_Icc.const_mul k).add hF)
      (uIcc_subset_Icc h0 hr)).intervalIntegrable
  have hinit (r : ℝ) (hr : r ∈ Icc a b) : X r = X 0 + ∫ u in (0 : ℝ)..r, k * X u + F u := by
    exact hermiteBiehler_column_eq_add_integral (hq.mono_set (uIcc_subset_Icc h0 hr)) z j
  -- Subtract the integral equations at the two endpoints to start the evolution at `s`.
  have hsol := eq_propagator_apply_add_integral (P := P)
    (integrableOn_const measure_Icc_lt_top.ne) hF hs ht hX (fun r hr ↦ by
      simp only [P, smul_apply, one_apply_eq_self, smul_eq_mul]
      rw [← intervalIntegral.integral_interval_sub_left (hint r hr) (hint s hs)]
      linear_combination hinit r hr - hinit s hs)
  have hfree (r : ℝ) (v : ℂ) :
      propagator P t r v = exp (k * (t - r)) * v := by
    simp only [P, propagator_const, smul_smul, RCLike.ofReal_eq_complex_ofReal]
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm]
    simp [← Complex.exp_eq_exp_ℂ, mul_comm k]
  simpa only [hfree] using hsol

/-- If `q` vanishes almost everywhere on `[T₀, ∞)`, the `j`-th column `X` of the fundamental
matrix satisfies `X₀(t, z) - i X₁(t, z) = e^{-iz(t - T₀)} (X₀(T₀, z) - i X₁(T₀, z))` for
`t ≥ T₀ ≥ 0`. -/
theorem diracFundamentalMatrix_sub_I_mul_eq_exp_mul_of_ae_eq_zero
    (hq : IntegrableOn q (Icc 0 T₀)) (h0 : 0 ≤ T₀) (hq0 : ∀ᵐ r, T₀ ≤ r → q r = 0) (ht : T₀ ≤ t)
    (z : ℂ) (j : Fin 2) :
    diracFundamentalMatrix q t z 0 j - I * diracFundamentalMatrix q t z 1 j =
      exp (-I * z * (t - T₀)) *
        (diracFundamentalMatrix q T₀ z 0 j - I * diracFundamentalMatrix q T₀ z 1 j) := by
  have hq' : IntegrableOn q (Icc T₀ t) := by
    refine integrableOn_zero.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae hq0, ae_restrict_mem measurableSet_Icc] with r hr hrm
    exact (hr hrm.1).symm
  have hqt : IntegrableOn q (Icc 0 t) := by
    rw [← Icc_union_Icc_eq_Icc h0 ht]
    exact hq.union hq'
  rw [diracFundamentalMatrix_sub_I_mul_eq_exp_mul_add_integral hqt ⟨le_rfl, h0.trans ht⟩
    ⟨h0, ht⟩ ⟨h0.trans ht, le_rfl⟩ z j, add_eq_left]
  refine intervalIntegral.integral_zero_ae ?_
  filter_upwards [hq0] with r hr hrm
  rw [uIoc_of_le ht] at hrm
  simp [hr hrm.1.le]

/-- **The free evolution of `E`.** If `q` is integrable on `[0, T₀]` and vanishes almost everywhere
on `[T₀, ∞)`, then `E(t, z) = e^{-iz(t - T₀)} E(T₀, z)` for `t ≥ T₀ ≥ 0`. -/
theorem diracHermiteBiehler_eq_exp_mul_of_ae_eq_zero (hq : IntegrableOn q (Icc 0 T₀))
    (h0 : 0 ≤ T₀) (hq0 : ∀ᵐ r, T₀ ≤ r → q r = 0) (ht : T₀ ≤ t) (z : ℂ) :
    diracHermiteBiehler q t z = exp (-I * z * (t - T₀)) * diracHermiteBiehler q T₀ z := by
  simpa only [diracHermiteBiehler_def] using
    diracFundamentalMatrix_sub_I_mul_eq_exp_mul_of_ae_eq_zero hq h0 hq0 ht z 0

/-- **The free evolution of `E~`.** If `q` is integrable on `[0, T₀]` and vanishes almost
everywhere on `[T₀, ∞)`, then `E~(t, z) = e^{-iz(t - T₀)} E~(T₀, z)` for `t ≥ T₀ ≥ 0`. -/
theorem diracHermiteBiehlerDirichlet_eq_exp_mul_of_ae_eq_zero (hq : IntegrableOn q (Icc 0 T₀))
    (h0 : 0 ≤ T₀) (hq0 : ∀ᵐ r, T₀ ≤ r → q r = 0) (ht : T₀ ≤ t) (z : ℂ) :
    diracHermiteBiehlerDirichlet q t z =
      exp (-I * z * (t - T₀)) * diracHermiteBiehlerDirichlet q T₀ z := by
  simpa only [diracHermiteBiehlerDirichlet_def] using
    diracFundamentalMatrix_sub_I_mul_eq_exp_mul_of_ae_eq_zero hq h0 hq0 ht z 1

/-- **The free case.** For the zero potential, `E(t, z) = e^{-itz}`. -/
theorem diracHermiteBiehler_zero_potential (t : ℝ) (z : ℂ) :
    diracHermiteBiehler 0 t z = exp (-I * (t * z)) := by
  rw [show -I * (t * z) = -(t * z) * I by ring, ← cos_sub_sin_I]
  simp [diracHermiteBiehler_def, diracFundamentalMatrix_zero_potential, mul_comm]

/-- **The free case.** For the zero potential, `E~(t, z) = -i e^{-itz}`. -/
theorem diracHermiteBiehlerDirichlet_zero_potential (t : ℝ) (z : ℂ) :
    diracHermiteBiehlerDirichlet 0 t z = -I * exp (-I * (t * z)) := by
  have h : diracHermiteBiehlerDirichlet 0 t z = -sin (t * z) - I * cos (t * z) := by
    simp [diracHermiteBiehlerDirichlet_def, diracFundamentalMatrix_zero_potential]
  rw [h, show -I * (t * z) = -(t * z) * I by ring, ← cos_sub_sin_I]
  linear_combination (-sin (t * z)) * I_sq

/-- **A real constant potential.** For a real constant potential `c` and `κ ≠ 0` with
`κ² = c² - z²`, `E(t, z) = cosh κt + (c - iz) sinh κt / κ`. -/
theorem diracHermiteBiehler_ofReal_const {c : ℝ} {z κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (c : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracHermiteBiehler (fun _ ↦ (c : ℂ)) t z =
      cosh (t * κ) + (c - I * z) * (sinh (t * κ) / κ) := by
  rw [diracHermiteBiehler_def, diracFundamentalMatrix_ofReal_const_apply_zero_zero hκ hκ2,
    diracFundamentalMatrix_ofReal_const_apply_one_zero hκ hκ2]
  ring

/-- **A real constant potential.** For a real constant potential `c` and `κ ≠ 0` with
`κ² = c² - z²`, `E~(t, z) = -i (cosh κt - (c + iz) sinh κt / κ)`. -/
theorem diracHermiteBiehlerDirichlet_ofReal_const {c : ℝ} {z κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (c : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracHermiteBiehlerDirichlet (fun _ ↦ (c : ℂ)) t z =
      -I * (cosh (t * κ) - (c + I * z) * (sinh (t * κ) / κ)) := by
  rw [diracHermiteBiehlerDirichlet_def, diracFundamentalMatrix_ofReal_const_apply_zero_one hκ hκ2,
    diracFundamentalMatrix_ofReal_const_apply_one_one hκ hκ2]
  linear_combination -(z * (sinh (t * κ) / κ)) * I_sq

end TauCeti
