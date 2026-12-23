/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.RightFDeriv.Basic
import TauCeti.Data.Matrix.Basis
public import Mathlib.Analysis.Matrix.Normed

/-!
# The Casimir operator of right derivatives on matrices

For `F : Matrix ι ι 𝕜 → E`, `TauCeti.rightFDerivCasimir 𝕜 F p` is `∑ a b, T_{E_ab} T_{E_ba} F p`,
the Casimir element of `𝔤𝔩_n` acting by the right derivatives `T_X = TauCeti.rightFDeriv 𝕜 X`.

* `TauCeti.rightFDerivCasimir_comp_mul_left`, `TauCeti.rightFDerivCasimir_comp_mul_right`: on
  analytic functions it commutes with left translations and with right translations by invertible
  matrices; the second uses `Matrix.sum_bilin_conj_single`.
* `TauCeti.rightFDerivCasimir_eq_smul_of_eventually`: if near `p` the function `φ` is killed by
  `T_{E_ab}` for `a ≠ b` with `o b ≤ o a` and is an eigenfunction of `T_{E_aa}` with eigenvalue
  `ν_a`, then `φ` is an eigenfunction of the Casimir operator at `p` with eigenvalue
  `∑ ν_a² + ∑_{o b < o a} (ν_a - ν_b)`.

## References

New; used for the Casimir eigenvalue of Flensted-Jensen's function `c_λ`, which
`casimir_dsCoeffSmooth` in `src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean` of
[leanprover-community/riemann-hypothesis][rh] at `bc0e48a9c6` (Apache 2.0, Copyright 2026
Anthropic, PBC) computes directly on `U(p, q)`. Here the right derivatives and the Casimir
operator act on functions on the whole algebra, where translations and integrals are easier to
handle.

[rh]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6
-/

public section

open Filter Topology Matrix Finset

open scoped Matrix.Norms.Operator

namespace TauCeti

variable {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜) in
/-- The Casimir operator `∑ a b, T_{E_ab} T_{E_ba}` of the right derivatives at `p`. -/
noncomputable def rightFDerivCasimir (F : Matrix ι ι 𝕜 → E) (p : Matrix ι ι 𝕜) : E :=
  ∑ a, ∑ b, rightFDeriv 𝕜 (single a b 1) (rightFDeriv 𝕜 (single b a 1) F) p

variable (𝕜) in
theorem rightFDerivCasimir_def (F : Matrix ι ι 𝕜 → E) (p : Matrix ι ι 𝕜) :
    rightFDerivCasimir 𝕜 F p =
      ∑ a, ∑ b, rightFDeriv 𝕜 (single a b 1) (rightFDeriv 𝕜 (single b a 1) F) p :=
  (rfl)

/-- The Casimir operator at `p` depends only on the germ at `p`. -/
theorem rightFDerivCasimir_congr {F G : Matrix ι ι 𝕜 → E} {p : Matrix ι ι 𝕜} (h : F =ᶠ[𝓝 p] G) :
    rightFDerivCasimir 𝕜 F p = rightFDerivCasimir 𝕜 G p := by
  simp only [rightFDerivCasimir_def]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦
    (rightFDeriv_eventuallyEq _ (rightFDeriv_eventuallyEq _ h)).self_of_nhds

/-- The Casimir operator is homogeneous. -/
theorem rightFDerivCasimir_const_smul (c : 𝕜) (F : Matrix ι ι 𝕜 → E) (p : Matrix ι ι 𝕜) :
    rightFDerivCasimir 𝕜 (fun q ↦ c • F q) p = c • rightFDerivCasimir 𝕜 F p := by
  simp only [rightFDerivCasimir_def, rightFDeriv_const_smul, Finset.smul_sum]

variable [CompleteSpace E]

/-- The Casimir operator commutes with left translations. -/
theorem rightFDerivCasimir_comp_mul_left (c : Matrix ι ι 𝕜) {F : Matrix ι ι 𝕜 → E}
    {p : Matrix ι ι 𝕜} (hF : AnalyticAt 𝕜 F (c * p)) :
    rightFDerivCasimir 𝕜 (fun q ↦ F (c * q)) p = rightFDerivCasimir 𝕜 F (c * p) := by
  simp only [rightFDerivCasimir_def, rightFDeriv_rightFDeriv_comp_mul_left _ _ c hF]

/-- The second right derivatives at `q` as a bilinear map. -/
private noncomputable def secondRightFDeriv (F : Matrix ι ι 𝕜 → E) (q : Matrix ι ι 𝕜) :
    Matrix ι ι 𝕜 →ₗ[𝕜] Matrix ι ι 𝕜 →ₗ[𝕜] E :=
  LinearMap.mk₂ 𝕜 (fun U V ↦ fderiv 𝕜 (fderiv 𝕜 F) q (q * U) (q * V) + fderiv 𝕜 F q (q * U * V))
    (fun _ _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]; abel)
    (fun _ _ _ ↦ by simp [smul_add])
    (fun _ _ _ ↦ by simp only [Matrix.mul_add, map_add]; abel)
    (fun _ _ _ ↦ by simp only [Matrix.mul_smul, map_smul, smul_add])

/-- The Casimir operator commutes with right translations by invertible matrices. -/
theorem rightFDerivCasimir_comp_mul_right {k k' : Matrix ι ι 𝕜} (hk : k * k' = 1)
    {F : Matrix ι ι 𝕜 → E} {p : Matrix ι ι 𝕜} (hF : AnalyticAt 𝕜 F (p * k)) :
    rightFDerivCasimir 𝕜 (fun q ↦ F (q * k)) p = rightFDerivCasimir 𝕜 F (p * k) := by
  simp only [rightFDerivCasimir_def, rightFDeriv_rightFDeriv_comp_mul_right _ _ hk hF]
  have hβ (U V : Matrix ι ι 𝕜) :
      rightFDeriv 𝕜 U (rightFDeriv 𝕜 V F) (p * k) = secondRightFDeriv F (p * k) U V :=
    rightFDeriv_rightFDeriv hF
  simp only [hβ]
  exact sum_bilin_conj_single _ (mul_eq_one_comm.1 hk)

/-- **The Casimir value of a function that is a highest weight vector near `p`.** Let `φ` be
analytic at `p`, and near `p` let `T_{E_ab} φ = 0` and `T_{E_aa} φ = ν_a φ` for `o b ≤ o a`,
`a ≠ b`. Then `∑ a b, T_{E_ab} T_{E_ba} φ p = (∑ ν_a² + ∑_{o b < o a} (ν_a - ν_b)) φ p`. -/
theorem rightFDerivCasimir_eq_smul_of_eventually (o : ι → ℤ) (ν : ι → 𝕜) {φ : Matrix ι ι 𝕜 → E}
    {p : Matrix ι ι 𝕜} (hφ : AnalyticAt 𝕜 φ p)
    (h : ∀ᶠ q in 𝓝 p, ∀ a b, ¬o a < o b →
      rightFDeriv 𝕜 (single a b 1) φ q = (if a = b then ν a else 0) • φ q) :
    rightFDerivCasimir 𝕜 φ p =
      (∑ a, ν a ^ 2 + ∑ a, ∑ b ∈ univ.filter (fun b ↦ o b < o a), (ν a - ν b)) • φ p := by
  have hp := h.self_of_nhds
  have hterm (a b : ι) : rightFDeriv 𝕜 (single a b 1) (rightFDeriv 𝕜 (single b a 1) φ) p =
      ((if a = b then ν a ^ 2 else 0) + (if o b < o a then ν a - ν b else 0)) • φ p := by
    have hpa := hp a a (lt_irrefl _)
    have hpb := hp b b (lt_irrefl _)
    simp only [↓reduceIte] at hpa hpb
    by_cases hba : o b < o a
    · have hab : a ≠ b := by rintro rfl; exact lt_irrefl _ hba
      have h0 : rightFDeriv 𝕜 (single b a 1) (rightFDeriv 𝕜 (single a b 1) φ) p = 0 := by
        rw [rightFDeriv_rightFDeriv_of_eventuallyEq_smul (c := 0) hφ.differentiableAt
          (h.mono fun q hq ↦ by simpa [hab] using hq a b (lt_asymm hba)), zero_smul]
      have hcomm := rightFDeriv_rightFDeriv_sub (X := single a b (1 : 𝕜)) (Y := single b a 1) hφ
      have hs : single a b (1 : 𝕜) * single b a 1 - single b a 1 * single a b 1 =
          single a a 1 - single b b 1 := by
        simp [single_mul_single_same]
      rw [hs, rightFDeriv_sub_left, h0, sub_zero, hpa, hpb] at hcomm
      simp only [hcomm, hab, hba, ↓reduceIte, sub_smul, zero_add]
    · rw [rightFDeriv_rightFDeriv_of_eventuallyEq_smul hφ.differentiableAt
        (h.mono fun q hq ↦ hq b a hba)]
      by_cases hab : a = b
      · subst hab
        simp only [hpa, hba, ↓reduceIte, smul_smul, sq, add_zero]
      · simp only [Ne.symm hab, hab, hba, ↓reduceIte, zero_smul, add_zero]
  simp only [rightFDerivCasimir_def, hterm, ← Finset.sum_smul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_filter, ite_true]

end TauCeti
