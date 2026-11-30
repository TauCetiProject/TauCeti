/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Pair
public import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.QuotientConcave
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.MvPolynomial.NewtonMaclaurin
import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Concave
import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.QuotientElliptic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# The Hessian quotient pairs

For `0 ≤ l < k ≤ n`, the normalized Hessian quotient `(σ_k/σ_l)^{1/(k-l)}`
(`TauCeti.hessianQuotient`) on the Hessian cone `Γ_k ⊆ ℝⁿ` is a concave admissible pair
(`TauCeti.isAdmissiblePair_hessianQuotient`, with `TauCeti.concaveOn_hessianQuotient`):

* smoothness: `σ_k` and `σ_l` are polynomials, positive on `Γ_k`;
* symmetry and homogeneity: `σ_k` and `σ_l` are symmetric and homogeneous of degrees `k` and `l`,
  so their quotient is homogeneous of degree `k - l`;
* ellipticity: `TauCeti.fderiv_hessianQuotient_single_pos`.

No structural constant is asserted for the pure quotient. Adding a positive multiple of a Hessian
pair repairs this: for `1 ≤ p ≤ n` and `c > 0`, the quotient pair
`((σ_k/σ_l)^{1/(k-l)} + c σ_p^{1/p}, Γ_{max(k, p)})` is a concave admissible pair
(`TauCeti.isAdmissiblePair_hessianQuotient_add_esymm_rpow`,
`TauCeti.concaveOn_hessianQuotient_add_esymm_rpow`) with structural constant
`(c binom(n, p)^{1/p} / n)ⁿ` (`TauCeti.hasStructuralConstant_hessianQuotient_add_esymm_rpow`).
The constant uses only the ellipticity of the quotient: the superadditivity of the geometric mean
(`TauCeti.HasStructuralConstant.add`) is applied with the constant `0` for the quotient and the
constant of the Hessian pair (`TauCeti.hasStructuralConstant_esymm_rpow`) for `c σ_p^{1/p}`.

## References

* B. Guo and D. H. Phong, *On L∞ estimates for fully nonlinear partial differential equations*,
  Ann. of Math. 200 (2024), arXiv:2204.12549, the examples after (1.2).
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {n k l : ℕ}

/-- The normalized Hessian quotient is smooth on `Γ_k` for `l < k`. -/
theorem contDiffOn_hessianQuotient (hlk : l < k) {m : WithTop ℕ∞} :
    ContDiffOn ℝ m (hessianQuotient (n := n) k l) (hessianCone n k) := by
  intro μ hμ
  have hk := eval_esymm_pos_of_mem_hessianCone hμ
  have hl := eval_esymm_pos_of_mem_hessianCone (hessianCone_subset_hessianCone hlk.le hμ)
  have hp (j : ℕ) : ContDiff ℝ m fun ν : Fin n → ℝ ↦ eval ν (esymm (Fin n) ℝ j) :=
    (AnalyticOnNhd.eval_mvPolynomial (esymm (Fin n) ℝ j)).contDiff
  have hdiv := (hp k).contDiffAt.div (hp l).contDiffAt hl.ne'
  rw [show hessianQuotient (n := n) k l = fun ν ↦ (eval ν (esymm (Fin n) ℝ k) /
    eval ν (esymm (Fin n) ℝ l)) ^ ((k - l : ℕ) : ℝ)⁻¹ from funext (hessianQuotient_def k l)]
  exact (hdiv.rpow_const_of_ne (div_pos hk hl).ne').contDiffWithinAt

/-- The normalized Hessian quotient is symmetric. -/
theorem hessianQuotient_comp_perm (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℝ) :
    hessianQuotient k l (μ ∘ σ) = hessianQuotient k l μ := by
  simp only [hessianQuotient_def, eval_comp_perm_esymm]

/-- The normalized Hessian quotient is positively homogeneous of degree one on `Γ_k`, for
`l < k`. -/
theorem hessianQuotient_smul (hlk : l < k) {t : ℝ} (ht : 0 < t) {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n k) :
    hessianQuotient k l (t • μ) = t * hessianQuotient k l μ := by
  have hk := eval_esymm_pos_of_mem_hessianCone hμ
  have hl := eval_esymm_pos_of_mem_hessianCone (hessianCone_subset_hessianCone hlk.le hμ)
  have hkl : 0 < k - l := Nat.sub_pos_of_lt hlk
  have ht' : t ^ k / t ^ l = t ^ (k - l) := (pow_sub₀ t ht.ne' hlk.le).symm
  rw [hessianQuotient_def, hessianQuotient_def, (isHomogeneous_esymm k).eval_smul,
    (isHomogeneous_esymm l).eval_smul, mul_div_mul_comm, ht',
    Real.mul_rpow (pow_nonneg ht.le _) (div_pos hk hl).le, Real.pow_rpow_inv_natCast ht.le hkl.ne']

/-- **The Hessian quotient pair** `((σ_k/σ_l)^{1/(k-l)}, Γ_k)` is an admissible pair for
`0 ≤ l < k ≤ n`. -/
theorem isAdmissiblePair_hessianQuotient (hlk : l < k) (hkn : k ≤ n) :
    IsAdmissiblePair (hessianCone n k) (hessianQuotient k l) where
  isAdmissibleCone := isAdmissibleCone_hessianCone (by omega) hkn
  contDiffOn := contDiffOn_hessianQuotient hlk
  apply_comp_perm σ μ _ := hessianQuotient_comp_perm σ μ
  apply_smul ht _ hμ := hessianQuotient_smul hlk ht hμ
  fderiv_single_pos {μ} hμ j := by
    rw [show hessianQuotient (n := n) k l = fun ν ↦ (eval ν (esymm (Fin n) ℝ k) /
      eval ν (esymm (Fin n) ℝ l)) ^ ((k - l : ℕ) : ℝ)⁻¹ from funext (hessianQuotient_def k l)]
    exact fderiv_hessianQuotient_single_pos hμ hlk j

variable {p : ℕ} {c : ℝ}

/-- `Γ_{max(k, p)}` is the intersection of `Γ_k` and `Γ_p`. -/
theorem hessianCone_max_eq_inter (n k p : ℕ) :
    hessianCone n (max k p) = hessianCone n k ∩ hessianCone n p :=
  Set.Subset.antisymm
    (Set.subset_inter (hessianCone_subset_hessianCone (le_max_left k p))
      (hessianCone_subset_hessianCone (le_max_right k p)))
    fun _ ⟨hk, hp⟩ ↦ by
      rcases le_total k p with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]

/-- **The quotient pair** `((σ_k/σ_l)^{1/(k-l)} + c σ_p^{1/p}, Γ_{max(k, p)})` is an admissible
pair for `0 ≤ l < k ≤ n`, `1 ≤ p ≤ n` and `c > 0`. -/
theorem isAdmissiblePair_hessianQuotient_add_esymm_rpow (hlk : l < k) (hkn : k ≤ n)
    (hp : 1 ≤ p) (hpn : p ≤ n) (hc : 0 < c) :
    IsAdmissiblePair (hessianCone n (max k p))
      (hessianQuotient k l + c • fun μ ↦ eval μ (esymm (Fin n) ℝ p) ^ (p : ℝ)⁻¹) := by
  rw [hessianCone_max_eq_inter]
  exact (isAdmissiblePair_hessianQuotient hlk hkn).add
    ((isAdmissiblePair_esymm_rpow hp hpn).const_smul hc)

/-- The quotient pair is concave on `Γ_{max(k, p)}` for `c ≥ 0`. -/
theorem concaveOn_hessianQuotient_add_esymm_rpow (hc : 0 ≤ c) :
    ConcaveOn ℝ (hessianCone n (max k p))
      (hessianQuotient k l + c • fun μ ↦ eval μ (esymm (Fin n) ℝ p) ^ (p : ℝ)⁻¹) :=
  ((concaveOn_hessianQuotient n k l).subset
      (hessianCone_subset_hessianCone (le_max_left k p)) (convex_hessianCone n _)).add
    (((concaveOn_esymm_rpow n p).subset (hessianCone_subset_hessianCone (le_max_right k p))
      (convex_hessianCone n _)).smul hc)

/-- **The structural constant of the quotient pair**: for `0 ≤ l < k ≤ n`, `1 ≤ p ≤ n` and
`c > 0`, the quotient pair `((σ_k/σ_l)^{1/(k-l)} + c σ_p^{1/p}, Γ_{max(k, p)})` satisfies the
structural condition with constant `(c binom(n, p)^{1/p} / n)ⁿ`. -/
theorem hasStructuralConstant_hessianQuotient_add_esymm_rpow (hlk : l < k) (hkn : k ≤ n)
    (hp : 1 ≤ p) (hpn : p ≤ n) (hc : 0 < c) :
    HasStructuralConstant (hessianCone n (max k p))
      (hessianQuotient k l + c • fun μ ↦ eval μ (esymm (Fin n) ℝ p) ^ (p : ℝ)⁻¹)
      ((c * (n.choose p : ℝ) ^ (p : ℝ)⁻¹ / n) ^ n) := by
  have hq := isAdmissiblePair_hessianQuotient hlk hkn
  have hs := (hasStructuralConstant_esymm_rpow hp hpn).const_smul hc.le
  simp only [Fintype.card_fin] at hs
  rw [← mul_pow, ← mul_div_assoc] at hs
  have h0 : HasStructuralConstant (hessianCone n k) (hessianQuotient k l)
      ((0 : ℝ) ^ Fintype.card (Fin n)) := by
    rw [Fintype.card_fin, zero_pow (by omega)]
    exact hq.hasStructuralConstant_zero
  have := h0.add (by simpa only [Fintype.card_fin] using hs) hq
    ((isAdmissiblePair_esymm_rpow hp hpn).const_smul hc) le_rfl (by positivity)
  rw [hessianCone_max_eq_inter]
  simpa only [zero_add, Fintype.card_fin] using this

end TauCeti
