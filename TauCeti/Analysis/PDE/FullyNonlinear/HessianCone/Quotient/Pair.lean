/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Pair
public import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Quotient.Concave
import TauCeti.Analysis.MvPolynomial.NewtonMaclaurin
import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Concave
import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Quotient.Elliptic

/-!
# The Hessian quotient pairs

For `0 ≤ l < k ≤ n`, the normalized Hessian quotient `(σ_k/σ_l)^{1/(k-l)}`
(`TauCeti.hessianQuotient`) on the Hessian cone `Γ_k ⊆ ℝⁿ` is a concave admissible pair
(`TauCeti.isAdmissiblePair_hessianQuotient`, with `TauCeti.concaveOn_hessianQuotient`):

* smoothness: `TauCeti.contDiffOn_hessianQuotient`;
* symmetry and homogeneity: `TauCeti.hessianQuotient_comp_perm` and
  `TauCeti.hessianQuotient_smul`;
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

/-- **The Hessian quotient pair** `((σ_k/σ_l)^{1/(k-l)}, Γ_k)` is an admissible pair for
`0 ≤ l < k ≤ n`. -/
theorem isAdmissiblePair_hessianQuotient (hlk : l < k) (hkn : k ≤ n) :
    IsAdmissiblePair (hessianCone n k) (hessianQuotient k l) where
  isAdmissibleCone := isAdmissibleCone_hessianCone (by omega) hkn
  contDiffOn := contDiffOn_hessianQuotient n k l
  apply_comp_perm σ μ _ := hessianQuotient_comp_perm k l σ μ
  apply_smul ht _ hμ := hessianQuotient_smul hlk ht hμ
  fderiv_single_pos hμ j := fderiv_hessianQuotient_single_pos hμ hlk j

variable {p : ℕ} {c : ℝ}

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
  have h0 : HasStructuralConstant (hessianCone n k) (hessianQuotient k l)
      ((0 : ℝ) ^ Fintype.card (Fin n)) := by
    simpa only [Fintype.card_fin, zero_pow (by omega : n ≠ 0)] using hq.hasStructuralConstant_zero
  have hs : HasStructuralConstant (hessianCone n p)
      (c • fun μ ↦ eval μ (esymm (Fin n) ℝ p) ^ (p : ℝ)⁻¹)
      ((c * (n.choose p : ℝ) ^ (p : ℝ)⁻¹ / n) ^ Fintype.card (Fin n)) := by
    simpa only [Fintype.card_fin, mul_div_assoc, mul_pow] using
      (hasStructuralConstant_esymm_rpow hp hpn).const_smul hc.le
  have := h0.add hs hq ((isAdmissiblePair_esymm_rpow hp hpn).const_smul hc) le_rfl
    (by positivity)
  rw [hessianCone_max_eq_inter]
  simpa only [zero_add, Fintype.card_fin] using this

end TauCeti
