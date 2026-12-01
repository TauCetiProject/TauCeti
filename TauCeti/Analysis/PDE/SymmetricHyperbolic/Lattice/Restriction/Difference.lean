/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Restriction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Analysis.Calculus.ContDiff.Translation

/-!
# Difference quotients of restrictions of smooth functions to the lattice

For `f : EuclideanSpace ℝ (Fin n) → X` and a mesh `h`, the forward difference quotient of the
restriction `f ∘ gridPoint h` in a lattice direction `d` is the restriction of the difference
quotient `x ↦ h⁻¹ • (f (x + h d) − f x)` (`fwdQuotFun_comp_gridPoint`). By the mean value
inequality for the derivatives of a difference
(`ContDiff.norm_iteratedFDeriv_sub_comp_add_right_le`), the `k`th derivative of a difference
quotient of `f` with step `h eᵢ` is bounded by `sup ‖D^{k+1} f‖`. Iterating over a multi-index
`α` bounds lattice difference quotients of restrictions by sup norms of derivatives, as needed
for consistency estimates of difference schemes (`norm_fwdQuotFunPow_comp_gridPoint_le`):
if `f` is `C^{|α|}` and `‖iteratedFDeriv ℝ |α| f x‖ ≤ M` for all `x`, then

    ‖D₊^α (f ∘ gridPoint h) j‖ ≤ M      for every lattice point `j` and every mesh `h`.
-/

public section

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The forward difference quotient of a restriction to the lattice is the restriction of the
difference quotient with step `h d`. -/
theorem fwdQuotFun_comp_gridPoint (h : ℝ) (d : Fin n → ℤ) (f : EuclideanSpace ℝ (Fin n) → X) :
    fwdQuotFun h d (f ∘ gridPoint h) =
      (fun x ↦ h⁻¹ • (f (x + gridPoint h d) - f x)) ∘ gridPoint h := by
  funext j
  simp

/-- **Difference quotients of restrictions.** If `f` is `C^{|α|}` with
`‖iteratedFDeriv ℝ |α| f x‖ ≤ M` for all `x`, then the iterated forward difference quotient
`D₊^α` of its restriction to the lattice of mesh `h` is bounded by `M` at every lattice point. -/
theorem norm_fwdQuotFunPow_comp_gridPoint_le (h : ℝ) (α : Fin n → ℕ)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf : ContDiff ℝ ((∑ i, α i : ℕ) : WithTop ℕ∞) f) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ (∑ i, α i) f x‖ ≤ M) (j : Fin n → ℤ) :
    ‖fwdQuotFunPow h α (f ∘ gridPoint h) j‖ ≤ M := by
  induction α using multiIndex_induction_add_single generalizing f M with
  | zero =>
    have h0 : ∑ l, (0 : Fin n → ℕ) l = 0 := Finset.sum_eq_zero fun _ _ ↦ rfl
    rw [h0] at hM
    simpa using hM (gridPoint h j)
  | add_single α i ih =>
    have hsum : ∑ l, (α + Pi.single i 1 : Fin n → ℕ) l = ∑ l, α l + 1 := by
      simp [Finset.sum_add_distrib]
    rw [hsum] at hf hM
    generalize ∑ l, α l = k at hf hM ih
    rw [fwdQuotFunPow_add, mul_apply_eq_comp, fwdQuotFunPow_single,
      fwdQuotFunₗ_apply, fwdQuotFun_comp_gridPoint]
    set a := gridPoint h (Pi.single i 1)
    have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hshift : ContDiff ℝ k fun x ↦ f (x + a) := hfk.comp (contDiff_id.add contDiff_const)
    have hg : ContDiff ℝ k fun x ↦ h⁻¹ • (f (x + a) - f x) := contDiff_const.smul (hshift.sub hfk)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hgM : ∀ x, ‖iteratedFDeriv ℝ k (fun x ↦ h⁻¹ • (f (x + a) - f x)) x‖ ≤ M := by
      intro x
      have hdiff := ContDiff.norm_iteratedFDeriv_sub_comp_add_right_le (by exact_mod_cast hf) hM a x
      rw [norm_gridPoint_single] at hdiff
      rw [iteratedFDeriv_const_smul_apply' (hshift.sub hfk).contDiffAt, norm_smul, norm_inv,
        Real.norm_eq_abs]
      rcases eq_or_ne h 0 with rfl | hh
      · simpa using hM0
      · calc |h|⁻¹ * ‖iteratedFDeriv ℝ k (fun y ↦ f (y + a) - f y) x‖
            ≤ |h|⁻¹ * (M * |h|) := by gcongr
          _ = M := by field_simp
    exact ih hg hgM

end TauCeti.SymmetricHyperbolic.LatticeGrid
