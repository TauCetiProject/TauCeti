/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Restriction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Difference quotients of restrictions of smooth functions to the lattice

For `f : EuclideanSpace ℝ (Fin n) → X` and a mesh `h`, the forward difference quotient of the
restriction `f ∘ gridPoint h` in a lattice direction `d` is the restriction of the difference
quotient `x ↦ h⁻¹ • (f (x + h d) − f x)` (`fwdQuotFun_comp_gridPoint`). By the mean value
inequality, a difference quotient of `g` with step `h eᵢ` is bounded by `sup ‖Dg‖`, and taking
`g = D^k f` and using that differences commute with derivatives, the `k`th derivative of a
difference quotient of `f` is bounded by `sup ‖D^{k+1} f‖`. Iterating over a multi-index `α`
gives the bound of SymmetricHyperbolicSystems §3.1 (`norm_fwdQuotFunPow_comp_gridPoint_le`):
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

/-- The grid point of a unit lattice vector has norm `|h|`. -/
theorem norm_gridPoint_single (h : ℝ) (i : Fin n) :
    ‖gridPoint h (Pi.single i 1)‖ = |h| := by
  have : gridPoint h (Pi.single i 1) = EuclideanSpace.single i h := by
    ext l
    rcases eq_or_ne l i with rfl | hl
    · simp
    · simp [hl]
  rw [this, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

/-- **Derivatives of a difference quotient.** If `f` is `C^{k+1}` and
`‖iteratedFDeriv ℝ (k + 1) f x‖ ≤ M` for all `x`, then the `k`th derivative of the difference
quotient `x ↦ h⁻¹ • (f (x + h eᵢ) − f x)` is bounded by `M`. -/
theorem norm_iteratedFDeriv_fwdQuot_le (h : ℝ) (i : Fin n) {k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → X} (hf : ContDiff ℝ (k + 1) f) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ (k + 1) f x‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (fun y ↦ h⁻¹ • (f (y + gridPoint h (Pi.single i 1)) - f y)) x‖ ≤ M := by
  set a := gridPoint h (Pi.single i 1)
  have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
  have hshift : ContDiff ℝ k fun y ↦ f (y + a) := hfk.comp (contDiff_id.add contDiff_const)
  rw [iteratedFDeriv_const_smul_apply' ((hshift.sub hfk).contDiffAt),
    fun_iteratedFDeriv_sub_apply hshift.contDiffAt hfk.contDiffAt,
    iteratedFDeriv_comp_add_right]
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (fun y _ ↦ hdiff y)
    (fun y _ ↦ (norm_fderiv_iteratedFDeriv (𝕜 := ℝ)).trans_le (hM y)) convex_univ
    (Set.mem_univ x) (Set.mem_univ (x + a))
  rw [add_sub_cancel_left, norm_gridPoint_single] at hmvt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  rw [norm_smul, norm_inv, Real.norm_eq_abs]
  rcases eq_or_ne h 0 with rfl | hh
  · simpa using hM0
  · calc |h|⁻¹ * ‖iteratedFDeriv ℝ k f (x + a) - iteratedFDeriv ℝ k f x‖
        ≤ |h|⁻¹ * (M * |h|) := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.2 (abs_nonneg h))
      _ = M := by field_simp

/-- **Difference quotients of restrictions.** If `f` is `C^{|α|}` with
`‖iteratedFDeriv ℝ |α| f x‖ ≤ M` for all `x`, then the iterated forward difference quotient
`D₊^α` of its restriction to the lattice of mesh `h` is bounded by `M` at every lattice point. -/
theorem norm_fwdQuotFunPow_comp_gridPoint_le (h : ℝ) (α : Fin n → ℕ)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf : ContDiff ℝ ((∑ i, α i : ℕ) : WithTop ℕ∞) f) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ (∑ i, α i) f x‖ ≤ M) (j : Fin n → ℤ) :
    ‖fwdQuotFunPow h α (f ∘ gridPoint h) j‖ ≤ M := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, ∑ i, α i = k := ⟨_, rfl⟩
  rw [hk] at hf hM
  induction k generalizing α f with
  | zero =>
    have hα : α = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.1 hk) i (Finset.mem_univ i)
    subst hα
    simpa using hM (gridPoint h j)
  | succ k ih =>
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra! h0
      simp [h0] at hk
    set β := α - Pi.single i 1
    have hαβ : α = β + Pi.single i 1 := by
      funext l
      rcases eq_or_ne l i with rfl | hl
      · simp [β]
        omega
      · simp [β, hl]
    have hβ : ∑ l, β l = k := by
      have := congrArg (fun γ : Fin n → ℕ ↦ ∑ l, γ l) hαβ
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] at this
      simp at this
      omega
    rw [hαβ, fwdQuotFunPow_add, mul_apply_eq_comp, fwdQuotFunPow_single,
      fwdQuotFunₗ_apply, fwdQuotFun_comp_gridPoint]
    have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hg : ContDiff ℝ k fun x ↦ h⁻¹ • (f (x + gridPoint h (Pi.single i 1)) - f x) :=
      contDiff_const.smul ((hfk.comp (contDiff_id.add contDiff_const)).sub hfk)
    exact ih β (norm_iteratedFDeriv_fwdQuot_le h i (by exact_mod_cast hf) hM) hg hβ

end TauCeti.SymmetricHyperbolic.LatticeGrid
