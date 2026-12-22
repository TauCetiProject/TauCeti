/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.BoundaryLayer.OuterExpansion
public import TauCeti.Analysis.ODE.SecondOrder.Comparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The first-order composite approximation of a boundary layer problem

Consider `ε u'' + a u' + b u = f` on `[0, 1]` (`TauCeti.bvpOperator`) with `u 0 = A₀`, `u 1 = A₁`
and a convection coefficient `a ≥ α > 0`, so that the boundary layer sits at `x = 0`. Let
`u₀ = TauCeti.outerCoeff a b f A₁ 0` be the reduced solution, `a u₀' + b u₀ = f` with `u₀ 1 = A₁`.
The first-order composite approximation

`u₀ x + (A₀ - u₀ 0) e^{-a(0) x / ε}`

adds to `u₀` the inner solution of the layer at `0`. For data `a`, `b`, `f` of class `C¹` it is
uniformly `O(ε)`-close to the solution on `[0, 1]` once `ε` is small
(`TauCeti.abs_sub_firstOrderComposite_le`); the zeroth-order coefficient `b` may have either sign.

The residual of the composite is `-ε u₀''` plus the layer term
`-(A₀ - u₀ 0) (a(0) (a(0) - a x) / ε + b x) e^{-a(0) x / ε}`. Since `|a(0) - a x| ≤ L x`, the layer
term is bounded by a multiple of `e^{-α x / (2 ε)}`, of size `1` but concentrated in a layer of
width `ε`; the stability estimate with a layer residual
(`TauCeti.abs_le_of_convection_of_small_of_layer`) turns it into an error of order `ε`, without the
second inner term that a truncation argument would use. The boundary errors are `0` at `x = 0` and
`(A₀ - u₀ 0) e^{-a(0) / ε} = O(ε)` at `x = 1`.

## Main results

* `TauCeti.abs_sub_firstOrderComposite_le`: the composite approximation is uniformly `O(ε)`.

## References

* R. E. O'Malley, Jr., *Singular Perturbation Methods for Ordinary Differential Equations*, Applied
  Mathematical Sciences 89, Springer, 1991, §3A, pp. 93–98 (for smooth data).
* M. H. Holmes, *Introduction to Perturbation Methods*, 2nd ed., Texts in Applied Mathematics 20,
  Springer, 2013, §2.2, (2.16), p. 63 (the composite for an example).
* H.-G. Roos, M. Stynes and L. Tobiska, *Robust Numerical Methods for Singularly Perturbed
  Differential Equations*, 2nd ed., Springer, 2008, Part I, §1.1.1, Theorem 1.4, pp. 14–15 (the
  case `m = 0`, reflected, for `b ≤ 0` in the present sign convention).
-/

public section

open Set

namespace TauCeti

/-- The residual of the composite `u₀ + c e^{-λ y / ε}` for a solution `u` of
`ε u'' + a u' + b u = f`, where `a u₀' + b u₀ = f`: the image of `u - (u₀ + c e^{-λ y / ε})` is
`-ε u₀'' - c (λ (λ - a y) / ε + b y) e^{-λ y / ε}`. -/
private theorem bvpOperator_sub_composite {ε lam c y : ℝ} {a b f u u₀ : ℝ → ℝ} (hε : ε ≠ 0)
    (hu : ContDiffAt ℝ 2 u y) (hu₀ : ContDiffAt ℝ 2 u₀ y) (hL : bvpOperator ε a b u y = f y)
    (h₀ : a y * deriv u₀ y + b y * u₀ y = f y) :
    bvpOperator ε a b (u - (u₀ + c • fun y ↦ Real.exp (-lam * y / ε))) y =
      -(ε * iteratedDeriv 2 u₀ y) - c * (lam * (lam - a y) / ε + b y) *
        Real.exp (-lam * y / ε) := by
  have hφ : (fun y ↦ Real.exp (-lam * y / ε)) = fun y ↦ Real.exp (-lam / ε * y + 0) := by
    funext y; ring_nf
  have hφC : ContDiffAt ℝ 2 (c • fun y ↦ Real.exp (-lam * y / ε)) y :=
    (by fun_prop : ContDiffAt ℝ 2 (fun y ↦ Real.exp (-lam * y / ε)) y).const_smul c
  have hsum : ContDiffAt ℝ 2 (u₀ + c • fun y ↦ Real.exp (-lam * y / ε)) y := hu₀.add hφC
  rw [bvpOperator_sub hu hsum, bvpOperator_add hu₀ hφC, bvpOperator_const_smul, hφ,
    bvpOperator_exp, hL, bvpOperator_def ε a b u₀,
    show -lam / ε * y + 0 = -lam * y / ε by ring]
  field_simp
  linear_combination (-ε) * h₀

/-- The layer term decays at half the rate: if `2 γ ≤ λ` with `γ > 0`, then for `s ≥ 0`,
`(λ L s + B) e^{-λ s} ≤ (λ L / γ + B) e^{-γ s}` whenever `λ L ≥ 0` and `B ≥ 0`. -/
private theorem add_mul_exp_neg_le {lam γ L B s : ℝ} (hγ : 0 < γ) (hlam : 2 * γ ≤ lam)
    (hL : 0 ≤ lam * L) (hB : 0 ≤ B) (hs : 0 ≤ s) :
    (lam * L * s + B) * Real.exp (-lam * s) ≤ (lam * L / γ + B) * Real.exp (-γ * s) := by
  have he : Real.exp (-lam * s) ≤ Real.exp (-γ * s) * Real.exp (-γ * s) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have hφ1 : Real.exp (-γ * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  -- `s e^{-γ s} ≤ γ⁻¹`, from `t e^{-t} ≤ e^{-1} ≤ 1`
  have hs' : γ * s * Real.exp (-γ * s) ≤ 1 := by
    rw [neg_mul]
    exact (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.2 (by norm_num))
  have hs'' : s * Real.exp (-γ * s) ≤ 1 / γ := by
    rw [le_div_iff₀ hγ]; linarith
  calc (lam * L * s + B) * Real.exp (-lam * s)
      ≤ (lam * L * s + B) * (Real.exp (-γ * s) * Real.exp (-γ * s)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = lam * L * (s * Real.exp (-γ * s)) * Real.exp (-γ * s) +
        B * Real.exp (-γ * s) * Real.exp (-γ * s) := by ring
    _ ≤ lam * L * (1 / γ) * Real.exp (-γ * s) + B * Real.exp (-γ * s) * 1 := by
        gcongr
    _ = (lam * L / γ + B) * Real.exp (-γ * s) := by ring

/-- The residual bound of the composite: with `|u₀''| ≤ M`, `|b y| ≤ B` and `|λ - a y| ≤ L y` at a
point `y ≥ 0`, and `2 γ ≤ λ`, the residual `-ε u₀'' - c (λ (λ - a y) / ε + b y) e^{-λ y / ε}` is at
most `ε M + |c| (λ L / γ + B) e^{-γ y / ε}` in absolute value. -/
private theorem abs_composite_residual_le {ε lam γ c u₂ ay by' y M L B : ℝ} (hε : 0 < ε)
    (hγ : 0 < γ) (hlam : 2 * γ ≤ lam) (hL : 0 ≤ L) (hB : 0 ≤ B) (hy : 0 ≤ y) (hu₂ : |u₂| ≤ M)
    (hb : |by'| ≤ B) (ha : |lam - ay| ≤ L * y) :
    |-(ε * u₂) - c * (lam * (lam - ay) / ε + by') * Real.exp (-lam * y / ε)| ≤
      ε * M + |c| * (lam * L / γ + B) * Real.exp (-γ * y / ε) := by
  have hlam0 : 0 < lam := by linarith
  have hlayer : |lam * (lam - ay) / ε + by'| ≤ lam * L * (y / ε) + B := by
    calc |lam * (lam - ay) / ε + by'| ≤ lam * |lam - ay| / ε + |by'| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_div, abs_mul, abs_of_pos hlam0, abs_of_pos hε]
      _ ≤ lam * (L * y) / ε + B := by gcongr
      _ = lam * L * (y / ε) + B := by ring
  have hdecay := add_mul_exp_neg_le hγ hlam (mul_nonneg hlam0.le hL) hB (div_nonneg hy hε.le)
  rw [show -lam * (y / ε) = -lam * y / ε by ring, show -γ * (y / ε) = -γ * y / ε by ring]
    at hdecay
  calc |-(ε * u₂) - c * (lam * (lam - ay) / ε + by') * Real.exp (-lam * y / ε)|
      ≤ ε * |u₂| + |c| * |lam * (lam - ay) / ε + by'| * Real.exp (-lam * y / ε) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hε, abs_of_pos (Real.exp_pos _)]
    _ ≤ ε * M + |c| * (lam * L * (y / ε) + B) * Real.exp (-lam * y / ε) := by gcongr
    _ ≤ ε * M + |c| * (lam * L / γ + B) * Real.exp (-γ * y / ε) := by
        have := mul_le_mul_of_nonneg_left hdecay (abs_nonneg c)
        linarith

/-- The reduced solution `u₀ = outerCoeff a b f β 0` for `C¹` data with `a ≠ 0` on `[0, 1]`: it is
`C²` on an open set `J ⊇ [0, 1]`, where it solves `a u₀' + b u₀ = f`. -/
private theorem exists_contDiffOn_outerCoeff_zero {a b f : ℝ → ℝ} {β : ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (hf : ContDiff ℝ 1 f) (ha0 : ∀ x ∈ Icc (0 : ℝ) 1, a x ≠ 0) :
    ∃ J : Set ℝ, IsOpen J ∧ Icc 0 1 ⊆ J ∧ ContDiffOn ℝ 2 (outerCoeff a b f β 0) J ∧
      ∀ x ∈ J, a x * deriv (outerCoeff a b f β 0) x + b x * outerCoeff a b f β 0 x = f x := by
  -- the connected component of `{a ≠ 0}` containing `[0, 1]`
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hU : IsOpen {x | a x ≠ 0} := isOpen_ne_fun ha.continuous continuous_const
  set J := connectedComponentIn {x | a x ≠ 0} 1
  have hJ : IsOpen J := hU.connectedComponentIn
  have hJc : J.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  have hIJ : Icc 0 1 ⊆ J := isPreconnected_Icc.subset_connectedComponentIn h1 ha0
  have haJ : ∀ x ∈ J, a x ≠ 0 := fun x hx ↦ connectedComponentIn_subset _ _ hx
  refine ⟨J, hJ, hIJ, ?_, fun x hx ↦ mul_deriv_outerCoeff_zero_add hJc (hIJ h1) haJ
    ha.continuous.continuousOn hb.continuous.continuousOn hf.continuous.continuousOn
    (hJ.mem_nhds hx)⟩
  have h := contDiffOn_outerCoeff (β := β) (m := 1) (k := 0) hJ hJc (hIJ h1) haJ
    (by simpa using ha.contDiffOn) (by simpa using hb.contDiffOn) (by simpa using hf.contDiffOn)
  exact_mod_cast h

/-- The composite estimate with explicit constants, for any `u₀` that is `C²` near `[0, 1]` and
solves `a u₀' + b u₀ = f` on `(0, 1)`, given `|u₀''| ≤ M`, `|b| ≤ B` and `|a 0 - a y| ≤ L y` on
`(0, 1)` and the smallness of `ε` of `TauCeti.abs_le_of_convection_of_small_of_layer` for
`γ = α / 2`. -/
private theorem abs_sub_composite_le_of_bounds {ε α A₀ M B L : ℝ} {a b f u u₀ : ℝ → ℝ}
    (hε : 0 < ε) (hα : 0 < α) (haα : ∀ y ∈ Ioo (0 : ℝ) 1, α ≤ a y) (ha0 : α ≤ a 0)
    (hM : ∀ y ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 u₀ y| ≤ M) (hB : ∀ y ∈ Ioo (0 : ℝ) 1, |b y| ≤ B)
    (hL : ∀ y ∈ Ioo (0 : ℝ) 1, |a 0 - a y| ≤ L * y) (hM0 : 0 ≤ M) (hB0 : 0 ≤ B) (hL0 : 0 ≤ L)
    (hsmall : ε ≤ α ^ 2 / (2 * (B + 1) ^ 2)) (hsmall' : ε ≤ α ^ 2 / (8 * (B + 1)))
    (hu₀ : ContinuousOn u₀ (Icc 0 1)) (hu₀' : ∀ y ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u₀ y)
    (heq₀ : ∀ y ∈ Ioo (0 : ℝ) 1, a y * deriv u₀ y + b y * u₀ y = f y)
    (hu : ContinuousOn u (Icc 0 1)) (hu' : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (hL' : ∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x) (hu0 : u 0 = A₀) (hu1 : u 1 = u₀ 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |u x - u₀ x - (A₀ - u₀ 0) * Real.exp (-(a 0) * x / ε)| ≤
      Real.exp ((B + 1) / α * (1 - 0)) * (|A₀ - u₀ 0| / α + 2 * M +
        8 * (|A₀ - u₀ 0| * (a 0 * L / (α / 2) + B)) / α ^ 2) * ε := by
  set c := A₀ - u₀ 0
  set Q := |c| * (a 0 * L / (α / 2) + B)
  have hQ0 : 0 ≤ Q := by have := hα.trans_le ha0; positivity
  have h := abs_le_of_convection_of_small_of_layer
    (w := u - (u₀ + c • fun y ↦ Real.exp (-(a 0) * y / ε))) (P := ε * M) (Q := Q) hε
    (half_pos hα) (half_lt_self hα) haα hB0 (fun y hy ↦ (le_abs_self _).trans (hB y hy)) hsmall
    (hsmall'.trans_eq (by field_simp; ring)) (by positivity) hQ0 (hu.sub (hu₀.add (by fun_prop)))
    (fun y hy ↦ (hu' y hy).sub ((hu₀' y hy).add (by fun_prop))) (fun y hy ↦ ?_) x hx
  · -- the boundary errors are `0` at `0` and `|c| e^{-a(0) / ε} ≤ |c| ε / α` at `1`
    have hw0 : (u - (u₀ + c • fun y ↦ Real.exp (-(a 0) * y / ε))) 0 = 0 := by simp [hu0, c]
    have hw1 : |(u - (u₀ + c • fun y ↦ Real.exp (-(a 0) * y / ε))) 1| =
        |c| * Real.exp (-(a 0) / ε) := by simp [hu1, abs_mul, neg_div]
    have hexp : Real.exp (-(a 0) / ε) ≤ ε / α := by
      calc Real.exp (-(a 0) / ε) ≤ Real.exp (-(α / ε)) :=
            Real.exp_le_exp.2 (by rw [neg_div, neg_le_neg_iff]; gcongr)
        _ ≤ ε / α := by simpa using exp_neg_le_factorial_div_pow (div_pos hα hε) 1
    have hφ : Real.exp (-(α / 2) * (x - 0) / ε) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.1]) hε.le)
    rw [hw0, abs_zero, hw1, max_eq_right (by positivity)] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← sub_sub] at h
    refine h.trans ?_
    have hcε : |c| * Real.exp (-(a 0) / ε) ≤ |c| / α * ε :=
      (mul_le_mul_of_nonneg_left hexp (abs_nonneg _)).trans_eq (by ring)
    have hl : 2 * Q * ε / (α / 2 * (α - α / 2)) * Real.exp (-(α / 2) * (x - 0) / ε) ≤
        8 * Q / α ^ 2 * ε := by
      rw [show 2 * Q * ε / (α / 2 * (α - α / 2)) = 8 * Q / α ^ 2 * ε by field_simp; ring]
      exact mul_le_of_le_one_right (by positivity) hφ
    calc _ ≤ Real.exp ((B + 1) / α * (1 - 0)) * (|c| / α * ε + 2 * (ε * M) + 8 * Q / α ^ 2 * ε) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by ring
  · -- the residual: `|L w| ≤ ε M + Q e^{-α y / (2 ε)}`
    rw [bvpOperator_sub_composite hε.ne' (hu' y hy) (hu₀' y hy) (hL' y hy) (heq₀ y hy), sub_zero,
      show -(α / 2) * y / ε = -(α / 2) * y / ε from rfl]
    simpa only [sub_zero] using abs_composite_residual_le hε (half_pos hα) (by linarith) hL0 hB0
      hy.1.le (hM y hy) (hB y hy) (hL y hy)

/-- **The first-order composite approximation.** Let `a`, `b`, `f` be of class `C¹` with
`a ≥ α > 0` on `[0, 1]`, and let `u₀ = outerCoeff a b f A₁ 0` be the reduced solution. There are
`K` and `ε₀ > 0` such that for `0 < ε < ε₀` every solution `u` of `ε u'' + a u' + b u = f` on
`(0, 1)`, continuous on `[0, 1]` and `C²` on `(0, 1)`, with `u 0 = A₀` and `u 1 = A₁`, satisfies

`|u x - u₀ x - (A₀ - u₀ 0) e^{-a(0) x / ε}| ≤ K ε` on `[0, 1]`.

The zeroth-order coefficient `b` may have either sign. -/
theorem abs_sub_firstOrderComposite_le {α A₀ A₁ : ℝ} {a b f : ℝ → ℝ} (hα : 0 < α)
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hf : ContDiff ℝ 1 f)
    (haα : ∀ x ∈ Icc (0 : ℝ) 1, α ≤ a x) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x) → u 0 = A₀ → u 1 = A₁ →
      ∀ x ∈ Icc (0 : ℝ) 1, |u x - outerCoeff a b f A₁ 0 x -
        (A₀ - outerCoeff a b f A₁ 0 0) * Real.exp (-(a 0) * x / ε)| ≤ K * ε := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨J, hJ, hIJ, hu₀, heq₀⟩ := exists_contDiffOn_outerCoeff_zero (β := A₁) ha hb hf
    fun x hx ↦ (hα.trans_le (haα x hx)).ne'
  -- bounds for `u₀''` and `b`, and a Lipschitz constant for `a`, on `[0, 1]`
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((ContDiffOn.iteratedDeriv_of_isOpen (m := 0) (n := 2) (by simpa using hu₀)
      hJ).continuousOn.mono hIJ)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hb.continuous.continuousOn
  obtain ⟨L, hL⟩ := ha.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (0 : ℝ) 1)
    isCompact_Icc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0I)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0I)
  set c := A₀ - outerCoeff a b f A₁ 0 0
  refine ⟨Real.exp ((B + 1) / α * (1 - 0)) *
      (|c| / α + 2 * M + 8 * (|c| * (a 0 * L / (α / 2) + B)) / α ^ 2),
    min (α ^ 2 / (2 * (B + 1) ^ 2)) (α ^ 2 / (8 * (B + 1))),
    lt_min (by positivity) (by positivity), ?_⟩
  rintro ε ⟨hε, hε₀⟩ u hu hu' hL' hu0 hu1 x hx
  refine abs_sub_composite_le_of_bounds hε hα (fun y hy ↦ haα y (Ioo_subset_Icc_self hy))
    (haα 0 h0I) (fun y hy ↦ by simpa using hM y (Ioo_subset_Icc_self hy))
    (fun y hy ↦ by simpa using hB y (Ioo_subset_Icc_self hy)) (fun y hy ↦ ?_) hM0 hB0
    L.val_nonneg
    (hε₀.le.trans (min_le_left _ _)) (hε₀.le.trans (min_le_right _ _))
    (hu₀.continuousOn.mono hIJ) (fun y hy ↦ hu₀.contDiffAt (hJ.mem_nhds (hIJ
      (Ioo_subset_Icc_self hy)))) (fun y hy ↦ heq₀ y (hIJ (Ioo_subset_Icc_self hy))) hu hu' hL'
    hu0 (by rw [hu1, outerCoeff_zero_apply_one]) hx
  simpa [Real.dist_eq, abs_of_nonneg hy.1.le] using
    hL.dist_le_mul 0 h0I y (Ioo_subset_Icc_self hy)

end TauCeti
