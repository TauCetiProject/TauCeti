/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.DirichletForm
public import TauCeti.Probability.MarkovChain.FundamentalMatrix
public import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.Variance

/-!
# The asymptotic variance of a finite Markov chain

For a kernel `κ` on a finite state space with transition matrix `P`, a probability measure `π`
and a function `f`, write `f₀ = f - E_π f`, `⟨u, v⟩_π = Σ_x π {x} u x v x` and `Z` for the
fundamental matrix. The asymptotic variance of `f` is

  `σ²(f) = 2 ⟨f₀, Z f₀⟩_π - Var_π f`.

When `κ` is an irreducible Markov kernel with stationary law `π`, this is the slope of the linear
growth of the variance of the sums `f (X 0) + ⋯ + f (X (n - 1))` along the chain, the variance
that governs the error of a Markov chain Monte Carlo average.

The main result is the **Poisson formula**: for every solution `g` of the Poisson equation
`g - P g = f - E_π f`,

  `σ²(f) = Σ_x π {x} (g x ^ 2 - (P g x) ^ 2)`,

so in particular the right side does not depend on the solution. Since `g x ^ 2` and `P (g ^ 2) x`
have the same `π`-mean, the right side is the `π`-average of the variances of `g` under the rows
`κ x`, which shows that `σ²(f) ≥ 0`. We also record the expression of `σ²(f)` as a quadratic form
in `f₀`, its invariance under adding constants, its scaling, and its value `2 σ²(f) + Var_π f` for
the lazy chain.

Through the Dirichlet form `E` and the spectral gap `γ`, the asymptotic variance is
`σ²(f) = 2 E(Z f) - Var_π f` for every stationary probability `π` of a Markov kernel, and it
satisfies the **spectral bound** `σ²(f) ≤ (2 / γ - 1) Var_π f`, which needs neither reversibility
nor irreducibility. For a chain reversible with respect to `π` the **variational formula**
describes `(σ²(f) + Var_π f) / 2` as the largest value of `2 ⟨f₀, g⟩_π - E(g)` over all `g`. It
compares chains: if `π` is stationary for `κ₁`, `κ₂` is irreducible and reversible with respect
to `π`, and the Dirichlet form of `κ₁` dominates that of `κ₂`, then `σ²(κ₁, f) ≤ σ²(κ₂, f)`.
Since the Dirichlet form only sees the moves between distinct states, this gives **Peskun's
theorem**: if moreover `κ₁` moves from `x` to `y` at least as often as `κ₂` for all distinct `x`
and `y`, then `σ²(κ₁, f) ≤ σ²(κ₂, f)` for every `f`. The chain `κ₁` need not be reversible.

The identities that involve the Poisson equation hold for a Markov kernel with a stationary
probability `π` such that `1 - P + Π` is invertible, as is the case for every irreducible kernel
(`ProbabilityTheory.Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix`). Where
`1 - P + Π` is singular, the fundamental matrix is the junk value `-Π` and the definition gives
`σ²(f) = -Var_π f`.

## Main declarations

* `ProbabilityTheory.Kernel.asymptoticVariance`: the asymptotic variance `σ²(f)`.
* `ProbabilityTheory.Kernel.asymptoticVariance_eq_sum_sum`: `σ²(f) = Σ_{x,y} f₀ x Γ x y f₀ y` with
  `Γ x y = π {x} Z x y + π {y} Z y x + π {x} π {y} - π {x} [x = y]`.
* `ProbabilityTheory.Kernel.asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq`: the Poisson
  formula.
* `ProbabilityTheory.Kernel.asymptoticVariance_eq_sum_measureReal_mul_sub_sq`: the Poisson
  formula as the `π`-average `Σ_x π {x} (P (g ^ 2) x - (P g x) ^ 2)` of the row variances of `g`.
* `ProbabilityTheory.Kernel.asymptoticVariance_nonneg`: `σ²(f) ≥ 0`.
* `ProbabilityTheory.Kernel.asymptoticVariance_eq_zero_iff`: for an irreducible Markov kernel
  `κ` with stationary probability `π`, `σ²(f) = 0` exactly when `f x - E_π f = u x - u y` for
  some `u` and every transition `x → y` of positive probability.
* `ProbabilityTheory.Kernel.asymptoticVariance_eq_zero_iff_of_isUnit`: the same criterion for a
  Markov kernel with stationary probability `π`, with the invertibility of `1 - P + Π` in place
  of irreducibility and with the condition only at the states `x` that `π` charges.
* `ProbabilityTheory.Kernel.variance_eq_transitionMatrix_mulVec_sub_sq`: the variance of `g`
  under the row `κ x` is `P (g ^ 2) x - (P g x) ^ 2`.
* `ProbabilityTheory.Kernel.Invariant.integral_variance_eq_sum_measureReal_mul_sub_sq`: for a
  stationary `π`, the `π`-mean of the row variances `Var[g; κ x]` is
  `Σ_x π {x} (g x ^ 2 - (P g x) ^ 2)`.
* `ProbabilityTheory.Kernel.asymptoticVariance_lazyKernel`: the lazy chain has asymptotic variance
  `2 σ²(f) + Var_π f`.
* `ProbabilityTheory.Kernel.asymptoticVariance_eq_two_mul_dirichletForm`:
  `σ²(f) = 2 E(Z f) - Var_π f`.
* `ProbabilityTheory.Kernel.asymptoticVariance_le_two_div_spectralGap_sub_one_mul_variance`: the
  spectral bound `σ²(f) ≤ (2 / γ - 1) Var_π f`.
* `ProbabilityTheory.Kernel.IsReversible.isGreatest_range_two_mul_sum_sub_dirichletForm`: the
  variational formula for a reversible chain.
* `ProbabilityTheory.Kernel.asymptoticVariance_le_of_dirichletForm_le`: the ordering of
  asymptotic variances by Dirichlet forms.
* `ProbabilityTheory.Kernel.asymptoticVariance_le_of_offDiag_le`: Peskun's theorem.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 2,
  Section 2.3, (2.11) and (2.12), for the asymptotic variance through the fundamental matrix.
* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 4,
  Section 4.4.1, Proposition 4.29, for the spectral bound of a reversible chain in the form
  `σ²(f) ≤ (1 + λ₂) / (1 - λ₂) · Var_π f` with `λ₂ = 1 - γ`.
* C. Andrieu and S. Livingstone, *Peskun–Tierney ordering for Markov chain and process Monte
  Carlo: beyond the reversible scenario*, arXiv:1906.06197, version 1 (2019), Section 2.2,
  Theorem 2.7 and Corollary 2.8, for the ordering by Dirichlet forms and Peskun's theorem when
  both chains are reversible; there the ordering by Dirichlet forms is attributed to Caracciolo,
  Pelissetto and Sokal and to Tierney.
* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 3,
  Section 3.1.2, Lemma 3.4, for Peskun's theorem for two reversible chains.
* P. H. Peskun, Optimum Monte-Carlo sampling using Markov chains, *Biometrika* 60 (1973),
  607–612.
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]

/-- The asymptotic variance `σ²(f) = 2 ⟨f₀, Z f₀⟩_π - Var_π f` of a function `f` for a kernel `κ`
and a measure `π`, where `f₀ = f - E_π f`, `⟨u, v⟩_π = Σ_x π {x} u x v x` and `Z` is the
fundamental matrix. For an irreducible Markov kernel with stationary law `π` it is the
asymptotic variance of the chain, the limit of `Var(f (X 0) + ⋯ + f (X (n - 1))) / n` (Aldous and
Fill, Chapter 2, (2.11)). Where `1 - P + Π` is singular and `π` is a probability, it is the junk
value `-Var_π f`. -/
def asymptoticVariance (κ : Kernel S S) (π : Measure S) (f : S → ℝ) : ℝ :=
  2 * ∑ x, π.real {x} * (f x - ∫ y, f y ∂π) *
      (κ.fundamentalMatrix π *ᵥ fun y => f y - ∫ z, f z ∂π) x - Var[f; π]

/-- The defining formula of the asymptotic variance. -/
theorem asymptoticVariance_def (κ : Kernel S S) (π : Measure S) (f : S → ℝ) :
    κ.asymptoticVariance π f =
      2 * ∑ x, π.real {x} * (f x - ∫ y, f y ∂π) *
        (κ.fundamentalMatrix π *ᵥ fun y => f y - ∫ z, f z ∂π) x - Var[f; π] :=
  (rfl)

/-- The asymptotic variance is quadratic: scaling `f` by `a` scales `σ²(f)` by `a ^ 2`. -/
@[simp]
theorem asymptoticVariance_smul (κ : Kernel S S) (π : Measure S) (a : ℝ) (f : S → ℝ) :
    κ.asymptoticVariance π (a • f) = a ^ 2 * κ.asymptoticVariance π f := by
  have hd : (fun y => (a • f) y - ∫ z, (a • f) z ∂π) = a • fun y => f y - ∫ z, f z ∂π := by
    funext y
    simp [integral_const_mul, mul_sub]
  have hx (x : S) : π.real {x} * (a * (f x - ∫ z, f z ∂π)) *
      (a * (κ.fundamentalMatrix π *ᵥ fun y => f y - ∫ z, f z ∂π) x) =
        a ^ 2 * (π.real {x} * (f x - ∫ z, f z ∂π) *
          (κ.fundamentalMatrix π *ᵥ fun y => f y - ∫ z, f z ∂π) x) := by
    ring
  rw [asymptoticVariance_def, asymptoticVariance_def, hd, Matrix.mulVec_smul, variance_smul]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, ← mul_sub, hx, ← Finset.mul_sum]
  ring

variable [MeasurableSingletonClass S]

/-- Adding a constant to `f` does not change its asymptotic variance. -/
@[simp]
theorem asymptoticVariance_add_const (κ : Kernel S S) (π : Measure S) [IsProbabilityMeasure π]
    (f : S → ℝ) (c : ℝ) :
    κ.asymptoticVariance π (fun x => f x + c) = κ.asymptoticVariance π f := by
  have h : ∫ x, (f x + c) ∂π = ∫ x, f x ∂π + c := by
    rw [integral_add Integrable.of_finite (integrable_const c), integral_const, probReal_univ,
      one_smul]
  simp only [asymptoticVariance_def, h, add_sub_add_right_eq_sub,
    variance_add_const Measurable.of_discrete.aestronglyMeasurable]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- For weights `w` and a function `d` of `w`-mean zero, the quadratic form of
`Γ x y = w x Z x y + w y Z y x + w x w y - w x [x = y]` is `2 ⟨d, Z d⟩_w - ⟨d, d⟩_w`. -/
private theorem sum_sum_mul_mul_eq (Z : Matrix S S ℝ) {w d : S → ℝ}
    (h0 : ∑ x, w x * d x = 0) :
    ∑ x, ∑ y, d x * (w x * Z x y + w y * Z y x + w x * w y - if x = y then w x else 0) * d y =
      2 * ∑ x, w x * d x * (Z *ᵥ d) x - ∑ x, w x * d x ^ 2 := by
  -- The four pieces: twice `⟨d, Z d⟩_w`, the square of the vanishing mean of `d`, and `⟨d, d⟩_w`.
  have hA : ∑ x, ∑ y, d x * (w x * Z x y) * d y = ∑ x, w x * d x * (Z *ᵥ d) x := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hB : ∑ x, ∑ y, d x * (w y * Z y x) * d y = ∑ x, w x * d x * (Z *ᵥ d) x := by
    rw [Finset.sum_comm, ← hA]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hC : ∑ x, ∑ y, d x * (w x * w y) * d y = 0 := by
    rw [← mul_zero (∑ x, w x * d x), ← h0, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hD : ∑ x, ∑ y, d x * (if x = y then w x else 0) * d y = ∑ x, w x * d x ^ 2 := by
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hA, hB, hC, hD]
  ring

/-- The asymptotic variance as a quadratic form in `f₀ = f - E_π f`:
`σ²(f) = Σ_{x,y} f₀ x Γ x y f₀ y` with
`Γ x y = π {x} Z x y + π {y} Z y x + π {x} π {y} - π {x} [x = y]`. -/
theorem asymptoticVariance_eq_sum_sum (κ : Kernel S S) (π : Measure S) [IsProbabilityMeasure π]
    (f : S → ℝ) :
    κ.asymptoticVariance π f = ∑ x, ∑ y, (f x - ∫ z, f z ∂π) *
      (π.real {x} * κ.fundamentalMatrix π x y + π.real {y} * κ.fundamentalMatrix π y x +
        π.real {x} * π.real {y} - if x = y then π.real {x} else 0) * (f y - ∫ z, f z ∂π) := by
  rw [asymptoticVariance_def, TauCeti.variance_fintype]
  exact (sum_sum_mul_mul_eq _ (TauCeti.sum_measureReal_mul_sub_integral f)).symm

section Poisson

variable {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]

/-- **The Poisson formula.** Let `π` be a stationary probability of a Markov kernel such that
`1 - P + Π` is invertible (for instance for an irreducible kernel). For every solution `g` of
the Poisson equation `g - P g = f - E_π f`, the asymptotic variance is
`σ²(f) = Σ_x π {x} (g x ^ 2 - (P g x) ^ 2)`. -/
theorem asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) {f g : S → ℝ}
    (hg : g - κ.transitionMatrix *ᵥ g = f - fun _ => ∫ x, f x ∂π) :
    κ.asymptoticVariance π f =
      ∑ x, π.real {x} * (g x ^ 2 - (κ.transitionMatrix *ᵥ g) x ^ 2) := by
  -- `g = Z f + c`, so `Z f₀ = Z f = g - c`, while `f₀ = g - P g` has `π`-mean zero.
  obtain ⟨c, hc⟩ := (sub_transitionMatrix_mulVec_eq_iff hπ hA).mp hg
  have hZ : κ.fundamentalMatrix π *ᵥ (fun y => f y - ∫ z, f z ∂π) = fun x => g x - c := by
    rw [fundamentalMatrix_mulVec_sub_const hA, hc]
    simp
  have hf (x : S) : f x - ∫ y, f y ∂π = g x - (κ.transitionMatrix *ᵥ g) x := by
    simpa using (congrFun hg x).symm
  have h0 : ∑ x, π.real {x} * (g x - (κ.transitionMatrix *ᵥ g) x) = 0 := by
    simpa only [hf] using TauCeti.sum_measureReal_mul_sub_integral (ν := π) f
  rw [asymptoticVariance_def, TauCeti.variance_fintype, hZ]
  simp only [hf]
  -- Pointwise, `2 a (g - c) - a ^ 2 = g ^ 2 - (P g) ^ 2 - 2 c a` for `a = g - P g`.
  calc 2 * ∑ x, π.real {x} * (g x - (κ.transitionMatrix *ᵥ g) x) * (g x - c) -
        ∑ x, π.real {x} * (g x - (κ.transitionMatrix *ᵥ g) x) ^ 2
      = ∑ x, (π.real {x} * (g x ^ 2 - (κ.transitionMatrix *ᵥ g) x ^ 2) -
          2 * c * (π.real {x} * (g x - (κ.transitionMatrix *ᵥ g) x))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x, π.real {x} * (g x ^ 2 - (κ.transitionMatrix *ᵥ g) x ^ 2) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]

/-- **The Poisson formula, row-variance form.** Let `π` be a stationary probability of a Markov
kernel such that `1 - P + Π` is invertible. For every solution `g` of the Poisson equation
`g - P g = f - E_π f`, the asymptotic variance is the `π`-average of the variances
`P (g ^ 2) - (P g) ^ 2` of `g` under the rows of the kernel:
`σ²(f) = Σ_x π {x} (P (g ^ 2) x - (P g x) ^ 2)`. -/
theorem asymptoticVariance_eq_sum_measureReal_mul_sub_sq (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) {f g : S → ℝ}
    (hg : g - κ.transitionMatrix *ᵥ g = f - fun _ => ∫ x, f x ∂π) :
    κ.asymptoticVariance π f = ∑ x, π.real {x} *
      ((κ.transitionMatrix *ᵥ fun y => g y ^ 2) x - (κ.transitionMatrix *ᵥ g) x ^ 2) := by
  rw [asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq hπ hA hg]
  -- Replace `E_π g ^ 2` by `E_π P (g ^ 2)`, using the invariance of `π`.
  have hinv := hπ.integral_transitionMatrix_mulVec fun x => g x ^ 2
  simp only [integral_fintype Integrable.of_finite, smul_eq_mul] at hinv
  simp only [mul_sub, Finset.sum_sub_distrib, hinv]

/-- The asymptotic variance is nonnegative, for a stationary probability `π` of a Markov kernel
such that `1 - P + Π` is invertible: by the Poisson formula it is the `π`-average of the
variances `P (g ^ 2) - (P g) ^ 2` of the Poisson solution `g = Z f` under the rows of the
kernel. -/
theorem asymptoticVariance_nonneg (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (f : S → ℝ) :
    0 ≤ κ.asymptoticVariance π f := by
  rw [asymptoticVariance_eq_sum_measureReal_mul_sub_sq hπ hA
    (fundamentalMatrix_mulVec_sub_transitionMatrix_mulVec hπ hA f)]
  exact Finset.sum_nonneg fun x _ => mul_nonneg measureReal_nonneg
    (sub_nonneg.mpr (transitionMatrix_mulVec_apply_sq_le κ _ x))

variable (κ) in
/-- **The asymptotic variance vanishes exactly on coboundaries**, for a stationary probability `π`
of a Markov kernel such that `1 - P + Π` is invertible: `σ²(f) = 0` exactly when there is `u`
with `f x - E_π f = u x - u y` whenever `π` charges `x` and `κ` moves from `x` to `y` with positive
probability. Irreducibility is not needed. -/
theorem asymptoticVariance_eq_zero_iff_of_isUnit (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (f : S → ℝ) :
    κ.asymptoticVariance π f = 0 ↔
      ∃ u : S → ℝ, ∀ x y, 0 < π {x} → 0 < κ x {y} → f x - ∫ z, f z ∂π = u x - u y := by
  -- The row variances of the Poisson solution `g = Z f` vanish at each state that `π` charges.
  set g := κ.fundamentalMatrix π *ᵥ f
  have hg := fundamentalMatrix_mulVec_sub_transitionMatrix_mulVec hπ hA f
  have hPg (x : S) : (κ.transitionMatrix *ᵥ g) x = g x - (f x - ∫ z, f z ∂π) := by
    have h := congrFun hg x
    simp only [Pi.sub_apply] at h
    linarith
  rw [asymptoticVariance_eq_sum_measureReal_mul_sub_sq hπ hA hg]
  constructor
  · intro h0
    rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg measureReal_nonneg
      (sub_nonneg.2 (transitionMatrix_mulVec_apply_sq_le κ g x))] at h0
    refine ⟨g, fun x y hx hy => ?_⟩
    have hx0 := (mul_eq_zero.1 (h0 x (Finset.mem_univ x))).resolve_left
      (ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)).ne'
    rw [(transitionMatrix_mulVec_apply_sq_eq_iff κ g x).1 (sub_eq_zero.1 hx0).symm y hy, hPg]
    ring
  rintro ⟨u, hu⟩
  have hPu (x : S) (hx : 0 < π {x}) :
      (κ.transitionMatrix *ᵥ u) x = u x - (f x - ∫ z, f z ∂π) := by
    rw [transitionMatrix_mulVec]
    exact integral_eq_const (ae_iff_of_countable.2 fun y hy => by
      rw [hu x y hx (pos_iff_ne_zero.2 hy), sub_sub_cancel])
  have hE : κ.dirichletForm π (g - u) = 0 := by
    rw [hπ.dirichletForm_eq_sum_sub_sum_mulVec, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun z _ => ?_
    rcases eq_or_ne (π {z}) 0 with h0 | h0
    · simp [measureReal_def, h0]
    · rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, hPg, hPu z (pos_iff_ne_zero.2 h0)]
      ring
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases eq_or_ne (π {x}) 0 with h0 | h0
  · simp [measureReal_def, h0]
  rw [← (transitionMatrix_mulVec_apply_sq_eq_iff κ g x).2 fun y hy => ?_, sub_self, mul_zero]
  -- On a transition from a state that `π` charges, `g - u` is constant.
  have hx := pos_iff_ne_zero.2 h0
  have hxy := (dirichletForm_eq_zero_iff κ π _).1 hE x y
  have h2 : (g x - u x - (g y - u y)) ^ 2 = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 hxy).resolve_right
      (ENNReal.toReal_pos hy.ne' (measure_ne_top _ _)).ne')).resolve_right
        (ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)).ne'
  rw [hPg]
  linarith [pow_eq_zero_iff two_ne_zero |>.1 h2, hu x y hx hy]

variable (κ) in
/-- **The asymptotic variance vanishes exactly on coboundaries.** For an irreducible Markov kernel
with stationary probability `π`, `σ²(f) = 0` exactly when there is `u` with
`f x - E_π f = u x - u y` whenever `κ` moves from `x` to `y` with positive probability. -/
theorem asymptoticVariance_eq_zero_iff [IsIrreducible Measure.count κ] (hπ : κ.Invariant π)
    (f : S → ℝ) :
    κ.asymptoticVariance π f = 0 ↔
      ∃ u : S → ℝ, ∀ x y, 0 < κ x {y} → f x - ∫ z, f z ∂π = u x - u y := by
  rw [asymptoticVariance_eq_zero_iff_of_isUnit κ hπ
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix π) f]
  exact exists_congr fun u => forall_congr' fun x => forall_congr' fun y =>
    ⟨fun h => h (hπ.apply_singleton_pos x), fun h _ => h⟩

/-- The lazy chain, which stays put with probability `1 / 2` and otherwise moves according to
`κ`, has asymptotic variance `2 σ²(f) + Var_π f`, for a stationary probability `π` of a Markov
kernel such that `1 - P + Π` is invertible. -/
theorem asymptoticVariance_lazyKernel (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (f : S → ℝ) :
    (lazyKernel κ).asymptoticVariance π f = 2 * κ.asymptoticVariance π f + Var[f; π] := by
  have hx (x : S) : π.real {x} * (f x - ∫ z, f z ∂π) *
      (((2 : ℝ) • κ.fundamentalMatrix π) *ᵥ fun y => f y - ∫ z, f z ∂π) x =
        2 * (π.real {x} * (f x - ∫ z, f z ∂π) *
          (κ.fundamentalMatrix π *ᵥ fun y => f y - ∫ z, f z ∂π) x) := by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  rw [asymptoticVariance_def, asymptoticVariance_def, fundamentalMatrix_lazyKernel hπ hA]
  simp only [hx, ← Finset.mul_sum]
  ring

end Poisson

section DirichletForm

variable {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]

/-- The Dirichlet form of the Poisson solution `Z f` is `⟨f₀, Z f₀⟩_π`, where `f₀ = f - E_π f`,
for every stationary probability `π` of a Markov kernel. Where `1 - P + Π` is singular, both sides
vanish: `Z f` is then constant and `Z f₀ = 0`. -/
theorem dirichletForm_fundamentalMatrix_mulVec (hπ : κ.Invariant π) (f : S → ℝ) :
    κ.dirichletForm π (κ.fundamentalMatrix π *ᵥ f) =
      ∑ x, π.real {x} * (f x - ∫ y, f y ∂π) *
        (κ.fundamentalMatrix π *ᵥ fun y => f y - ∫ z, f z ∂π) x := by
  by_cases hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)
  · -- `E(u) = ⟨u, u - P u⟩_π` for `u = Z f`, and `u - P u = f₀` by the Poisson equation.
    have hu (x : S) : (κ.fundamentalMatrix π *ᵥ f) x -
        (κ.transitionMatrix *ᵥ (κ.fundamentalMatrix π *ᵥ f)) x = f x - ∫ y, f y ∂π := by
      simpa using congrFun (fundamentalMatrix_mulVec_sub_transitionMatrix_mulVec hπ hA f) x
    rw [hπ.dirichletForm_eq_sum_sub_sum_mulVec, fundamentalMatrix_mulVec_sub_const hA,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hu x]
    ring
  · have h0 : ∫ y, (f y - ∫ z, f z ∂π) ∂π = 0 := by
      simp [integral_sub Integrable.of_finite (integrable_const _)]
    simp [fundamentalMatrix_mulVec_of_not_isUnit hA, h0]

/-- **The asymptotic variance through the Dirichlet form.** For every stationary probability `π`
of a Markov kernel, irreducible or not, `σ²(f) = 2 E(Z f) - Var_π f`, where `E` is the Dirichlet
form and `Z f` the Poisson solution. -/
theorem asymptoticVariance_eq_two_mul_dirichletForm (hπ : κ.Invariant π) (f : S → ℝ) :
    κ.asymptoticVariance π f =
      2 * κ.dirichletForm π (κ.fundamentalMatrix π *ᵥ f) - Var[f; π] := by
  rw [dirichletForm_fundamentalMatrix_mulVec hπ, asymptoticVariance_def]

/-- For every stationary probability `π` of a Markov kernel, the Dirichlet form of the Poisson
solution is at most `Var_π f / γ`, where `γ` is the spectral gap (and `Var_π f / 0 = 0`). -/
theorem dirichletForm_fundamentalMatrix_mulVec_le (hπ : κ.Invariant π) (f : S → ℝ) :
    κ.dirichletForm π (κ.fundamentalMatrix π *ᵥ f) ≤ Var[f; π] / κ.spectralGap π := by
  have hdiv : 0 ≤ Var[f; π] / κ.spectralGap π :=
    div_nonneg (variance_nonneg f π) spectralGap_nonneg
  by_cases hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)
  swap
  · simpa [fundamentalMatrix_mulVec_of_not_isUnit hA] using hdiv
  -- With `u = Z f` of mean zero and `a = E(u) = ⟨f₀, u⟩_π`, Cauchy–Schwarz gives
  -- `a ^ 2 ≤ Var_π f · Var_π u`, and the Poincaré inequality gives `γ Var_π u ≤ a`.
  have ha := dirichletForm_fundamentalMatrix_mulVec hπ f
  rw [fundamentalMatrix_mulVec_sub_const hA] at ha
  set u := κ.fundamentalMatrix π *ᵥ f
  set a := κ.dirichletForm π u
  have hVu : Var[u; π] = ∑ x, π.real {x} * u x ^ 2 := by
    simp [TauCeti.variance_fintype, u, integral_fundamentalMatrix_mulVec hπ hA]
  have hCS : a ^ 2 ≤ Var[f; π] * Var[u; π] := by
    rw [ha, hVu, TauCeti.variance_fintype]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => by positivity)
      (fun x _ => by positivity) fun x _ => le_of_eq (by ring)
  have hP := spectralGap_mul_variance_le_dirichletForm (κ := κ) (π := π) u
  have ha0 : 0 ≤ a := dirichletForm_nonneg κ π u
  rcases (spectralGap_nonneg (κ := κ) (π := π)).eq_or_lt with hγ | hγ
  · -- A zero gap forces every variance to vanish, so `a ^ 2 ≤ 0`.
    have hVu0 : Var[u; π] = 0 := by
      by_contra hne
      exact (hπ.spectralGap_pos hA ⟨u, hne⟩).ne hγ
    rw [hVu0, mul_zero] at hCS
    rw [← hγ, div_zero]
    nlinarith
  · rw [le_div_iff₀ hγ]
    rcases ha0.eq_or_lt with ha0 | ha0
    · rw [← ha0, zero_mul]
      exact variance_nonneg f π
    · nlinarith [variance_nonneg f π]

/-- **The spectral bound.** For every stationary probability `π` of a Markov kernel, reversible or
not and irreducible or not, `σ²(f) ≤ (2 / γ - 1) Var_π f`, where `γ` is the spectral gap (and
`2 / 0 = 0`). -/
theorem asymptoticVariance_le_two_div_spectralGap_sub_one_mul_variance (hπ : κ.Invariant π)
    (f : S → ℝ) :
    κ.asymptoticVariance π f ≤ (2 / κ.spectralGap π - 1) * Var[f; π] := by
  have h := dirichletForm_fundamentalMatrix_mulVec_le hπ f
  rw [asymptoticVariance_eq_two_mul_dirichletForm hπ]
  calc 2 * κ.dirichletForm π (κ.fundamentalMatrix π *ᵥ f) - Var[f; π]
      ≤ 2 * (Var[f; π] / κ.spectralGap π) - Var[f; π] := by linarith
    _ = (2 / κ.spectralGap π - 1) * Var[f; π] := by ring

end DirichletForm

section Variational

variable {π : Measure S} [IsProbabilityMeasure π]

/-- For every stationary probability `π` of a Markov kernel, the functional
`g ↦ 2 ⟨f₀, g⟩_π - E(g)`, where `f₀ = f - E_π f` and `E` is the Dirichlet form, takes the value
`(σ²(f) + Var_π f) / 2` at the Poisson solution `Z f`. -/
theorem two_mul_sum_sub_dirichletForm_fundamentalMatrix_mulVec {κ : Kernel S S}
    [IsMarkovKernel κ] (hπ : κ.Invariant π) (f : S → ℝ) :
    2 * ∑ x, π.real {x} * (f x - ∫ y, f y ∂π) * (κ.fundamentalMatrix π *ᵥ f) x -
        κ.dirichletForm π (κ.fundamentalMatrix π *ᵥ f) =
      (κ.asymptoticVariance π f + Var[f; π]) / 2 := by
  -- `E(Z f) = ⟨f₀, Z f⟩_π`: both sides vanish where `1 - P + Π` is singular, `Z f` being constant.
  have hE : κ.dirichletForm π (κ.fundamentalMatrix π *ᵥ f) =
      ∑ x, π.real {x} * (f x - ∫ y, f y ∂π) * (κ.fundamentalMatrix π *ᵥ f) x := by
    by_cases hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)
    · rw [dirichletForm_fundamentalMatrix_mulVec hπ, fundamentalMatrix_mulVec_sub_const hA]
    · rw [fundamentalMatrix_mulVec_of_not_isUnit hA, dirichletForm_const, ← Finset.sum_mul,
        TauCeti.sum_measureReal_mul_sub_integral, zero_mul]
  rw [asymptoticVariance_eq_two_mul_dirichletForm hπ, ← hE]
  ring

/-- For a Markov kernel reversible with respect to a probability `π` such that `1 - P + Π` is
invertible (for instance an irreducible kernel), every `g` satisfies
`2 ⟨f₀, g⟩_π - E(g) ≤ (σ²(f) + Var_π f) / 2`, where `f₀ = f - E_π f` and `E` is the Dirichlet
form. -/
theorem IsReversible.two_mul_sum_sub_dirichletForm_le {κ : Kernel S S} [IsMarkovKernel κ]
    (hrev : κ.IsReversible π) (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix))
    (f g : S → ℝ) :
    2 * ∑ x, π.real {x} * (f x - ∫ y, f y ∂π) * g x - κ.dirichletForm π g ≤
      (κ.asymptoticVariance π f + Var[f; π]) / 2 := by
  -- With `u = Z f`, `f₀ = u - P u`, so `2 ⟨f₀, g⟩_π - E(g) = E(u) - E(g - u) ≤ E(u)`.
  have hπ := hrev.invariant
  set u := κ.fundamentalMatrix π *ᵥ f
  have hu (x : S) : u x - (κ.transitionMatrix *ᵥ u) x = f x - ∫ y, f y ∂π := by
    simpa only [Pi.sub_apply] using
      congrFun (fundamentalMatrix_mulVec_sub_transitionMatrix_mulVec hπ hA f) x
  have hgu := hrev.dirichletForm_sub g u
  simp only [hu] at hgu
  have hEu := two_mul_sum_sub_dirichletForm_fundamentalMatrix_mulVec hπ f
  rw [dirichletForm_fundamentalMatrix_mulVec hπ, fundamentalMatrix_mulVec_sub_const hA] at hEu
  have hσ := asymptoticVariance_eq_two_mul_dirichletForm hπ f
  linarith [dirichletForm_nonneg κ π (g - u)]

/-- **The variational formula.** For a Markov kernel reversible with respect to a probability `π`
such that `1 - P + Π` is invertible (for instance an irreducible kernel),
`(σ²(f) + Var_π f) / 2` is the largest value of `2 ⟨f₀, g⟩_π - E(g)` over all functions `g`,
where `f₀ = f - E_π f` and `E` is the Dirichlet form; it is attained at the Poisson solution
`g = Z f`. -/
theorem IsReversible.isGreatest_range_two_mul_sum_sub_dirichletForm {κ : Kernel S S}
    [IsMarkovKernel κ] (hrev : κ.IsReversible π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (f : S → ℝ) :
    IsGreatest (Set.range fun g : S → ℝ =>
        2 * ∑ x, π.real {x} * (f x - ∫ y, f y ∂π) * g x - κ.dirichletForm π g)
      ((κ.asymptoticVariance π f + Var[f; π]) / 2) :=
  ⟨⟨κ.fundamentalMatrix π *ᵥ f,
      two_mul_sum_sub_dirichletForm_fundamentalMatrix_mulVec hrev.invariant f⟩,
    by
      rintro _ ⟨g, rfl⟩
      exact hrev.two_mul_sum_sub_dirichletForm_le hA f g⟩

end Variational

section Comparison

variable {κ₁ κ₂ : Kernel S S} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {π : Measure S}
  [IsProbabilityMeasure π]

/-- **Ordering by Dirichlet forms.** Let `π` be a stationary probability of the Markov kernel `κ₁`,
and let the Markov kernel `κ₂` be reversible with respect to `π`, with `1 - P₂ + Π` invertible
(for instance `κ₂` irreducible). If `E₂(g) ≤ E₁(g)` for every `g`, where `E₁` and `E₂` are the
Dirichlet forms of `κ₁` and `κ₂`, then `σ²(κ₁, f) ≤ σ²(κ₂, f)` for every `f`. The kernel `κ₁`
need not be reversible. -/
theorem asymptoticVariance_le_of_dirichletForm_le (h₁ : κ₁.Invariant π) (h₂ : κ₂.IsReversible π)
    (hA₂ : IsUnit (1 - κ₂.transitionMatrix + π.stationaryMatrix))
    (h : ∀ g, κ₂.dirichletForm π g ≤ κ₁.dirichletForm π g) (f : S → ℝ) :
    κ₁.asymptoticVariance π f ≤ κ₂.asymptoticVariance π f := by
  -- Test the variational formula for `κ₂` on the Poisson solution `Z₁ f` of `κ₁`.
  have h₁f := two_mul_sum_sub_dirichletForm_fundamentalMatrix_mulVec h₁ f
  have h₂f := h₂.two_mul_sum_sub_dirichletForm_le hA₂ f (κ₁.fundamentalMatrix π *ᵥ f)
  linarith [h (κ₁.fundamentalMatrix π *ᵥ f)]

/-- **Peskun's theorem.** Let `π` be a stationary probability of the Markov kernel `κ₁`, and let
the Markov kernel `κ₂` be reversible with respect to `π`, with `1 - P₂ + Π` invertible (for
instance `κ₂` irreducible). If `κ₁` moves from `x` to `y` at least as often as `κ₂` whenever
`x ≠ y`, then `σ²(κ₁, f) ≤ σ²(κ₂, f)` for every `f`. The kernel `κ₁` need not be reversible. -/
theorem asymptoticVariance_le_of_offDiag_le (h₁ : κ₁.Invariant π) (h₂ : κ₂.IsReversible π)
    (hA₂ : IsUnit (1 - κ₂.transitionMatrix + π.stationaryMatrix))
    (h : ∀ x y, x ≠ y → (κ₂ x).real {y} ≤ (κ₁ x).real {y}) (f : S → ℝ) :
    κ₁.asymptoticVariance π f ≤ κ₂.asymptoticVariance π f :=
  asymptoticVariance_le_of_dirichletForm_le h₁ h₂ hA₂
    (fun g => dirichletForm_le_of_offDiag_le π g h) f

end Comparison

section RowVariance

variable {κ : Kernel S S} [IsMarkovKernel κ]

omit [DecidableEq S] in
/-- The variance of `g` under the row `κ x` of a Markov kernel on a finite state space with
transition matrix `P` is `P (g ^ 2) x - (P g x) ^ 2`. -/
theorem variance_eq_transitionMatrix_mulVec_sub_sq (g : S → ℝ) (x : S) :
    Var[g; κ x] = (κ.transitionMatrix *ᵥ fun y => g y ^ 2) x - (κ.transitionMatrix *ᵥ g) x ^ 2 := by
  simp only [variance_eq_sub (MemLp.of_discrete (μ := κ x) (f := g)), transitionMatrix_mulVec,
    Pi.pow_apply]

omit [DecidableEq S] in
/-- For a stationary finite measure `π` of a Markov kernel on a finite state space with transition
matrix `P`, the `π`-mean of the variances of `g` under the rows of the kernel is
`∑_x π {x} (g x ^ 2 - (P g x) ^ 2)`. -/
theorem Invariant.integral_variance_eq_sum_measureReal_mul_sub_sq {π : Measure S}
    [IsFiniteMeasure π] (hπ : κ.Invariant π) (g : S → ℝ) :
    ∫ x, Var[g; κ x] ∂π = ∑ x, π.real {x} * (g x ^ 2 - (κ.transitionMatrix *ᵥ g) x ^ 2) := by
  have hsum : ∑ x, π.real {x} * (κ.transitionMatrix *ᵥ fun y => g y ^ 2) x =
      ∑ x, π.real {x} * g x ^ 2 := by
    simpa only [integral_fintype Integrable.of_finite, smul_eq_mul] using
      hπ.integral_transitionMatrix_mulVec fun y => g y ^ 2
  simp only [integral_fintype Integrable.of_finite, smul_eq_mul,
    variance_eq_transitionMatrix_mulVec_sub_sq, mul_sub, Finset.sum_sub_distrib, hsum]

end RowVariance

end ProbabilityTheory.Kernel
