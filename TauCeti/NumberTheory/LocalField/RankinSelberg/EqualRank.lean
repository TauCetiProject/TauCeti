/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Quotient
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import TauCeti.NumberTheory.LocalField.RankinSelberg.Basic
public import TauCeti.RepresentationTheory.Whittaker.Function
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.GroupTheory.Coset.Basic

/-!
# The local Rankin–Selberg integral of `GLₙ × GLₙ`

Let `F` be a local field and `N ⊆ GLₙ(F)` the upper-unitriangular matrices. For Whittaker functions
`W` and `W'` on `GLₙ(F)` with opposite characters `ψ` and `ψ⁻¹`, and a function `Φ` on `Fⁿ`, the
**local Rankin–Selberg integral** of equal rank is

`Ψ(s, W, W', Φ) = ∫_{N \ GLₙ} W(g) W'(g) Φ(eₙ g) |det g| ^ s dg`,

where `eₙ = (0, …, 0, 1)`, so that `eₙ g` is the last row of `g`. In contrast to the integrals for
`m < n` (`TauCeti.NumberTheory.LocalField.RankinSelberg.UnequalRank`), the exponent is `s` and a
function `Φ` is needed. The rank is written `n + 1`, so that there is a last row.
The definitions and results hold over any locally compact commutative ring `F`.

## Main definitions

* `TauCeti.RankinSelberg.equalRankIntegrand`, `TauCeti.RankinSelberg.equalRankIntegral`: the
  integrand and the integral.

## Main results

* `TauCeti.RankinSelberg.equalRankIntegrand_coe_mul`,
  `TauCeti.RankinSelberg.equalRankIntegrand_out_mk`: the integrand is a function on `N \ GLₙ`.
* `TauCeti.RankinSelberg.equalRankIntegral_add_left`,
  `TauCeti.RankinSelberg.equalRankIntegral_add_right`,
  `TauCeti.RankinSelberg.equalRankIntegral_add_test` and the `const_smul` lemmas: additivity for
  absolutely convergent integrals, and homogeneity, in each of `W`, `W'` and `Φ`.
* `TauCeti.RankinSelberg.equalRankIntegral_absDet_cpow_mul_left`: twisting by `|det| ^ t` translates
  `s` to `s + t`.
* `TauCeti.RankinSelberg.equalRankIntegral_comp_mul_right`: translating `W`, `W'` and `Φ` by `k`
  multiplies the integral by `|det k| ^ (-s)`.
* `TauCeti.RankinSelberg.differentiableOn_equalRankIntegral`: holomorphy on a half-plane of absolute
  convergence.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lectures 6 and 8.
* H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J. Math.
  105 (1983), 367–464.
-/

public section
noncomputable section

open Matrix GeneralLinearGroup MeasureTheory Measure

open scoped NNReal

namespace TauCeti.RankinSelberg

variable {F : Type*} [CommRing F] [TopologicalSpace F] [IsTopologicalRing F]
  [LocallyCompactSpace F]
  {n : ℕ}

/-- The integrand `W(g) W'(g) Φ(eₙ g) |det g| ^ s` of the equal-rank local Rankin–Selberg integral.
Here `eₙ g` is the last row of `g`. -/
def equalRankIntegrand (W W' : GL (Fin (n + 1)) F → ℂ) (Φ : (Fin (n + 1) → F) → ℂ) (s : ℂ)
    (g : GL (Fin (n + 1)) F) : ℂ :=
  W g * W' g * Φ ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).row (Fin.last n)) *
    ((absDet g : ℝ) : ℂ) ^ s

theorem equalRankIntegrand_def (W W' : GL (Fin (n + 1)) F → ℂ) (Φ : (Fin (n + 1) → F) → ℂ) (s : ℂ)
    (g : GL (Fin (n + 1)) F) :
    equalRankIntegrand W W' Φ s g =
      W g * W' g * Φ ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).row (Fin.last n)) *
        ((absDet g : ℝ) : ℂ) ^ s :=
  (rfl)

/-- The integrand of right translates: replacing `W`, `W'` and `Φ` by their right translates by `k`
amounts to replacing `g` by `g k`, up to a power of `|det k|`. -/
theorem equalRankIntegrand_comp_mul_right (W W' : GL (Fin (n + 1)) F → ℂ)
    (Φ : (Fin (n + 1) → F) → ℂ) (s : ℂ) (k g : GL (Fin (n + 1)) F) :
    equalRankIntegrand (fun a ↦ W (a * k)) (fun a ↦ W' (a * k))
        (fun v ↦ Φ (v ᵥ* (k : Matrix (Fin (n + 1)) (Fin (n + 1)) F))) s g =
      ((absDet k : ℝ) : ℂ) ^ (-s) * equalRankIntegrand W W' Φ s (g * k) := by
  have hrow : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).row (Fin.last n) ᵥ*
      (k : Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
      ((g * k : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F).row (Fin.last n) :=
    (Matrix.row_mul_eq_vecMul_row ..).symm
  rw [equalRankIntegrand_def, equalRankIntegrand_def, absDet_mul_cpow, hrow, Complex.cpow_neg,
    eq_inv_mul_iff_mul_eq₀ (Complex.cpow_ne_zero_iff.2 (.inl (coe_absDet_ne_zero k)))]
  ring

/-- **The integrand is well defined on `N \ GLₙ(F)`**: if `W` and `W'` are Whittaker functions for
opposite characters, it is invariant under left multiplication by upper-unitriangular matrices. -/
theorem equalRankIntegrand_coe_mul {ψ : AddChar F ℂ} {W W' : GL (Fin (n + 1)) F → ℂ}
    (hW : IsWhittakerFunction ψ W) (hW' : IsWhittakerFunction ψ⁻¹ W') (Φ : (Fin (n + 1) → F) → ℂ)
    (s : ℂ) (u : upperUnitriangularGroup (Fin (n + 1)) F) (g : GL (Fin (n + 1)) F) :
    equalRankIntegrand W W' Φ s (u * g) = equalRankIntegrand W W' Φ s g := by
  have hWW' := hW.mul_apply_mul hW' le_rfl u g g
  rw [stabilizeGL_refl, MonoidHom.id_apply] at hWW'
  rw [equalRankIntegrand_def, equalRankIntegrand_def, hWW',
    Units.val_mul, UpperUnitriangularGroup.row_coe_mul_of_isTop u _ Fin.le_last, map_mul,
    absDet_coe_upperUnitriangularGroup, one_mul]

/-- The integrand of the local integral for `m = n` takes the same value at `g` and at the
representative of the coset `N g`. -/
theorem equalRankIntegrand_out_mk {ψ : AddChar F ℂ} {W W' : GL (Fin (n + 1)) F → ℂ}
    (hW : IsWhittakerFunction ψ W) (hW' : IsWhittakerFunction ψ⁻¹ W') (Φ : (Fin (n + 1) → F) → ℂ)
    (s : ℂ) (g : GL (Fin (n + 1)) F) :
    equalRankIntegrand W W' Φ s
        (Quotient.mk _ g : UpperUnitriangularQuotient (Fin (n + 1)) F).out =
      equalRankIntegrand W W' Φ s g :=
  QuotientGroup.apply_out_mk_rightRel
    (fun u hu ↦ equalRankIntegrand_coe_mul hW hW' Φ s ⟨u, hu⟩) g

/-! ### The integral -/

variable [MeasurableSpace (GL (Fin (n + 1)) F)]

/-- The **local Rankin–Selberg integral** of `GLₙ × GLₙ`,
`Ψ(s, W, W', Φ) = ∫_{N \ GLₙ} W(g) W'(g) Φ(eₙ g) |det g| ^ s dg`, for a measure `ρ` on
`N \ GLₙ(F)`. A coset `q` enters through the representative `q.out`; for Whittaker functions of
opposite characters the integrand does not depend on it (`equalRankIntegrand_coe_mul`). This is
Mathlib's Bochner integral, which is `0` if the integrand is not integrable. -/
def equalRankIntegral (ρ : Measure (UpperUnitriangularQuotient (Fin (n + 1)) F))
    (W W' : GL (Fin (n + 1)) F → ℂ) (Φ : (Fin (n + 1) → F) → ℂ) (s : ℂ) : ℂ :=
  ∫ q, equalRankIntegrand W W' Φ s q.out ∂ρ

variable (ρ : Measure (UpperUnitriangularQuotient (Fin (n + 1)) F)) (W W' : GL (Fin (n + 1)) F → ℂ)
  (Φ : (Fin (n + 1) → F) → ℂ) (s : ℂ)

theorem equalRankIntegral_def :
    equalRankIntegral ρ W W' Φ s = ∫ q, equalRankIntegrand W W' Φ s q.out ∂ρ :=
  (rfl)

/-! ### Linearity and twists -/

variable {ρ W W' Φ s} in
/-- The integral is additive in `W`, for absolutely convergent integrals. -/
theorem equalRankIntegral_add_left {W₂ : GL (Fin (n + 1)) F → ℂ}
    (h₁ : Integrable (fun q ↦ equalRankIntegrand W W' Φ s q.out) ρ)
    (h₂ : Integrable (fun q ↦ equalRankIntegrand W₂ W' Φ s q.out) ρ) :
    equalRankIntegral ρ (W + W₂) W' Φ s =
      equalRankIntegral ρ W W' Φ s + equalRankIntegral ρ W₂ W' Φ s := by
  rw [equalRankIntegral_def, equalRankIntegral_def, equalRankIntegral_def, ← integral_add h₁ h₂]
  simp only [equalRankIntegrand_def, Pi.add_apply, add_mul]

variable {ρ W W' Φ s} in
/-- The integral is additive in `W'`, for absolutely convergent integrals. -/
theorem equalRankIntegral_add_right {W₂ : GL (Fin (n + 1)) F → ℂ}
    (h₁ : Integrable (fun q ↦ equalRankIntegrand W W' Φ s q.out) ρ)
    (h₂ : Integrable (fun q ↦ equalRankIntegrand W W₂ Φ s q.out) ρ) :
    equalRankIntegral ρ W (W' + W₂) Φ s =
      equalRankIntegral ρ W W' Φ s + equalRankIntegral ρ W W₂ Φ s := by
  rw [equalRankIntegral_def, equalRankIntegral_def, equalRankIntegral_def, ← integral_add h₁ h₂]
  simp only [equalRankIntegrand_def, Pi.add_apply, mul_add, add_mul]

variable {ρ W W' Φ s} in
/-- The integral is additive in `Φ`, for absolutely convergent integrals. -/
theorem equalRankIntegral_add_test {Φ₂ : (Fin (n + 1) → F) → ℂ}
    (h₁ : Integrable (fun q ↦ equalRankIntegrand W W' Φ s q.out) ρ)
    (h₂ : Integrable (fun q ↦ equalRankIntegrand W W' Φ₂ s q.out) ρ) :
    equalRankIntegral ρ W W' (Φ + Φ₂) s =
      equalRankIntegral ρ W W' Φ s + equalRankIntegral ρ W W' Φ₂ s := by
  rw [equalRankIntegral_def, equalRankIntegral_def, equalRankIntegral_def, ← integral_add h₁ h₂]
  simp only [equalRankIntegrand_def, Pi.add_apply, mul_add, add_mul]

/-- The integral is homogeneous in `W`. -/
theorem equalRankIntegral_const_smul_left (c : ℂ) :
    equalRankIntegral ρ (c • W) W' Φ s = c * equalRankIntegral ρ W W' Φ s := by
  simp only [equalRankIntegral_def, equalRankIntegrand_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul]

/-- The integral is homogeneous in `W'`. -/
theorem equalRankIntegral_const_smul_right (c : ℂ) :
    equalRankIntegral ρ W (c • W') Φ s = c * equalRankIntegral ρ W W' Φ s := by
  simp only [equalRankIntegral_def, equalRankIntegrand_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    mul_left_comm _ c, integral_const_mul]

/-- The integral is homogeneous in `Φ`. In particular it vanishes for `Φ = 0`. -/
theorem equalRankIntegral_const_smul_test (c : ℂ) :
    equalRankIntegral ρ W W' (c • Φ) s = c * equalRankIntegral ρ W W' Φ s := by
  simp only [equalRankIntegral_def, equalRankIntegrand_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    mul_left_comm _ c, integral_const_mul]

/-- **Twisting `W` by `|det| ^ t` translates `s` to `s + t`.** -/
theorem equalRankIntegral_absDet_cpow_mul_left (t : ℂ) :
    equalRankIntegral ρ (fun a ↦ ((absDet a : ℝ) : ℂ) ^ t * W a) W' Φ s =
      equalRankIntegral ρ W W' Φ (s + t) := by
  simp only [equalRankIntegral_def, equalRankIntegrand_def,
    Complex.cpow_add _ _ (coe_absDet_ne_zero _)]
  congr! 2
  ring

/-- **Twisting `W'` by `|det| ^ t` translates `s` to `s + t`.** -/
theorem equalRankIntegral_absDet_cpow_mul_right (t : ℂ) :
    equalRankIntegral ρ W (fun a ↦ ((absDet a : ℝ) : ℂ) ^ t * W' a) Φ s =
      equalRankIntegral ρ W W' Φ (s + t) := by
  simp only [equalRankIntegral_def, equalRankIntegrand_def,
    Complex.cpow_add _ _ (coe_absDet_ne_zero _)]
  congr! 2
  ring

/-! ### Translation, convergence and holomorphy -/

/-- **Equivariance under `GLₙ`**: right translation of `W`, `W'` and `Φ` by `k` multiplies
`Ψ(s, W, W', Φ)` by `|det k| ^ (-s)`. -/
theorem equalRankIntegral_comp_mul_right [MeasurableMul (GL (Fin (n + 1)) F)]
    [SMulInvariantMeasure (GL (Fin (n + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (n + 1)) F) ρ]
    {ψ : AddChar F ℂ} {W W' : GL (Fin (n + 1)) F → ℂ} (hW : IsWhittakerFunction ψ W)
    (hW' : IsWhittakerFunction ψ⁻¹ W') (Φ : (Fin (n + 1) → F) → ℂ) (s : ℂ)
    (k : GL (Fin (n + 1)) F) :
    equalRankIntegral ρ (fun a ↦ W (a * k)) (fun a ↦ W' (a * k))
        (fun v ↦ Φ (v ᵥ* (k : Matrix (Fin (n + 1)) (Fin (n + 1)) F))) s =
      ((absDet k : ℝ) : ℂ) ^ (-s) * equalRankIntegral ρ W W' Φ s := by
  simp only [equalRankIntegral_def, equalRankIntegrand_comp_mul_right, integral_const_mul]
  rw [Subgroup.integral_out_mul_eq_self _ ρ (equalRankIntegrand_coe_mul hW hW' Φ s)]

variable {ρ W W' Φ}

omit [MeasurableSpace (GL (Fin (n + 1)) F)] in
private theorem equalRankIntegrand_ofReal (σ : ℝ) (g : GL (Fin (n + 1)) F) :
    equalRankIntegrand W W' Φ σ g =
      W g * W' g * Φ ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).row (Fin.last n)) *
        ((absDet g : ℝ) ^ σ : ℝ) := by
  rw [equalRankIntegrand_def, Complex.ofReal_cpow (NNReal.coe_nonneg _)]

/-- **Convergence on a half-plane.** If `Ψ(σ, W, W', Φ)` converges absolutely for every real
`σ > α`, then `Ψ(s, W, W', Φ)` converges absolutely for every `s` with `α < re s`. -/
theorem integrable_equalRankIntegrand_of_forall_lt {α : ℝ}
    (hint : ∀ σ : ℝ, α < σ → Integrable (fun q ↦ equalRankIntegrand W W' Φ σ q.out) ρ) {s : ℂ}
    (hs : α < s.re) : Integrable (fun q ↦ equalRankIntegrand W W' Φ s q.out) ρ := by
  simp only [equalRankIntegrand_ofReal] at hint
  simp only [equalRankIntegrand_def]
  exact integrable_mul_cpow_of_lt_re (fun q ↦ NNReal.coe_pos.2 (absDet_pos _)) hint hs

/-- **Holomorphy on a half-plane.** If `Ψ(σ, W, W', Φ)` converges absolutely for every real `σ > α`,
then `Ψ(s, W, W', Φ)` is holomorphic in `s` on `α < re s`. -/
theorem differentiableOn_equalRankIntegral {α : ℝ}
    (hint : ∀ σ : ℝ, α < σ → Integrable (fun q ↦ equalRankIntegrand W W' Φ σ q.out) ρ) :
    DifferentiableOn ℂ (equalRankIntegral ρ W W' Φ) {s | α < s.re} := by
  simp only [equalRankIntegrand_ofReal] at hint
  simp only [funext (equalRankIntegral_def ρ W W' Φ), equalRankIntegrand_def]
  exact differentiableOn_integral_mul_cpow_of_forall_integrable
    (fun q ↦ NNReal.coe_pos.2 (absDet_pos _)) hint

end TauCeti.RankinSelberg
