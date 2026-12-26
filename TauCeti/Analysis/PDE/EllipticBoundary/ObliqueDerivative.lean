/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.PDE.EllipticBoundary.LopatinskiiShapiro

/-!
# The oblique derivative problem for the Laplacian

Freeze the Laplacian at a boundary point of a domain in `ℝ × E`, with inner normal `n`, and take
a tangential frequency `ξ′ ∈ E`. With `D = -i∂`, the operator `-Δ` has the symbol `|ξ|²`, so on
the line `ξ′ + τn` it becomes the polynomial `τ² + |ξ′|²` in the normal dual variable `τ`
(`TauCeti.laplaceNormalSymbol`). For `ξ′ ≠ 0` its roots are `±i|ξ′|`, none of them real, and the
factor `M⁺` carrying the root in the upper half-plane is `τ - i|ξ′|`
(`TauCeti.plusFactor_laplaceNormalSymbol`). So the bounded solutions on the half-line of
`(D_t² + |ξ′|²) v = 0` are the multiples of `e^{-|ξ′|t}`
(`TauCeti.isBoundedHalfLineSolution_laplaceNormalSymbol_iff`), and the Laplacian takes exactly one
boundary condition.

The oblique derivative `β · ∇ = iβ · D` along a real vector `β = β₀n + β′`, `β′ ∈ E`, has on the
same line the symbol `i(β₀τ + ⟨β′, ξ′⟩)` (`TauCeti.obliqueSymbol`); a zero-order term `γ u` does
not change it. Evaluated at the root `τ = i|ξ′|` it is `i(⟨β′, ξ′⟩ + iβ₀|ξ′|)`, which vanishes
exactly when `β₀ = 0` and `⟨β′, ξ′⟩ = 0`. Hence the oblique derivative problem satisfies the
Lopatinskii–Shapiro condition at `ξ′ ≠ 0` exactly when `β₀ ≠ 0` or `⟨β′, ξ′⟩ ≠ 0`
(`TauCeti.isLopatinskiiShapiroAt_oblique_iff`), and at every `ξ′ ≠ 0` exactly when `β` is not
tangent (`β₀ ≠ 0`), or the boundary is a curve (`dim E = 1`) and `β′ ≠ 0`
(`TauCeti.forall_isLopatinskiiShapiroAt_oblique_iff`). In particular the Neumann condition
satisfies it in every dimension, while a nonzero tangential derivative does exactly in the plane:
when `dim E ≥ 2` some `ξ′ ≠ 0` is orthogonal to `β′`.

## Main definitions

* `TauCeti.laplaceNormalSymbol ξ′`: the polynomial `τ² + |ξ′|²`, the symbol of `-Δ` on the line
  `ξ′ + τn`.
* `TauCeti.obliqueSymbol β₀ β′ ξ′`: the polynomial `i(β₀τ + ⟨β′, ξ′⟩)`, the symbol of
  `β · ∇` on that line.

## Main results

* `TauCeti.isBoundedHalfLineSolution_laplaceNormalSymbol_iff`: the bounded solutions on the
  half-line are the multiples of `e^{-|ξ′|t}`.
* `TauCeti.isLopatinskiiShapiroAt_oblique_iff`: the condition at one frequency `ξ′ ≠ 0`.
* `TauCeti.forall_isLopatinskiiShapiroAt_oblique_iff`: the condition at every frequency holds
  exactly when `β₀ ≠ 0`, or `dim E = 1` and `β′ ≠ 0`.

## References

* S. Agmon, A. Douglis, L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions I*, Comm. Pure Appl.
  Math. 12 (1959), Section 1.
* J. T. Wloka, B. Rowley, B. Lawruk, *Boundary value problems for elliptic systems*, Cambridge
  University Press (1995), Chapter 9.
-/

public section

noncomputable section

open Polynomial Complex Module
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*}

section Laplacian

variable [NormedAddCommGroup E] {ξ' : E}

/-- The symbol of `-Δ` on the line `ξ′ + τn` through a tangential frequency `ξ′` in the direction
of the normal `n`: the polynomial `τ² + |ξ′|²` in `τ`. -/
def laplaceNormalSymbol (ξ' : E) : ℂ[X] :=
  X ^ 2 + C ((‖ξ'‖ ^ 2 : ℝ) : ℂ)

/-- Unfolding `TauCeti.laplaceNormalSymbol`. -/
theorem laplaceNormalSymbol_def (ξ' : E) :
    laplaceNormalSymbol ξ' = X ^ 2 + C ((‖ξ'‖ ^ 2 : ℝ) : ℂ) :=
  (rfl)

/-- The value of the normal symbol of `-Δ` at `z` is `z² + |ξ′|²`. -/
@[simp]
theorem eval_laplaceNormalSymbol (ξ' : E) (z : ℂ) :
    (laplaceNormalSymbol ξ').eval z = z ^ 2 + (‖ξ'‖ : ℂ) ^ 2 := by
  simp [laplaceNormalSymbol_def]

/-- The normal symbol of `-Δ` factors as `(τ + i|ξ′|)(τ - i|ξ′|)`. -/
theorem laplaceNormalSymbol_eq_mul (ξ' : E) :
    laplaceNormalSymbol ξ' = (X - C (-(I * ‖ξ'‖))) * (X - C (I * ‖ξ'‖)) := by
  have hI : (C I : ℂ[X]) ^ 2 = -1 := by rw [← C_pow, I_sq, C_neg, C_1]
  simp only [laplaceNormalSymbol_def, ofReal_pow, C_pow, C_neg, C_mul]
  linear_combination C (‖ξ'‖ : ℂ) ^ 2 * hI

/-- The normal symbol of `-Δ` vanishes at no real `τ` unless `ξ′ = 0` and `τ = 0`. -/
theorem eval_laplaceNormalSymbol_ne_zero {τ : ℝ} (h : ξ' ≠ 0 ∨ τ ≠ 0) :
    (laplaceNormalSymbol ξ').eval (τ : ℂ) ≠ 0 := by
  have hpos : 0 < τ ^ 2 + ‖ξ'‖ ^ 2 := by
    rcases h with h | h
    · positivity
    · positivity
  rw [eval_laplaceNormalSymbol]
  exact_mod_cast hpos.ne'

/-- For `ξ′ ≠ 0` the factor `M⁺` of the normal symbol of `-Δ` is `τ - i|ξ′|`: of the two roots
`±i|ξ′|`, only `i|ξ′|` lies in the upper half-plane. -/
theorem plusFactor_laplaceNormalSymbol (hξ' : ξ' ≠ 0) :
    plusFactor (laplaceNormalSymbol ξ') = X - C (I * ‖ξ'‖) := by
  have hr : 0 < ‖ξ'‖ := norm_pos_iff.mpr hξ'
  rw [plusFactor_def, laplaceNormalSymbol_eq_mul,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C, Multiset.singleton_add]
  simp [Multiset.filter_singleton, hr, hr.le]

/-- For `ξ′ ≠ 0` the normal symbol of `-Δ` has exactly one root in the upper half-plane: the
Laplacian takes one boundary condition. -/
theorem upperRootCount_laplaceNormalSymbol (hξ' : ξ' ≠ 0) :
    upperRootCount (laplaceNormalSymbol ξ') = 1 := by
  rw [← natDegree_plusFactor_eq_upperRootCount, plusFactor_laplaceNormalSymbol hξ',
    natDegree_X_sub_C]

/-- A bounded solution of `D_t² v = 0` on the half-line, the case `ξ′ = 0`, is constant: it is
affine, and bounded on `[0, ∞)`. -/
private theorem eq_of_isBoundedHalfLineSolution_X_pow_two {v : ℝ → ℂ}
    (hv : IsBoundedHalfLineSolution (X ^ 2) v) (t : ℝ) : v t = v 0 := by
  obtain ⟨hv, h, M, hM⟩ := isBoundedHalfLineSolution_def.mp hv
  have hd : Differentiable ℝ v := hv.differentiable (by simp)
  have hd' : Differentiable ℝ (deriv v) := (hv.iterate_deriv 1).differentiable (by simp)
  -- `v'' = 0`, so `v' = d` is constant and `v(t) = v(0) + d t`.
  have h2 : ∀ x, deriv (deriv v) x = 0 := fun x ↦ by
    simpa [iteratedDeriv_eq_iterate] using h x
  set d := deriv v 0
  have hw : ∀ y : ℝ, HasDerivAt (fun x : ℝ ↦ v x - d * x) (deriv v y - d) y := fun y ↦ by
    simpa using (hd y).hasDerivAt.fun_sub ((hasDerivAt_id y).ofReal_comp.const_mul d)
  have haff : ∀ x : ℝ, v x = v 0 + d * x := fun x ↦ by
    have hc := is_const_of_deriv_eq_zero (fun y ↦ (hw y).differentiableAt)
      (fun y ↦ by rw [(hw y).deriv, is_const_of_deriv_eq_zero hd' h2 y 0, sub_self]) x 0
    simp only [ofReal_zero, mul_zero, sub_zero] at hc
    linear_combination hc
  -- A nonzero slope would make `v` unbounded on `[0, ∞)`.
  have hd0 : d = 0 := by
    by_contra hne
    have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hne
    have hM0 : ‖v 0‖ ≤ M := hM 0 (Set.mem_Ici.mpr le_rfl)
    set T := (M + ‖v 0‖ + 1) / ‖d‖
    have hT : 0 ≤ T := div_nonneg (by linarith [norm_nonneg (v 0)]) hpos.le
    have hdT : ‖d * T‖ = M + ‖v 0‖ + 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hT, mul_div_cancel₀ _ hpos.ne']
    have hvT := hM T hT
    rw [haff T] at hvT
    have htri : ‖d * T‖ ≤ ‖v 0 + d * T‖ + ‖v 0‖ := by
      simpa using norm_sub_le (v 0 + d * T) (v 0)
    linarith
  rw [haff t, hd0, zero_mul, add_zero]

/-- The bounded solutions on the half-line of `(D_t² + |ξ′|²) v = 0` are the multiples of
`e^{-|ξ′|t}`; for `ξ′ = 0` these are the constants. -/
theorem isBoundedHalfLineSolution_laplaceNormalSymbol_iff {v : ℝ → ℂ} :
    IsBoundedHalfLineSolution (laplaceNormalSymbol ξ') v ↔
      ∃ c : ℂ, ∀ t, v t = c * Real.exp (-(‖ξ'‖ * t)) := by
  -- `e^{-|ξ′|t}` is `e^{iσt}` for the root `σ = i|ξ′|` of the symbol.
  have hexp : ∀ t : ℝ, exp (I * (I * ‖ξ'‖) * t) = Real.exp (-(‖ξ'‖ * t)) := fun t ↦ by
    rw [ofReal_exp]
    congr 1
    push_cast
    linear_combination (‖ξ'‖ * t : ℂ) * I_sq
  constructor
  · intro hv
    rcases eq_or_ne ξ' 0 with rfl | hξ'
    · refine ⟨v 0, fun t ↦ ?_⟩
      rw [norm_zero, zero_mul, neg_zero, Real.exp_zero, ofReal_one, mul_one]
      refine eq_of_isBoundedHalfLineSolution_X_pow_two ?_ t
      simpa [laplaceNormalSymbol_def] using hv
    rw [isBoundedHalfLineSolution_iff fun τ ↦ eval_laplaceNormalSymbol_ne_zero (Or.inl hξ'),
      plusFactor_laplaceNormalSymbol hξ'] at hv
    refine ⟨v 0, fun t ↦ ?_⟩
    rw [eq_exp_mul_of_polyDerivOp_X_sub_C_eq_zero (hv.1.differentiable (by simp)) hv.2 0 t,
      ofReal_zero, sub_zero, hexp, mul_comm]
  · rintro ⟨c, hc⟩
    have hroot : (laplaceNormalSymbol ξ').IsRoot (I * ‖ξ'‖) := by
      simp [IsRoot, mul_pow]
    obtain ⟨hs, heq⟩ := mem_polyDerivOpKer.mp
      (Submodule.smul_mem _ c (cexp_mem_polyDerivOpKer hroot))
    have hv : v = c • fun t : ℝ ↦ exp (I * (I * ‖ξ'‖) * t) := by
      ext t
      rw [hc, Pi.smul_apply, smul_eq_mul, hexp]
    -- `|c e^{-|ξ′|t}| ≤ |c|` for `t ≥ 0`.
    refine hv ▸ isBoundedHalfLineSolution_def.mpr ⟨hs, heq, ‖c‖, fun t ht ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hexp, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg c)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (norm_nonneg _) ht)))

end Laplacian

section Oblique

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ξ' : E}

/-- The symbol of the oblique derivative `β · ∇ = iβ · D` along `β = β₀n + β′`, `β′ ∈ E`, on the
line `ξ′ + τn`: the polynomial `i(β₀τ + ⟨β′, ξ′⟩)` in `τ`. -/
def obliqueSymbol (β₀ : ℝ) (β' ξ' : E) : ℂ[X] :=
  C I * (C (β₀ : ℂ) * X + C ((⟪β', ξ'⟫_ℝ : ℝ) : ℂ))

/-- Unfolding `TauCeti.obliqueSymbol`. -/
theorem obliqueSymbol_def (β₀ : ℝ) (β' ξ' : E) :
    obliqueSymbol β₀ β' ξ' = C I * (C (β₀ : ℂ) * X + C ((⟪β', ξ'⟫_ℝ : ℝ) : ℂ)) :=
  (rfl)

/-- The value of the oblique symbol at `z` is `i(β₀z + ⟨β′, ξ′⟩)`. -/
@[simp]
theorem eval_obliqueSymbol (β₀ : ℝ) (β' ξ' : E) (z : ℂ) :
    (obliqueSymbol β₀ β' ξ').eval z = I * (β₀ * z + ⟪β', ξ'⟫_ℝ) := by
  simp [obliqueSymbol_def]

/-- **The oblique derivative problem at one frequency.** For `ξ′ ≠ 0` the Laplacian with the
boundary operator `β · ∇` satisfies the Lopatinskii–Shapiro condition exactly when `β₀ ≠ 0` or
`⟨β′, ξ′⟩ ≠ 0`. -/
theorem isLopatinskiiShapiroAt_oblique_iff (hξ' : ξ' ≠ 0) (β₀ : ℝ) (β' : E) :
    IsLopatinskiiShapiroAt (laplaceNormalSymbol ξ') (fun _ : Unit ↦ obliqueSymbol β₀ β' ξ') ↔
      β₀ ≠ 0 ∨ ⟪β', ξ'⟫_ℝ ≠ 0 := by
  have hr : ‖ξ'‖ ≠ 0 := norm_ne_zero_iff.mpr hξ'
  rw [isLopatinskiiShapiroAt_iff_eval_ne_zero
    (fun τ ↦ eval_laplaceNormalSymbol_ne_zero (Or.inl hξ')) (plusFactor_laplaceNormalSymbol hξ'),
    eval_obliqueSymbol]
  -- `i(β₀ · i|ξ′| + ⟨β′, ξ′⟩) = -β₀|ξ′| + i⟨β′, ξ′⟩`, a complex number with real coordinates.
  have heq : I * (β₀ * (I * ‖ξ'‖) + ⟪β', ξ'⟫_ℝ) = ⟨-(β₀ * ‖ξ'‖), ⟪β', ξ'⟫_ℝ⟩ := by
    apply Complex.ext <;> simp
  rw [heq, Ne, Complex.ext_iff]
  simp [hr, imp_iff_not_or]

/-- **The oblique derivative problem.** In `ℝ × E`, `E` nontrivial, the Laplacian with the
boundary operator `β · ∇`, `β = β₀n + β′`, satisfies the Lopatinskii–Shapiro condition at every
tangential frequency `ξ′ ≠ 0` exactly when `β` is not tangent (`β₀ ≠ 0`), or the dimension is two
(`dim E = 1`) and `β′ ≠ 0`. -/
theorem forall_isLopatinskiiShapiroAt_oblique_iff [Nontrivial E] (β₀ : ℝ) (β' : E) :
    (∀ ξ' : E, ξ' ≠ 0 →
        IsLopatinskiiShapiroAt (laplaceNormalSymbol ξ') fun _ : Unit ↦ obliqueSymbol β₀ β' ξ') ↔
      β₀ ≠ 0 ∨ (finrank ℝ E = 1 ∧ β' ≠ 0) := by
  rw [forall₂_congr fun ξ' hξ' ↦ isLopatinskiiShapiroAt_oblique_iff hξ' β₀ β']
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hβ₀ ↦ ?_, fun h ξ' hξ' ↦ ?_⟩
  · -- Every `ξ′ ≠ 0` has `⟨β′, ξ′⟩ ≠ 0`: the functional `⟨β′, ·⟩` is injective, so `E` embeds
    -- into `ℝ`.
    have hinj : ∀ ξ' : E, ξ' ≠ 0 → ⟪β', ξ'⟫_ℝ ≠ 0 := fun ξ' hξ' ↦ (h ξ' hξ').resolve_left hβ₀
    have hf : Function.Injective (innerₛₗ ℝ β') := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun x hx ↦ not_not.mp fun hx0 ↦ hinj x hx0 (by simpa using hx)
    have := FiniteDimensional.of_injective _ hf
    have hle := LinearMap.finrank_le_finrank_of_injective hf
    rw [Module.finrank_self] at hle
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨le_antisymm hle Module.finrank_pos, fun h0 ↦ hinj x hx (by simp [h0])⟩
  · -- In dimension one, `ξ′ = cβ′` with `c ≠ 0`, and `⟨β′, cβ′⟩ = c|β′|² ≠ 0`.
    refine h.imp_right fun ⟨hE, hβ'⟩ ↦ ?_
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' β' hβ').mp hE ξ'
    have hc : c ≠ 0 := by
      rintro rfl
      simp at hξ'
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_ne_zero hc (pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ'))

end Oblique

end TauCeti
