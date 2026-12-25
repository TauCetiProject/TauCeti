/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.ODE.Complex.RegularSingularSystem.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.ODE.Complex.LinearEquation
import TauCeti.Analysis.ODE.Complex.RegularSingularSystem.Basis

/-!
# Logarithmic Frobenius expansions for scalar equations of arbitrary order

Let `b₀, …, b_{n-1}` be holomorphic on the disc `|z - z₀| < r`, and consider the equation

`θⁿ y + ∑_{j < n} bⱼ(z) θʲ y = 0`, with `θ = (z - z₀) d/dz`,

which has a regular singular point at `z₀`. In the logarithmic coordinate `z = z₀ + exp v` the
operator `θ` is `d/dv`, so the equation becomes `y⁽ⁿ⁾(v) + ∑_{j < n} bⱼ(z₀ + exp v) y⁽ʲ⁾(v) = 0`.
This file shows that every solution of it, on any connected open set, is a finite sum of terms
`exp (a v) v ^ j / j! g(z₀ + exp v)`, where `a` is a root of the indicial polynomial
`aⁿ + ∑_{j < n} bⱼ(z₀) aʲ` and `g` is holomorphic on the whole disc. The indicial roots may coincide
or differ by integers.

## Main results

* `TauCeti.exists_eqOn_sum_logFrobenius_of_iteratedDeriv_add_sum_eq_zero`: the expansion.

## Implementation notes

The vector `(y, y', …, y⁽ⁿ⁻¹⁾)` solves the system of the companion matrix
`TauCeti.LinearEquation.companion` (`TauCeti.LinearEquation.IsSolution.isCompanionSolution`), to
which the logarithmic Frobenius basis applies. The order `n = 0` is allowed; the equation then says
that `y` vanishes.

## References

* E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, 1955, Ch. 4,
  §5.
* The underlying system theorem is adapted from Kim Morrison's unpublished Lean project
  `fusion-implies-pivotal`, applied here to scalar equations via `TauCeti.LinearEquation.companion`.
-/

public section

open Complex Finset Metric Module Set TopologicalSpace
open scoped ENNReal Matrix

namespace TauCeti

/-- **Logarithmic Frobenius expansion of solutions of a scalar equation.** Let `b j`, for `j < n`,
be holomorphic on the disc `|z - z₀| < r`, and let `y` be a holomorphic solution of
`y⁽ⁿ⁾(v) + ∑ j, b j (z₀ + exp v) y⁽ʲ⁾(v) = 0` on a connected open set `U` that `v ↦ z₀ + exp v` maps
into the disc. Then on `U` the function `y` is a sum of `n` logarithmic Frobenius sums. Their
exponents are roots of the indicial polynomial `aⁿ + ∑ j, b j z₀ aʲ`, and their finitely many
coefficient functions are holomorphic on the whole disc.

This is the equation `θⁿ y + ∑ j, b j(z) θʲ y = 0`, with `θ = (z - z₀) d/dz`, in the logarithmic
coordinate `v = log (z - z₀)`. -/
theorem exists_eqOn_sum_logFrobenius_of_iteratedDeriv_add_sum_eq_zero {n : ℕ} {b : Fin n → ℂ → ℂ}
    {z₀ : ℂ} {r : ℝ≥0∞} (hb : ∀ j, DifferentiableOn ℂ (b j) (eball z₀ r)) {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUr : ∀ v ∈ U, exp v ∈ eball 0 r) {y : ℂ → ℂ}
    (hy : DifferentiableOn ℂ y U)
    (hode : ∀ v ∈ U,
      iteratedDeriv n y v + ∑ j, b j (z₀ + exp v) * iteratedDeriv j y v = 0) :
    ∃ (a : Fin n → ℂ) (k : Fin n → ℕ) (g : Fin n → ℕ → ℂ → ℂ),
      (∀ i, a i ^ n + ∑ j, b j z₀ * a i ^ (j : ℕ) = 0) ∧
      (∀ i j, DifferentiableOn ℂ (g i j) (eball z₀ r)) ∧
      EqOn y (fun v ↦ ∑ i, logFrobenius (a i) (k i) (g i) v (z₀ + exp v)) U := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, 0, 0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun v hv ↦ by simpa using hode v hv⟩
  rcases U.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (b j z₀) * Polynomial.X ^ (j : ℕ)) (by
        rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
        · exact_mod_cast hn.ne'
        · simpa only [Polynomial.degree_X_pow] using Polynomial.degree_sum_fin_lt fun j ↦ b j z₀)
    exact ⟨fun _ ↦ a, 0, 0, fun _ ↦ by simpa [Polynomial.eval_finsetSum] using ha,
      fun _ _ ↦ differentiableOn_const 0, eqOn_empty _ _⟩
  have hr : 0 < r := pos_of_mem_eball (hUr _ hne.some_mem)
  have hmaps : MapsTo (fun v ↦ z₀ + exp v) U (eball z₀ r) := fun v hv ↦ by
    simpa [eDist_eq_eNorm_sub] using hUr v hv
  -- The companion system on the disc, and its pullback to the logarithmic coordinate.
  let D : LinearEquation ⟨eball z₀ r, isOpen_eball⟩ n :=
    ⟨hn, fun j ↦ HolomorphicFunctions.of _ (b j) (hb j)⟩
  let P : LinearEquation ⟨U, hU⟩ n := ⟨hn, fun j ↦ HolomorphicFunctions.of _
    (fun v ↦ b j (z₀ + exp v)) ((hb j).comp (by fun_prop) hmaps)⟩
  have hDb (j : Fin n) {z : ℂ} (hz : z ∈ eball z₀ r) :
      HolomorphicFunctions.extend (D.coeff j) z = b j z := HolomorphicFunctions.extend_of _ hz
  have hPb (j : Fin n) {v : ℂ} (hv : v ∈ U) :
      HolomorphicFunctions.extend (P.coeff j) v = b j (z₀ + exp v) :=
    HolomorphicFunctions.extend_of _ hv
  have hPD {v : ℂ} (hv : v ∈ U) : P.companion v = D.companion (z₀ + exp v) := by
    ext i j
    simp only [LinearEquation.companion_apply, hPb j hv, hDb j (hmaps hv)]
  have hsol : P.IsSolution y := (P.isSolution_iff y).mpr ⟨hy.analyticOnNhd hU, fun v hv ↦ by
    simpa only [hPb _ hv] using hode v hv⟩
  have hA : DifferentiableOn ℂ (fun z ↦ (D.companion z).mulVecCLM) (eball z₀ r) :=
    Matrix.differentiableOn_mulVecCLM fun i j ↦ (D.analyticOnNhd_companion i j).differentiableOn
  obtain ⟨e, a, k, h, he, H, hh⟩ := exists_basis_isLogFrobeniusCoeff hA
  obtain ⟨c, hc, -⟩ := IsLogFrobeniusCoeff.existsUnique_eqOn_sum_smul_logFrobenius hA.continuousOn
    H e hh hU hUc hne differentiableOn_id hUr (f := fun v j ↦ iteratedDeriv j y v)
    (fun v hv ↦ by simpa [hPD hv] using hsol.isCompanionSolution.hasDerivAt v hv)
  -- Read off the first coordinate, and reindex the basis by `Fin n`.
  let σ : Fin n ≃ Fin (finrank ℂ (Fin n → ℂ)) := finCongr (finrank_fin_fun ℂ).symm
  refine ⟨a ∘ σ, k ∘ σ, fun i j z ↦ c (σ i) * h (σ i) j z ⟨0, hn⟩, fun i ↦ ?_, fun i j ↦ ?_,
    fun v hv ↦ ?_⟩
  · have hei := Matrix.toLinearMap_mulVecCLM (D.companion z₀) ▸ he (σ i)
    have hroot := (D.hasEigenvalue_companion_iff z₀ (a (σ i))).mp <|
      End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one <|
        (Submodule.ne_bot_iff _).mpr ⟨e (σ i), hei, e.ne_zero (σ i)⟩
    simpa only [hDb _ (mem_eball_self hr), Function.comp_apply] using hroot
  · exact (differentiableOn_pi.mp ((H (σ i)).differentiableOn j) ⟨0, hn⟩).const_mul (c (σ i))
  · have h₀ := congrFun (hc hv) ⟨0, hn⟩
    simp only [iteratedDeriv_zero, id_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h₀
    rw [h₀, ← σ.sum_comp]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply]
    rw [← smul_eq_mul, ← Pi.smul_apply, smul_logFrobenius]
    exact map_logFrobenius (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) ⟨0, hn⟩) _ _ _ _ _

end TauCeti
