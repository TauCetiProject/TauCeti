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
-/

public section

open Complex Finset Metric Module Set TopologicalSpace
open scoped ENNReal Matrix

namespace TauCeti

/-- An eigenvalue of the companion matrix is a root of the indicial polynomial. -/
private theorem LinearEquation.pow_add_sum_eq_zero_of_hasEigenvalue {U : Opens ℂ} {n : ℕ}
    (E : LinearEquation U n) {z a : ℂ}
    (ha : End.HasEigenvalue (E.companion z).mulVecLin a) :
    a ^ n + ∑ j, HolomorphicFunctions.extend (E.coeff j) z * a ^ (j : ℕ) = 0 := by
  obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
  have hrow (i : Fin n) : (E.companion z *ᵥ w) i = a * w i := congrFun hw.apply_eq_smul i
  -- The eigenvector is a multiple of `(1, a, …, a ^ (n - 1))`.
  have hpow (m : ℕ) (hm : m < n) : w ⟨m, hm⟩ = a ^ m * w ⟨0, E.order_pos⟩ := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hrow ⟨m, by omega⟩
      rw [E.companion_mulVec_of_lt z w _ hm] at h
      rw [h, ih, pow_succ', mul_assoc]
  have hw₀ : w ⟨0, E.order_pos⟩ ≠ 0 := fun h ↦ hw.2 <| funext fun i ↦ by
    rw [hpow i i.isLt, h, mul_zero, Pi.zero_apply]
  have hn := Nat.sub_add_cancel (Nat.succ_le_iff.mpr E.order_pos)
  have hlast := hrow ⟨n - 1, by have := E.order_pos; omega⟩
  rw [E.companion_mulVec_of_not_lt z w _ (by simp only; omega), hpow (n - 1), ← mul_assoc,
    ← pow_succ', hn] at hlast
  refine (mul_eq_zero.mp ?_).resolve_right hw₀
  rw [add_mul, ← hlast, neg_add_eq_zero, sum_mul]
  exact sum_congr rfl fun j _ ↦ by rw [hpow j j.isLt, mul_assoc]

private theorem exists_pow_add_sum_eq_zero {n : ℕ} (hn : 0 < n) (b : Fin n → ℂ) :
    ∃ a : ℂ, a ^ n + ∑ j, b j * a ^ (j : ℕ) = 0 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ)) (by
      rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
      · exact_mod_cast hn.ne'
      · simpa only [Polynomial.degree_X_pow] using Polynomial.degree_sum_fin_lt b)
  exact ⟨a, by simpa [Polynomial.eval_finsetSum] using ha⟩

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
  · obtain ⟨a, ha⟩ := exists_pow_add_sum_eq_zero hn fun j ↦ b j z₀
    exact ⟨fun _ ↦ a, 0, 0, fun _ ↦ ha, fun _ _ ↦ differentiableOn_const 0, eqOn_empty _ _⟩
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
  · have hei := he (σ i)
    rw [Matrix.toLinearMap_mulVecCLM] at hei
    have hroot := D.pow_add_sum_eq_zero_of_hasEigenvalue (z := z₀) (a := a (σ i)) <| by
      refine End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one ?_
      exact (Submodule.ne_bot_iff _).mpr ⟨e (σ i), hei, e.ne_zero (σ i)⟩
    simpa only [hDb _ (mem_eball_self hr), Function.comp_apply] using hroot
  · exact (differentiableOn_pi.mp ((H (σ i)).differentiableOn j) ⟨0, hn⟩).const_mul (c (σ i))
  · have h₀ := congrFun (hc hv) ⟨0, hn⟩
    simp only [iteratedDeriv_zero, id_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h₀
    rw [h₀, ← σ.sum_comp]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [logFrobenius_def, Function.comp_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring

end TauCeti
