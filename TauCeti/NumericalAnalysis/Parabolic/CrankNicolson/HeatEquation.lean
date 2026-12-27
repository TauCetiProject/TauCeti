/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.CrankNicolson.Basic
public import TauCeti.NumericalAnalysis.Parabolic.RitzError

/-!
# Error of the Crank–Nicolson Galerkin method for the heat equation

Let `Ω ⊆ ℝᵈ` be an open set on which the Dirichlet problem for the Laplacian has `H²` regularity,
and let `S h ⊆ H¹₀(Ω)`, `0 < h < 1`, be trial spaces of approximation order `r ≥ 2`
(`TauCeti.HasApproximationOrder`). Let `u` be a strong solution of the heat equation `u' - Δu = f`
with zero boundary values, such that

* `u(t)` and `u'(t)` lie in `H^s(Ω)` for some `1 ≤ s ≤ r`;
* `u'` is twice differentiable in time with values in `L²(Ω)`, with derivatives `u''` and `u'''`;
* `w`, twice differentiable in time with values in `L²(Ω)` and with second derivative `w''`,
  represents the Dirichlet form on the trial space: `∫_Ω ∇u(t) · ∇χ = ⟪w(t), χ⟫` for `χ ∈ S h`.

If `S h` is finite-dimensional, the Crank–Nicolson method in `S h` with step `k ≥ 0` and forcing
`f((n + 1/2) k)` satisfies

`‖U n - u(nk)‖ ≤ ‖U 0 - u(0)‖ + C h^s (|u(0)|_s + |u(nk)|_s + ∫₀^{nk} |u'|_s)`
`  + (k² / 8) ∫₀^{nk} ‖u'''‖ + (k² / 4) ∫₀^{nk} ‖w''‖`.

The norms are those of `L²(Ω)`, `|·|_s` is the seminorm of the derivatives of order `s`, and `C`
does not depend on `h`, `k`, `s`, `u` or `f`, and depends on `S` only through `r` and the constant
of the approximation order. In the smooth case `w = -Δu` and `w'' = -Δu''`, so the last integral is
that of `‖Δu''‖`. If the initial error is of order `h^s + k²`, and the seminorms `|u(t)|_s` and the
three integrals are bounded on a fixed time interval, then the error on that interval is of order
`h^s + k²`.

This is the abstract bound `TauCeti.crankNicolson_error_le`, with the defects of the Ritz
projection estimated by `TauCeti.exists_ritz_error_le`. It is stated in `ℝ≥0∞`, so that no
integrability of `|u'|_s`, `‖u'''‖` or `‖w''‖` is assumed.

## Main results

* `TauCeti.exists_crankNicolson_error_le`: the error bound.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  Theorem 1.6, p. 16.
-/

public section

open MeasureTheory TopologicalSpace Set TauCeti.PDE
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Crank–Nicolson Galerkin method for the heat equation.** Under `H²` regularity of the
Dirichlet problem and approximation order `r ≥ 2` with constant `C` there is `C'`, the same for all
such families `S`, such that the following holds for `1 ≤ s ≤ r`, `0 < h < 1` with `S h`
finite-dimensional, and every step `k ≥ 0`. Let `u` be a strong solution of the heat equation
whose values `u(t)` and derivatives `u'(t)` lie in `H^s(Ω)` (through `us t` and `ust t`) and whose
second and third time derivatives in `L²(Ω)` are `u2` and `u3`. Let `w`, with first and second time
derivatives `w1` and `w2`, represent the Dirichlet form on the trial space,
`∫_Ω ∇u(t) · ∇χ = ⟪w t, χ⟫` for `χ ∈ S h`; `w = -Δu` does so when `Δu(t) ∈ L²(Ω)`. Then for
every solution `U` of the Crank–Nicolson method in `S h` with forcing `f((n + 1/2) k)`,
`‖U n - u(nk)‖` is at most `‖U 0 - u(0)‖ + C' h^s (|u(0)|_s + |u(nk)|_s + ∫₀^{nk} |u'|_s)`
`+ (k² / 8) ∫₀^{nk} ‖u3‖ + (k² / 4) ∫₀^{nk} ‖w2‖`. Thomée, Theorem 1.6, is the case `s = r`. -/
theorem exists_crankNicolson_error_le {r : ℕ} (hr : 2 ≤ r) (C : ℝ) {Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ S : ℝ → Submodule ℝ (W1p0 volume Ω 2), HasApproximationOrder Ω r C S →
      ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h) →
      ∀ s, 1 ≤ s → s ≤ r → ∀ k : ℝ, 0 ≤ k →
      ∀ (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u : ℝ → W1p0 volume Ω 2) (U : ℕ → W1p0 volume Ω 2)
        (u2 u3 w w1 w2 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (us ust : ℝ → Wkp volume Ω 2 s),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) f (Ici 0) u →
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ W1p0.valueL (derivWithin u (Ici 0) τ)) (u2 t) (Ici 0) t) →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u2 (u3 t) (Ici 0) t) →
      (∀ t ∈ Ici (0 : ℝ), ∀ χ ∈ S h,
        dirichletFormH1L0 Ω (u t) χ = ⟪w t, W1p0.valueL χ⟫_ℝ) →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (w1 t) (Ici 0) t) →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w1 (w2 t) (Ici 0) t) →
      IsThetaSchemeSolution W1p0.valueL (dirichletFormH1L0 Ω) (S h) (1 / 2) k
        (fun n ↦ f ((n + 1 / 2) * k)) U →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value s (us t) = W1p.value (u t : W1p volume Ω 2)) →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value s (ust t) =
        W1p.value ((derivWithin u (Ici 0) t : W1p0 volume Ω 2) : W1p volume Ω 2)) →
      ∀ n : ℕ, ‖W1p0.valueL (U n - u (n * k))‖ₑ ≤ ‖W1p0.valueL (U 0 - u 0)‖ₑ +
        ENNReal.ofReal (C' * h ^ s) * (ENNReal.ofReal (Wkp.seminorm s s le_rfl (us 0)) +
          ENNReal.ofReal (Wkp.seminorm s s le_rfl (us (n * k))) +
          ∫⁻ τ in Icc 0 (n * k), ENNReal.ofReal (Wkp.seminorm s s le_rfl (ust τ))) +
        ENNReal.ofReal (k ^ 2 / 8) * (∫⁻ τ in Icc 0 (n * k), ‖u3 τ‖ₑ) +
        ENNReal.ofReal (k ^ 2 / 4) * ∫⁻ τ in Icc 0 (n * k), ‖w2 τ‖ₑ := by
  obtain ⟨C', hC', hC⟩ := exists_ritz_error_le hr C hreg
  refine ⟨C', hC', fun S hS h hh _ s hs1 hsr k hk f u U u2 u3 w w1 w2 us ust hu hu2 hu3 hw hw1 hw2
    hU hus hust n ↦ ?_⟩
  -- The form is nondegenerate on `S h`: if `a(v, ·) = 0` there, `v` is a Ritz projection of `0`.
  have hnd (v) (hv : v ∈ S h) (h0 : ∀ χ ∈ S h, dirichletFormH1L0 Ω v χ = 0) : v = 0 := by
    have hle := hC S hS h hh s hs1 hsr 0 0 (by simp) v ⟨hv, fun χ hχ ↦ by simpa using h0 χ hχ⟩
    rw [map_zero, mul_zero, ZeroMemClass.coe_zero, sub_zero] at hle
    have hv0 := norm_le_zero_iff.1
      ((le_add_of_nonneg_right (mul_nonneg hh.1.le (norm_nonneg _))).trans hle)
    exact W1p0.valueL_injective (by rw [W1p0.valueL_apply, hv0, map_zero])
  obtain ⟨R, hR⟩ := exists_continuousLinearMap_isRitzProjection (dirichletFormH1L0 Ω) (S h) hnd
  -- The `L²` part of the Ritz projection error.
  have hRle (v : W1p0 volume Ω 2) (vs : Wkp volume Ω 2 s)
      (hv : Wkp.value s vs = W1p.value (v : W1p volume Ω 2)) : ‖W1p0.valueL (R v - v)‖ₑ ≤
        ENNReal.ofReal (C' * h ^ s) * ENNReal.ofReal (Wkp.seminorm s s le_rfl vs) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hC' (pow_nonneg hh.1.le s)), ← ofReal_norm,
      W1p0.valueL_apply, Submodule.coe_sub]
    exact ENNReal.ofReal_le_ofReal <| (le_add_of_nonneg_right
      (mul_nonneg hh.1.le (norm_nonneg _))).trans
        (hC S hS h hh s hs1 hsr v vs hv (R v) (hR v))
  have h0 : ‖W1p0.valueL (U 0 - R (u 0))‖ₑ ≤ ‖W1p0.valueL (U 0 - u 0)‖ₑ +
      ENNReal.ofReal (C' * h ^ s) * ENNReal.ofReal (Wkp.seminorm s s le_rfl (us 0)) := by
    rw [← sub_sub_sub_cancel_right (U 0) (R (u 0)) (u 0), map_sub]
    exact eNorm_sub_le.trans (add_le_add_right (hRle _ _ (hus 0 self_mem_Ici)) _)
  have hI := (setLIntegral_mono' (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := n * k))
    fun τ hτ ↦ hRle _ _ (hust τ hτ.1)).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  refine (crankNicolson_error_le hnd (fun v _ ↦ dirichletFormH1L0_self_nonneg (Ω := Ω) v) hk
    hu hu2 hu3 hw hw1 hw2 hU (fun τ _ ↦ hR (u τ)) (fun τ _ ↦ hR _) n).trans ?_
  rw [mul_add, mul_add, ← add_assoc, ← add_assoc]
  gcongr
  exact hRle _ _ (hus _ (mul_nonneg n.cast_nonneg hk))

end TauCeti
