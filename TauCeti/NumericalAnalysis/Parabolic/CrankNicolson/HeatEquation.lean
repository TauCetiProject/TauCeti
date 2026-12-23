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
and let `S h ⊆ H¹₀(Ω)`, `0 < h < 1`, be finite-dimensional trial spaces of approximation order
`r ≥ 2` (`TauCeti.HasApproximationOrder`). Let `u` be a strong solution of the heat equation
`u' - Δu = f` with zero boundary values, with `u(t)` and `u'(t)` in `H^r(Ω)`. The Crank–Nicolson
method in `S h` with step `k` and forcing `f((n + 1/2) k)` satisfies

`‖U n - u(nk)‖ ≤ ‖U 0 - u(0)‖ + C h^r (|u(0)|_r + |u(nk)|_r + ∫₀^{nk} |u'|_r)`
`  + (k² / 8) ∫₀^{nk} ‖u'''‖ + (k² / 4) ∫₀^{nk} ‖Δu''‖`,

so it is of order `h^r + k²`. The norms are those of `L²(Ω)`, `|·|_r` is the seminorm of the
derivatives of order `r`, and `C` does not depend on `h`, `k`, `u` or `f`.

This is the abstract bound `TauCeti.crankNicolson_error_le`, with the defects of the Ritz
projection estimated by `TauCeti.exists_ritz_error_le`. It is stated in `ℝ≥0∞`, so that no
integrability of `|u'|_r`, `‖u'''‖` or `‖Δu''‖` is assumed.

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
Dirichlet problem and approximation order `r ≥ 2` there is `C'` such that the following holds for
`0 < h < 1` and every step `k ≥ 0`. Let `u` be a strong solution of the heat equation whose values
`u(t)` and derivatives `u'(t)` lie in `H^r(Ω)` (through `ur t` and `urt t`) and whose second and
third time derivatives in `L²(Ω)` are `u2` and `u3`. Let `w`, with first and second time
derivatives `w1` and `w2`, represent the Dirichlet form on the trial space,
`∫_Ω ∇u(t) · ∇χ = ⟪w t, χ⟫` for `χ ∈ S h`; `w = -Δu` does so when `Δu(t) ∈ L²(Ω)`. Then for every
solution `U` of the Crank–Nicolson method in `S h` with forcing `f((n + 1/2) k)`, `‖U n - u(nk)‖`
is at most `‖U 0 - u(0)‖ + C' h^r (|u(0)|_r + |u(nk)|_r + ∫₀^{nk} |u'|_r)`
`+ (k² / 8) ∫₀^{nk} ‖u3‖ + (k² / 4) ∫₀^{nk} ‖w2‖`. Thomée, Theorem 1.6. -/
theorem exists_crankNicolson_error_le {r : ℕ} (hr : 2 ≤ r) {C Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω r C S)
    (hfin : ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ h ∈ Ioo (0 : ℝ) 1, ∀ k : ℝ, 0 ≤ k →
      ∀ (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u : ℝ → W1p0 volume Ω 2) (U : ℕ → W1p0 volume Ω 2)
        (u2 u3 w w1 w2 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (ur urt : ℝ → Wkp volume Ω 2 r),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) f (Ici 0) u →
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ W1p0.valueL (derivWithin u (Ici 0) s)) (u2 t) (Ici 0) t) →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u2 (u3 t) (Ici 0) t) →
      (∀ t ∈ Ici (0 : ℝ), ∀ χ ∈ S h,
        dirichletFormH1L0 Ω (u t) χ = ⟪w t, W1p0.valueL χ⟫_ℝ) →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (w1 t) (Ici 0) t) →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w1 (w2 t) (Ici 0) t) →
      IsThetaSchemeSolution W1p0.valueL (dirichletFormH1L0 Ω) (S h) (1 / 2) k
        (fun n ↦ f ((n + 1 / 2) * k)) U →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value r (ur t) = W1p.value (u t : W1p volume Ω 2)) →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value r (urt t) =
        W1p.value ((derivWithin u (Ici 0) t : W1p0 volume Ω 2) : W1p volume Ω 2)) →
      ∀ n : ℕ, ‖W1p0.valueL (U n - u (n * k))‖ₑ ≤ ‖W1p0.valueL (U 0 - u 0)‖ₑ +
        ENNReal.ofReal (C' * h ^ r) * (ENNReal.ofReal (Wkp.seminorm r r le_rfl (ur 0)) +
          ENNReal.ofReal (Wkp.seminorm r r le_rfl (ur (n * k))) +
          ∫⁻ s in Icc 0 (n * k), ENNReal.ofReal (Wkp.seminorm r r le_rfl (urt s))) +
        ENNReal.ofReal (k ^ 2 / 8) * (∫⁻ s in Icc 0 (n * k), ‖u3 s‖ₑ) +
        ENNReal.ofReal (k ^ 2 / 4) * ∫⁻ s in Icc 0 (n * k), ‖w2 s‖ₑ := by
  obtain ⟨C', hC', hC⟩ := exists_ritz_error_le hr hreg hS
  refine ⟨C', hC', fun h hh k hk f u U u2 u3 w w1 w2 ur urt hu hu2 hu3 hw hw1 hw2 hU hur hurt n ↦
    ?_⟩
  have := hfin h hh
  -- The Dirichlet form is definite: `‖v‖ ≤ 0 * ‖∇v‖` by duality if `v` is orthogonal to `H¹₀(Ω)`.
  have hnd (v) (hv : v ∈ S h) (h0 : ∀ χ ∈ S h, dirichletFormH1L0 Ω v χ = 0) : v = 0 := by
    have hv0 : W1p.gradient (v : W1p volume Ω 2) = 0 := by simpa using h0 v hv
    have hle := hreg.norm_value_le (Vh := ⊤) (e := v) zero_le_one
      (memLp_energyIntegrand_const_zero_zero 1) (fun x hx ↦
        (uniformlyEllipticOn_const_one_one (Ω : Set (EuclideanSpace ℝ (Fin d)))).upper_bound hx)
      (fun χ _ ↦ by rw [energyFormH1_one_zero_zero_eq_inner, hv0, inner_zero_left]) le_rfl
      fun _ z _ ↦ ⟨z, trivial, by simp⟩
    rw [hv0, norm_zero, mul_zero, norm_le_zero_iff] at hle
    exact W1p0.valueL_injective (by rw [W1p0.valueL_apply, hle, map_zero])
  obtain ⟨R, hR⟩ := exists_continuousLinearMap_isRitzProjection (dirichletFormH1L0 Ω) (S h) hnd
  -- The `L²` part of the Ritz projection error.
  have hRle (v : W1p0 volume Ω 2) (vr : Wkp volume Ω 2 r)
      (hv : Wkp.value r vr = W1p.value (v : W1p volume Ω 2)) : ‖W1p0.valueL (R v - v)‖ₑ ≤
        ENNReal.ofReal (C' * h ^ r) * ENNReal.ofReal (Wkp.seminorm r r le_rfl vr) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hC' (pow_nonneg hh.1.le r)), ← ofReal_norm,
      W1p0.valueL_apply, Submodule.coe_sub]
    exact ENNReal.ofReal_le_ofReal <| (le_add_of_nonneg_right
      (mul_nonneg hh.1.le (norm_nonneg _))).trans
        (hC h hh r (one_le_two.trans hr) le_rfl v vr hv (R v) (hR v))
  have h0 : ‖W1p0.valueL (U 0 - R (u 0))‖ₑ ≤ ‖W1p0.valueL (U 0 - u 0)‖ₑ +
      ENNReal.ofReal (C' * h ^ r) * ENNReal.ofReal (Wkp.seminorm r r le_rfl (ur 0)) := by
    rw [← sub_sub_sub_cancel_right (U 0) (R (u 0)) (u 0), map_sub]
    exact eNorm_sub_le.trans (add_le_add_right (hRle _ _ (hur 0 self_mem_Ici)) _)
  have hI := (setLIntegral_mono' (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := n * k))
    fun s hs ↦ hRle _ _ (hurt s hs.1)).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  refine (crankNicolson_error_le hnd (fun v _ ↦ dirichletFormH1L0_self_nonneg (Ω := Ω) v) hk
    hu hu2 hu3 hw hw1 hw2 hU (fun s _ ↦ hR (u s)) (fun s _ ↦ hR _) n).trans ?_
  rw [mul_add, mul_add, ← add_assoc, ← add_assoc]
  gcongr
  exact hRle _ _ (hur _ (mul_nonneg n.cast_nonneg hk))

end TauCeti
