/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.BackwardEuler
public import TauCeti.NumericalAnalysis.Parabolic.RitzError
public import TauCeti.NumericalAnalysis.Parabolic.Semidiscrete.Error

/-!
# Error estimates for Galerkin methods for the heat equation with smooth solutions

Let `Ω ⊆ ℝᵈ` be an open set on which the Dirichlet problem for the Laplacian has `H²` regularity,
and `S h ⊆ H¹₀(Ω)`, `0 < h < 1`, a family of trial spaces of approximation order `r ≥ 2`
(`TauCeti.HasApproximationOrder`). Let `u` be a strong solution of the heat equation
`u' - Δu = f` with zero boundary values, with `u(t)` and `u'(t)` in `H^s(Ω)` for some `1 ≤ s ≤ r`.
At every `h` for which `S h` is finite-dimensional, the spatially semidiscrete solution `uh` in
`S h` satisfies

`‖uh(t) - u(t)‖ ≤ ‖uh(0) - u(0)‖ + C h^s (|u(0)|_s + |u(t)|_s + ∫₀ᵗ |u'|_s)`,

and the backward Euler method with step `k` satisfies the same bound at `t = n k`, with the
additional term `k ∫₀^{nk} ‖u''‖`. The norms are those of `L²(Ω)`, `|·|_s` is the seminorm of the
derivatives of order `s`, and `C` does not depend on `h`, `k`, `s`, `u` or `f`, and depends on
`S` only through `r` and the constant of the approximation order.

These are the abstract bounds `TauCeti.semidiscrete_error_le` and `TauCeti.backwardEuler_error_le`
with the Ritz defects estimated by
`TauCeti.exists_continuousLinearMap_isRitzProjection_eNorm_sub_le`. They are stated in `ℝ≥0∞`, so
that no integrability of `|u'|_s` or `‖u''‖` is assumed.

## Main results

* `TauCeti.exists_semidiscrete_error_le`: the order `h^s` of the semidiscrete method.
* `TauCeti.exists_backwardEuler_error_le`: the order `h^s + k` of the backward Euler method.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  Theorem 1.2, p. 8, with (1.25), p. 9, and Theorem 1.5, p. 15.
-/

public section

open MeasureTheory TopologicalSpace Set TauCeti.PDE
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The terms of the abstract error bounds that involve a projection `R`, for a curve `u` with
derivative `u'` and an approximation `x` of `u 0`, are at most the initial error and
`c (g 0 + g t + ∫₀ᵗ g')`, if the defects `R (u s) - u s` and `R (u' s) - u' s` are bounded by
`c * g s` and `c * g' s`. -/
private theorem eNorm_add_eNorm_add_lintegral_le {V H : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup H] [NormedSpace ℝ H] (ι : V →L[ℝ] H) (R : V → V)
    {x : V} {u u' : ℝ → V} {c : ℝ≥0∞} {g g' : ℝ → ℝ≥0∞} {t : ℝ} (hc : c ≠ ∞) (ht : 0 ≤ t)
    (hu : ∀ s ∈ Ici (0 : ℝ), ‖ι (R (u s) - u s)‖ₑ ≤ c * g s)
    (hu' : ∀ s ∈ Ici (0 : ℝ), ‖ι (R (u' s) - u' s)‖ₑ ≤ c * g' s) :
    ‖ι (x - R (u 0))‖ₑ + ‖ι (R (u t) - u t)‖ₑ + ∫⁻ s in Icc 0 t, ‖ι (R (u' s) - u' s)‖ₑ ≤
      ‖ι (x - u 0)‖ₑ + c * (g 0 + g t + ∫⁻ s in Icc 0 t, g' s) := by
  have hx : ‖ι (x - R (u 0))‖ₑ ≤ ‖ι (x - u 0)‖ₑ + c * g 0 := by
    rw [← sub_sub_sub_cancel_right x (R (u 0)) (u 0), map_sub]
    exact eNorm_sub_le.trans (add_le_add_right (hu 0 self_mem_Ici) _)
  have hI : ∫⁻ s in Icc 0 t, ‖ι (R (u' s) - u' s)‖ₑ ≤ c * ∫⁻ s in Icc 0 t, g' s := by
    rw [← lintegral_const_mul' _ _ hc]
    exact setLIntegral_mono' measurableSet_Icc fun s hs ↦ hu' s hs.1
  calc _ ≤ ‖ι (x - u 0)‖ₑ + c * g 0 + c * g t + c * ∫⁻ s in Icc 0 t, g' s :=
        add_le_add (add_le_add hx (hu t ht)) hI
    _ = _ := by ring

/-- **Semidiscrete Galerkin method for the heat equation.** Under `H²` regularity of the Dirichlet
problem and approximation order `r ≥ 2` with constant `C` there is `C'`, the same for all such
families `S`, such that, for `1 ≤ s ≤ r` and `0 < h < 1` with `S h` finite-dimensional, every strong
solution `u` of the heat equation whose values `u(t)` and derivatives `u'(t)` lie in `H^s(Ω)`
(through `us t` and `ust t`), and every semidiscrete solution `uh` in `S h` with the same forcing
satisfy `‖uh(t) - u(t)‖ ≤ ‖uh(0) - u(0)‖ + C' h^s (|u(0)|_s + |u(t)|_s + ∫₀ᵗ |u'|_s)` for `t ≥ 0`.
Thomée, Theorem 1.2, is the case `s = r`. -/
theorem exists_semidiscrete_error_le {r : ℕ} (hr : 2 ≤ r) (C : ℝ) {Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ S : ℝ → Submodule ℝ (W1p0 volume Ω 2), HasApproximationOrder Ω r C S →
      ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h) → ∀ s, 1 ≤ s → s ≤ r →
      ∀ (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u uh : ℝ → W1p0 volume Ω 2) (us ust : ℝ → Wkp volume Ω 2 s),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) f (Ici 0) u →
      IsSemidiscreteSolution W1p0.valueL (dirichletFormH1L0 Ω) (S h) f uh →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value s (us t) = W1p.value (u t : W1p volume Ω 2)) →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value s (ust t) =
        W1p.value ((derivWithin u (Ici 0) t : W1p0 volume Ω 2) : W1p volume Ω 2)) →
      ∀ t ∈ Ici (0 : ℝ), ‖W1p0.valueL (uh t - u t)‖ₑ ≤ ‖W1p0.valueL (uh 0 - u 0)‖ₑ +
        ENNReal.ofReal (C' * h ^ s) * (ENNReal.ofReal (Wkp.seminorm s s le_rfl (us 0)) +
          ENNReal.ofReal (Wkp.seminorm s s le_rfl (us t)) +
          ∫⁻ τ in Icc 0 t, ENNReal.ofReal (Wkp.seminorm s s le_rfl (ust τ))) := by
  obtain ⟨C', hC', hC⟩ := exists_continuousLinearMap_isRitzProjection_eNorm_sub_le hr C hreg
  refine ⟨C', hC', fun S hS h hh hfin s hs1 hsr f u uh us ust hu huh hus hust t ht ↦ ?_⟩
  obtain ⟨R, hR, hRs⟩ := hC S hS h hh hfin
  have hRle := hRs s hs1 hsr
  have hnd : ∀ v ∈ S h, (∀ χ ∈ S h, dirichletFormH1L0 Ω v χ = 0) → v = 0 :=
    fun v hv h0 ↦ (dirichletFormH1L0_self_eq_zero_iff_of_hasAdjointH2Regularity hreg v).1 (h0 v hv)
  have hnn : ∀ v ∈ S h, 0 ≤ dirichletFormH1L0 Ω v v := fun v _ ↦ dirichletFormH1L0_self_nonneg v
  have key := semidiscrete_error_le hnd hnn hu huh (Ru := fun τ ↦ R (u τ))
    (Rdu := fun τ ↦ R (derivWithin u (Ici 0) τ)) (fun τ _ ↦ hR (u τ)) (fun τ _ ↦ hR _) ht
  exact key.trans (eNorm_add_eNorm_add_lintegral_le W1p0.valueL R ENNReal.ofReal_ne_top ht
    (fun τ hτ ↦ hRle _ _ (hus τ hτ)) fun τ hτ ↦ hRle _ _ (hust τ hτ))

/-- **Backward Euler Galerkin method for the heat equation.** Under `H²` regularity of the Dirichlet
problem and approximation order `r ≥ 2` with constant `C` there is `C'`, the same for all such
families `S`, such that the following holds for `1 ≤ s ≤ r`, `0 < h < 1` with `S h`
finite-dimensional, and every step `k ≥ 0`. For every strong solution `u` of the heat equation whose
values `u(t)` and derivatives `u'(t)` lie in `H^s(Ω)` (through `us t` and `ust t`) and whose second
time derivative in `L²(Ω)` is `u2`, and every solution `U` of the backward Euler method in `S h`
with the same forcing, `‖U n - u(nk)‖` is at most
`‖U 0 - u(0)‖ + C' h^s (|u(0)|_s + |u(nk)|_s + ∫₀^{nk} |u'|_s) + k ∫₀^{nk} ‖u2‖`.
Thomée, Theorem 1.5, is the case `s = r`. -/
theorem exists_backwardEuler_error_le {r : ℕ} (hr : 2 ≤ r) (C : ℝ) {Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ S : ℝ → Submodule ℝ (W1p0 volume Ω 2), HasApproximationOrder Ω r C S →
      ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h) →
      ∀ s, 1 ≤ s → s ≤ r → ∀ k : ℝ, 0 ≤ k →
      ∀ (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u : ℝ → W1p0 volume Ω 2) (U : ℕ → W1p0 volume Ω 2)
        (u2 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (us ust : ℝ → Wkp volume Ω 2 s),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) f (Ici 0) u →
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ W1p0.valueL (derivWithin u (Ici 0) τ)) (u2 t) (Ici 0) t) →
      IsThetaSchemeSolution W1p0.valueL (dirichletFormH1L0 Ω) (S h) 1 k
        (fun n ↦ f ((n + 1) * k)) U →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value s (us t) = W1p.value (u t : W1p volume Ω 2)) →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value s (ust t) =
        W1p.value ((derivWithin u (Ici 0) t : W1p0 volume Ω 2) : W1p volume Ω 2)) →
      ∀ n : ℕ, ‖W1p0.valueL (U n - u (n * k))‖ₑ ≤ ‖W1p0.valueL (U 0 - u 0)‖ₑ +
        ENNReal.ofReal (C' * h ^ s) * (ENNReal.ofReal (Wkp.seminorm s s le_rfl (us 0)) +
          ENNReal.ofReal (Wkp.seminorm s s le_rfl (us (n * k))) +
          ∫⁻ τ in Icc 0 (n * k), ENNReal.ofReal (Wkp.seminorm s s le_rfl (ust τ))) +
        ENNReal.ofReal k * ∫⁻ τ in Icc 0 (n * k), ‖u2 τ‖ₑ := by
  obtain ⟨C', hC', hC⟩ := exists_continuousLinearMap_isRitzProjection_eNorm_sub_le hr C hreg
  refine ⟨C', hC', fun S hS h hh hfin s hs1 hsr k hk f u U u2 us ust hu hu2 hU hus
    hust n ↦ ?_⟩
  obtain ⟨R, hR, hRs⟩ := hC S hS h hh hfin
  have hRle := hRs s hs1 hsr
  have hnd : ∀ v ∈ S h, (∀ χ ∈ S h, dirichletFormH1L0 Ω v χ = 0) → v = 0 :=
    fun v hv h0 ↦ (dirichletFormH1L0_self_eq_zero_iff_of_hasAdjointH2Regularity hreg v).1 (h0 v hv)
  have hnn : ∀ v ∈ S h, 0 ≤ dirichletFormH1L0 Ω v v := fun v _ ↦ dirichletFormH1L0_self_nonneg v
  have key := backwardEuler_error_le hnd hnn hk hu hu2 hU (Ru := fun τ ↦ R (u τ))
    (Rdu := fun τ ↦ R (derivWithin u (Ici 0) τ)) (fun τ _ ↦ hR (u τ)) (fun τ _ ↦ hR _) n
  exact key.trans (add_le_add_left (eNorm_add_eNorm_add_lintegral_le W1p0.valueL R
    ENNReal.ofReal_ne_top (mul_nonneg n.cast_nonneg hk) (fun τ hτ ↦ hRle _ _ (hus τ hτ))
    fun τ hτ ↦ hRle _ _ (hust τ hτ)) _)

end TauCeti
