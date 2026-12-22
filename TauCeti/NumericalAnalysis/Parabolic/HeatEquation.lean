/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.BackwardEuler
public import TauCeti.NumericalAnalysis.Parabolic.RitzError
public import TauCeti.NumericalAnalysis.Parabolic.SemidiscreteError

/-!
# Error estimates for Galerkin methods for the heat equation with smooth solutions

Let `Ω ⊆ ℝᵈ` be an open set on which the Dirichlet problem for the Laplacian has `H²` regularity,
and `S h ⊆ H¹₀(Ω)`, `0 < h < 1`, a family of finite-dimensional trial spaces of approximation order
`r ≥ 2` (`TauCeti.HasApproximationOrder`). Let `u` be a strong solution of the heat equation
`u' - Δu = f` with zero boundary values, with `u(t)` and `u'(t)` in `H^r(Ω)`. The spatially
semidiscrete solution `uh` in `S h` satisfies

`‖uh(t) - u(t)‖ ≤ ‖uh(0) - u(0)‖ + C h^r (|u(0)|_r + |u(t)|_r + ∫₀ᵗ |u'|_r)`,

and the backward Euler method with step `k` satisfies the same bound at `t = n k`, with the
additional term `k ∫₀^{nk} ‖u''‖`. The norms are those of `L²(Ω)`, `|·|_r` is the seminorm of the
derivatives of order `r`, and `C` does not depend on `h`, `k`, `u` or `f`.

These are the abstract bounds `TauCeti.semidiscrete_error_le` and `TauCeti.backwardEuler_error_le`
with the Ritz defects estimated by `TauCeti.exists_ritz_error_le`. They are stated in `ℝ≥0∞`, so
that no integrability of `|u'|_r` or `‖u''‖` is assumed.

## Main results

* `TauCeti.exists_continuousLinearMap_isRitzProjection_eNorm_sub_le`: Ritz projections onto `S h`
  exist, with `L²` error of order `h^r`.
* `TauCeti.exists_semidiscrete_error_le`: the order `h^r` of the semidiscrete method.
* `TauCeti.exists_backwardEuler_error_le`: the order `h^r + k` of the backward Euler method.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  Theorem 1.2, p. 8, with (1.25), p. 9, and Theorem 1.5, p. 15.
-/

public section

open MeasureTheory TopologicalSpace Set TauCeti.PDE
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Under `H²` regularity of the Dirichlet problem the Dirichlet form is nondegenerate on every
trial space. Regularity includes solvability for every right side, and the weak equation with right
side `v`, tested with `v`, reads `⟪∇z, ∇v⟫ = ‖v‖²`; so `∇v = 0` forces `v = 0`. -/
private theorem eq_zero_of_forall_dirichletFormH1L0_eq_zero {Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    {S : Submodule ℝ (W1p0 volume Ω 2)} :
    ∀ v ∈ S, (∀ χ ∈ S, dirichletFormH1L0 Ω v χ = 0) → v = 0 := by
  intro v hv h0
  have hgrad := h0 v hv
  obtain ⟨z, hz, -⟩ := hasAdjointH2Regularity_iff.1 hreg (W1p0.valueL v)
  have hzv := (isWeakSolutionDirichlet_iff_inner _ z).1 hz v
  simp only [Matrix.transpose_one, energyFormH1_one_zero_zero_eq_inner] at hzv
  rw [dirichletFormH1L0_self, sq_eq_zero_iff, norm_eq_zero] at hgrad
  rw [hgrad, inner_zero_right, W1p0.valueL_apply, eq_comm, inner_self_eq_zero] at hzv
  exact W1p0.valueL_injective (by rw [W1p0.valueL_apply, hzv, map_zero])

/-- **Ritz projections of order `h^r`.** Under `H²` regularity of the Dirichlet problem and
approximation order `r ≥ 2` there is `C'` such that, for `0 < h < 1` and `S h` finite-dimensional,
the Ritz projections onto `S h` form a continuous linear map `R` on `H¹₀(Ω)`, and
`‖R w - w‖ ≤ C' h^r |ws|_{H^r}` whenever the value of `w` is that of `ws ∈ H^r(Ω)`. -/
theorem exists_continuousLinearMap_isRitzProjection_eNorm_sub_le {r : ℕ} (hr : 2 ≤ r) {C Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω r C S) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h) →
      ∃ R : W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2,
        (∀ w, IsRitzProjection (dirichletFormH1L0 Ω) (S h) w (R w)) ∧
        ∀ (w : W1p0 volume Ω 2) (ws : Wkp volume Ω 2 r),
          Wkp.value r ws = W1p.value (w : W1p volume Ω 2) →
          ‖W1p0.valueL (R w - w)‖ₑ ≤
            ENNReal.ofReal (C' * h ^ r) * ENNReal.ofReal (Wkp.seminorm r r le_rfl ws) := by
  obtain ⟨C', hC', hC⟩ := exists_ritz_error_le hr hreg hS
  refine ⟨C', hC', fun h hh _ ↦ ?_⟩
  obtain ⟨R, hR⟩ := exists_continuousLinearMap_isRitzProjection (dirichletFormH1L0 Ω) (S h)
    (eq_zero_of_forall_dirichletFormH1L0_eq_zero hreg)
  refine ⟨R, hR, fun w ws hws ↦ ?_⟩
  rw [← ENNReal.ofReal_mul (mul_nonneg hC' (pow_nonneg hh.1.le r)), ← ofReal_norm,
    W1p0.valueL_apply, Submodule.coe_sub]
  exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right
    (mul_nonneg hh.1.le (norm_nonneg _))).trans
      (hC h hh r (one_le_two.trans hr) le_rfl w ws hws (R w) (hR w)))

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
problem and approximation order `r ≥ 2` there is `C'` such that, for `0 < h < 1`, every strong
solution `u` of the heat equation whose values `u(t)` and derivatives `u'(t)` lie in `H^r(Ω)`
(through `ur t` and `urt t`), and every semidiscrete solution `uh` in `S h` with the same forcing,
`‖uh(t) - u(t)‖ ≤ ‖uh(0) - u(0)‖ + C' h^r (|u(0)|_r + |u(t)|_r + ∫₀ᵗ |u'|_r)` for `t ≥ 0`.
Thomée, Theorem 1.2. -/
theorem exists_semidiscrete_error_le {r : ℕ} (hr : 2 ≤ r) {C Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω r C S)
    (hfin : ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ h ∈ Ioo (0 : ℝ) 1,
      ∀ (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u uh : ℝ → W1p0 volume Ω 2) (ur urt : ℝ → Wkp volume Ω 2 r),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) f (Ici 0) u →
      IsSemidiscreteSolution W1p0.valueL (dirichletFormH1L0 Ω) (S h) f uh →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value r (ur t) = W1p.value (u t : W1p volume Ω 2)) →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value r (urt t) =
        W1p.value ((derivWithin u (Ici 0) t : W1p0 volume Ω 2) : W1p volume Ω 2)) →
      ∀ t ∈ Ici (0 : ℝ), ‖W1p0.valueL (uh t - u t)‖ₑ ≤ ‖W1p0.valueL (uh 0 - u 0)‖ₑ +
        ENNReal.ofReal (C' * h ^ r) * (ENNReal.ofReal (Wkp.seminorm r r le_rfl (ur 0)) +
          ENNReal.ofReal (Wkp.seminorm r r le_rfl (ur t)) +
          ∫⁻ s in Icc 0 t, ENNReal.ofReal (Wkp.seminorm r r le_rfl (urt s))) := by
  obtain ⟨C', hC', hC⟩ := exists_continuousLinearMap_isRitzProjection_eNorm_sub_le hr hreg hS
  refine ⟨C', hC', fun h hh f u uh ur urt hu huh hur hurt t ht ↦ ?_⟩
  have := hfin h hh
  obtain ⟨R, hR, hRle⟩ := hC h hh this
  have hnd : ∀ v ∈ S h, (∀ χ ∈ S h, dirichletFormH1L0 Ω v χ = 0) → v = 0 :=
    eq_zero_of_forall_dirichletFormH1L0_eq_zero hreg
  have hnn : ∀ v ∈ S h, 0 ≤ dirichletFormH1L0 Ω v v := fun v _ ↦ dirichletFormH1L0_self_nonneg v
  have key := semidiscrete_error_le hnd hnn hu huh (Ru := fun s ↦ R (u s))
    (Rdu := fun s ↦ R (derivWithin u (Ici 0) s)) (fun s _ ↦ hR (u s)) (fun s _ ↦ hR _) ht
  exact key.trans (eNorm_add_eNorm_add_lintegral_le W1p0.valueL R ENNReal.ofReal_ne_top ht
    (fun s hs ↦ hRle _ _ (hur s hs)) fun s hs ↦ hRle _ _ (hurt s hs))

/-- **Backward Euler Galerkin method for the heat equation.** Under `H²` regularity of the Dirichlet
problem and approximation order `r ≥ 2` there is `C'` such that, for `0 < h < 1` and every step
`k ≥ 0`, every strong solution `u` of the heat equation whose values `u(t)` and derivatives `u'(t)`
lie in `H^r(Ω)` (through `ur t` and `urt t`) and whose second time derivative in `L²(Ω)` is `u2`,
and every solution `U` of the backward Euler method in `S h` with the same forcing, `‖U n - u(nk)‖`
is at most `‖U 0 - u(0)‖ + C' h^r (|u(0)|_r + |u(nk)|_r + ∫₀^{nk} |u'|_r) + k ∫₀^{nk} ‖u2‖`.
Thomée, Theorem 1.5. -/
theorem exists_backwardEuler_error_le {r : ℕ} (hr : 2 ≤ r) {C Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω r C S)
    (hfin : ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ h ∈ Ioo (0 : ℝ) 1, ∀ k : ℝ, 0 ≤ k →
      ∀ (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u : ℝ → W1p0 volume Ω 2) (U : ℕ → W1p0 volume Ω 2)
        (u2 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (ur urt : ℝ → Wkp volume Ω 2 r),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) f (Ici 0) u →
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ W1p0.valueL (derivWithin u (Ici 0) s)) (u2 t) (Ici 0) t) →
      IsThetaSchemeSolution W1p0.valueL (dirichletFormH1L0 Ω) (S h) 1 k
        (fun n ↦ f ((n + 1) * k)) U →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value r (ur t) = W1p.value (u t : W1p volume Ω 2)) →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value r (urt t) =
        W1p.value ((derivWithin u (Ici 0) t : W1p0 volume Ω 2) : W1p volume Ω 2)) →
      ∀ n : ℕ, ‖W1p0.valueL (U n - u (n * k))‖ₑ ≤ ‖W1p0.valueL (U 0 - u 0)‖ₑ +
        ENNReal.ofReal (C' * h ^ r) * (ENNReal.ofReal (Wkp.seminorm r r le_rfl (ur 0)) +
          ENNReal.ofReal (Wkp.seminorm r r le_rfl (ur (n * k))) +
          ∫⁻ s in Icc 0 (n * k), ENNReal.ofReal (Wkp.seminorm r r le_rfl (urt s))) +
        ENNReal.ofReal k * ∫⁻ s in Icc 0 (n * k), ‖u2 s‖ₑ := by
  obtain ⟨C', hC', hC⟩ := exists_continuousLinearMap_isRitzProjection_eNorm_sub_le hr hreg hS
  refine ⟨C', hC', fun h hh k hk f u U u2 ur urt hu hu2 hU hur hurt n ↦ ?_⟩
  have := hfin h hh
  obtain ⟨R, hR, hRle⟩ := hC h hh this
  have hnd : ∀ v ∈ S h, (∀ χ ∈ S h, dirichletFormH1L0 Ω v χ = 0) → v = 0 :=
    eq_zero_of_forall_dirichletFormH1L0_eq_zero hreg
  have hnn : ∀ v ∈ S h, 0 ≤ dirichletFormH1L0 Ω v v := fun v _ ↦ dirichletFormH1L0_self_nonneg v
  have key := backwardEuler_error_le hnd hnn hk hu hu2 hU (Ru := fun s ↦ R (u s))
    (Rdu := fun s ↦ R (derivWithin u (Ici 0) s)) (fun s _ ↦ hR (u s)) (fun s _ ↦ hR _) n
  exact key.trans (add_le_add_left (eNorm_add_eNorm_add_lintegral_le W1p0.valueL R
    ENNReal.ofReal_ne_top (mul_nonneg n.cast_nonneg hk) (fun s hs ↦ hRle _ _ (hur s hs))
    fun s hs ↦ hRle _ _ (hurt s hs)) _)

end TauCeti
