/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.IntervalDomain
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.PDE.DirichletProblem.Poincare
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

/-!
# The Dirichlet problem for `-u'' = 1` on the unit interval

On the interval `(0, 1)`, realized as the open subset `TauCeti.PDE.intervalDomain 0 1` of the
Euclidean line, this file solves the weak Dirichlet problem for `-u'' = 1` explicitly, first with
zero boundary values and then with the boundary values `u(0) = 0`, `u(1) = 1`. The weak form asks
for `u ∈ H¹(0, 1)` with `∫ u' v' = ∫ v` for every `v ∈ H¹₀(0, 1)`, and the boundary condition is
`u - g ∈ H¹₀(0, 1)` for a lifting `g ∈ H¹(0, 1)` of the boundary values, as in
`TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq`.

* **Zero boundary values.** The weak solutions in `H¹₀(0, 1)` are exactly the functions equal to
  `x (1 - x) / 2` (`mem_w1p0Submodule_and_forall_energyFormH1_eq_iff`).
* **Boundary values `0` and `1`.** The weak solutions whose endpoint values
  (`TauCeti.W1p.intervalTraceL`) are `(0, 1)` are exactly the functions equal to
  `x (1 - x) / 2 + x` (`intervalTraceL_eq_and_forall_energyFormH1_eq_iff`).
* **The lifting `g = x`.** The function `x` lies in `H¹(0, 1)`
  (`exists_value_ae_eq_coord`, the transfer of `TauCeti.W1p.intervalCoord`) and has these
  boundary values, so the boundary condition `u - x ∈ H¹₀(0, 1)` selects the same solution
  `x (1 - x) / 2 + x` (`sub_mem_w1p0Submodule_and_forall_energyFormH1_eq_iff`): the solution
  with boundary values `0, 1` is the solution with zero boundary values plus the lifting, and the
  difference of the solution and the lifting is the zero-boundary solution
  `x (1 - x) / 2 ∈ H¹₀(0, 1)`.
* **Perturbing the coefficient.** Replacing the coefficient `1` by a constant `1 + ε > 0`, the
  weak solutions of `-((1 + ε) u')' = 1` in `H¹₀(0, 1)` are exactly the functions equal to
  `x (1 - x) / (2 (1 + ε))` (`mem_w1p0Submodule_and_forall_energyFormH1_one_add_smul_eq_iff`).
  So the solution `u_ε` is `u / (1 + ε)`
  (`eq_inv_smul_of_forall_energyFormH1_one_add_smul_eq`), and it differs from the solution `u`
  for the coefficient `1` by `‖u_ε - u‖ = |ε| / (1 + ε) ‖u‖` in `H¹(0, 1)`
  (`norm_sub_eq_of_forall_energyFormH1_one_add_smul_eq`), where `u ≠ 0`
  (`ne_zero_of_mem_w1p0Submodule_and_forall_energyFormH1_eq`): a uniform change of order `ε` in
  the coefficient changes the solution by exactly order `ε` in `H¹`. This is the explicit
  instance of the Lipschitz dependence of the solution on the coefficients
  (`TauCeti.PDE.norm_sub_le_of_isWeakSolutionDirichlet`).

Uniqueness in each case is the coercive Dirichlet problem with boundary values, through the
Poincaré inequality on the bounded domain `(0, 1)`
(`TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded`). The explicit solutions are checked on
the real interval `(0, 1)` along the isometry `t ↦ t e₀` of `ℝ` onto the Euclidean line
(`TauCeti.PDE.intervalDomainEquivL`), where an integration by parts against the derivative
`k - t` of `k t - t² / 2` (`TauCeti.W1p.setIntegral_sub_intervalIntegral_mul_gradient_eq`) shows
`∫ v' (k - t) = ∫ v` for every `v ∈ H¹₀(0, 1)`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.2.1–§6.2.2 (boundary liftings and
  the Lax–Milgram solution of the Dirichlet problem).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §8.4
  (one-dimensional boundary value problems).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE

namespace TauCeti.Examples.DirichletProblemUnitInterval

/-- The explicit solution `k x - x² / 2` of `-u'' = 1` on the interval domain, with endpoint
values `(0, k - 1/2)`. -/
private theorem exists_solution (k : ℝ) :
    ∃ u : W1p volume (intervalDomain 0 1) 2,
      W1p.value u =ᵐ[volume.restrict (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
          (fun x => k * x 0 - x 0 ^ 2 / 2) ∧
        W1p.intervalTraceL zero_lt_one (intervalDomainEquivL 0 1 2 u) = (0, k - 1 / 2) ∧
        ∀ v ∈ w1p0Submodule volume (intervalDomain 0 1) 2,
          energyFormH1 (fun _ => 1) 0 0 u v = ∫ x in intervalDomain 0 1, W1p.value v x := by
  have hd : deriv (fun t : ℝ => k * t - t ^ 2 / 2) = fun t => k - t := funext fun t => by
    have h : HasDerivAt (fun t : ℝ => k * t - t ^ 2 / 2) (k * 1 - 2 * t ^ (2 - 1) / 2) t :=
      ((hasDerivAt_id' t).const_mul k).sub ((hasDerivAt_pow 2 t).div_const 2)
    rw [h.deriv]
    ring
  obtain ⟨w, -, hw, hg⟩ := W1p.exists_intervalRepresentativeL_eq_of_contDiff (p := 2) zero_lt_one
    (f := fun t : ℝ => k * t - t ^ 2 / 2) (by fun_prop)
  rw [hd] at hg
  refine ⟨(intervalDomainEquivL 0 1 2).symm w, ?_, ?_, fun v hv => ?_⟩
  · exact value_intervalDomainEquivL_symm_ae_comp hw
  · rw [ContinuousLinearEquiv.apply_symm_apply,
      W1p.intervalTraceL_eq_of_value_ae_eq zero_lt_one (by fun_prop) hw]
    norm_num
  · -- Integration by parts against the flux `k - t`; the boundary terms vanish on `H¹₀(0, 1)`.
    have h := W1p.setIntegral_sub_intervalIntegral_mul_gradient_eq zero_lt_one
      (f := fun _ => (1 : ℝ)) (integrableOn_const measure_Ioo_lt_top.ne) k
      (intervalDomainEquivL 0 1 2 v)
    rw [W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one
      (intervalDomainEquivL_mem_w1p0Submodule_iff.2 hv)] at h
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, Prod.fst_zero,
      Prod.snd_zero, mul_zero, one_mul, zero_add] at h
    rw [energyFormH1_one_zero_zero_eq_setIntegral_intervalDomainEquivL,
      ContinuousLinearEquiv.apply_symm_apply, setIntegral_value_intervalDomainEquivL, ← h]
    exact integral_congr_ae (hg.mono fun t ht => by simp only [ht]; ring)

/-- Two weak solutions of `-u'' = 1` on `(0, 1)` with the same boundary values are equal: the
energy form of `-Δ` is coercive on `H¹₀(0, 1)`. -/
private theorem eq_of_sub_mem_w1p0Submodule {u u' : W1p volume (intervalDomain 0 1) 2}
    (h : u - u' ∈ w1p0Submodule volume (intervalDomain 0 1) 2)
    (hu : ∀ v ∈ w1p0Submodule volume (intervalDomain 0 1) 2,
      energyFormH1 (fun _ => 1) 0 0 u v = ∫ x in intervalDomain 0 1, W1p.value v x)
    (hu' : ∀ v ∈ w1p0Submodule volume (intervalDomain 0 1) 2,
      energyFormH1 (fun _ => 1) 0 0 u' v = ∫ x in intervalDomain 0 1, W1p.value v x) :
    u = u' := by
  obtain ⟨hcoeff, hcoercive⟩ := exists_isCoercive_laplacian_of_isBounded (n := 0)
    (Omega := intervalDomain 0 1) isBounded_intervalDomain
  let ℓ : StrongDual ℝ (W1p0 volume (intervalDomain 0 1) 2) :=
    W1p.integralL.comp (w1p0Submodule volume (intervalDomain 0 1) 2).toSubmodule.subtypeL
  refine (existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff hcoercive u' ℓ).unique
    ⟨h, fun v => ?_⟩ ⟨by simp, fun v => ?_⟩
  · simpa [ℓ, W1p.integralL_apply] using hu v v.property
  · simpa [ℓ, W1p.integralL_apply] using hu' v v.property

/-- On the interval domain, equal endpoint values of the transfers to the real interval are the
boundary condition modulo `H¹₀(0, 1)`. -/
private theorem intervalTraceL_eq_iff_sub_mem {u u' : W1p volume (intervalDomain 0 1) 2} :
    W1p.intervalTraceL zero_lt_one (intervalDomainEquivL 0 1 2 u) =
        W1p.intervalTraceL zero_lt_one (intervalDomainEquivL 0 1 2 u') ↔
      u - u' ∈ w1p0Submodule volume (intervalDomain 0 1) 2 := by
  rw [W1p.intervalTraceL_eq_iff_sub_mem_w1p0Submodule (by norm_num) zero_lt_one, ← map_sub,
    intervalDomainEquivL_mem_w1p0Submodule_iff]

/-- **The Dirichlet problem `-u'' = 1`, `u(0) = u(1) = 0` on `(0, 1)`.** An element
`u ∈ H¹(0, 1)` of the interval domain is a weak solution, that is `u ∈ H¹₀(0, 1)` and
`∫ u' v' = ∫ v` for every `v ∈ H¹₀(0, 1)`, exactly when `u = x (1 - x) / 2`. -/
theorem mem_w1p0Submodule_and_forall_energyFormH1_eq_iff {u : W1p volume (intervalDomain 0 1) 2} :
    (u ∈ w1p0Submodule volume (intervalDomain 0 1) 2 ∧
      ∀ v ∈ w1p0Submodule volume (intervalDomain 0 1) 2,
        energyFormH1 (fun _ => 1) 0 0 u v = ∫ x in intervalDomain 0 1, W1p.value v x) ↔
      W1p.value u =ᵐ[volume.restrict (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => x 0 * (1 - x 0) / 2 := by
  obtain ⟨u₀, hval, htr, hsol⟩ := exists_solution (1 / 2)
  have hval' : W1p.value u₀ =ᵐ[volume.restrict
      (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x => x 0 * (1 - x 0) / 2 := hval.mono fun x hx => by rw [hx]; ring
  have hmem : u₀ ∈ w1p0Submodule volume (intervalDomain 0 1) 2 := by
    rw [← intervalDomainEquivL_mem_w1p0Submodule_iff,
      W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one, htr]
    norm_num
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have : u = u₀ := eq_of_sub_mem_w1p0Submodule
      (Submodule.sub_mem _ hu.1 hmem) hu.2 hsol
    exact this ▸ hval'
  · have : u = u₀ := W1p.ext_value (Lp.ext (hu.trans hval'.symm))
    exact this ▸ ⟨hmem, hsol⟩

/-- **The Dirichlet problem `-u'' = 1`, `u(0) = 0`, `u(1) = 1` on `(0, 1)`.** An element
`u ∈ H¹(0, 1)` of the interval domain has the endpoint values `(0, 1)` and satisfies
`∫ u' v' = ∫ v` for every `v ∈ H¹₀(0, 1)` exactly when `u = x (1 - x) / 2 + x`. -/
theorem intervalTraceL_eq_and_forall_energyFormH1_eq_iff {u : W1p volume (intervalDomain 0 1) 2} :
    (W1p.intervalTraceL zero_lt_one (intervalDomainEquivL 0 1 2 u) = (0, 1) ∧
      ∀ v ∈ w1p0Submodule volume (intervalDomain 0 1) 2,
        energyFormH1 (fun _ => 1) 0 0 u v = ∫ x in intervalDomain 0 1, W1p.value v x) ↔
      W1p.value u =ᵐ[volume.restrict (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => x 0 * (1 - x 0) / 2 + x 0 := by
  obtain ⟨u₁, hval, htr, hsol⟩ := exists_solution (3 / 2)
  have hval' : W1p.value u₁ =ᵐ[volume.restrict
      (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x => x 0 * (1 - x 0) / 2 + x 0 := hval.mono fun x hx => by rw [hx]; ring
  have htr' : W1p.intervalTraceL zero_lt_one (intervalDomainEquivL 0 1 2 u₁) = (0, 1) := by
    rw [htr]
    norm_num
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have : u = u₁ := eq_of_sub_mem_w1p0Submodule
      (intervalTraceL_eq_iff_sub_mem.1 (hu.1.trans htr'.symm)) hu.2 hsol
    exact this ▸ hval'
  · have : u = u₁ := W1p.ext_value (Lp.ext (hu.trans hval'.symm))
    exact this ▸ ⟨htr', hsol⟩

/-- **The lifting `x` of the boundary values `0, 1`.** The coordinate `x` lies in `H¹(0, 1)` of
the interval domain. -/
theorem exists_value_ae_eq_coord :
    ∃ g : W1p volume (intervalDomain 0 1) 2,
      W1p.value g =ᵐ[volume.restrict (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => x 0 :=
  ⟨(intervalDomainEquivL 0 1 2).symm (W1p.intervalCoord (p := 2)),
    value_intervalDomainEquivL_symm_ae_comp (W1p.value_intervalCoord (a := 0) (b := 1) (p := 2))⟩

/-- **The Dirichlet problem `-u'' = 1` on `(0, 1)` with the lifting `g = x`.** For any
`g ∈ H¹(0, 1)` equal to `x`, an element `u ∈ H¹(0, 1)` of the interval domain satisfies
`u - g ∈ H¹₀(0, 1)` and `∫ u' v' = ∫ v` for every `v ∈ H¹₀(0, 1)` exactly when
`u = x (1 - x) / 2 + x`: the solution with zero boundary values plus the lifting. -/
theorem sub_mem_w1p0Submodule_and_forall_energyFormH1_eq_iff
    {g u : W1p volume (intervalDomain 0 1) 2}
    (hg : W1p.value g =ᵐ[volume.restrict (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x => x 0) :
    (u - g ∈ w1p0Submodule volume (intervalDomain 0 1) 2 ∧
      ∀ v ∈ w1p0Submodule volume (intervalDomain 0 1) 2,
        energyFormH1 (fun _ => 1) 0 0 u v = ∫ x in intervalDomain 0 1, W1p.value v x) ↔
      W1p.value u =ᵐ[volume.restrict (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => x 0 * (1 - x 0) / 2 + x 0 := by
  have hgtr : W1p.intervalTraceL zero_lt_one (intervalDomainEquivL 0 1 2 g) = (0, 1) := by
    refine W1p.intervalTraceL_eq_of_value_ae_eq zero_lt_one (f := id) continuousOn_id ?_
    filter_upwards [value_intervalDomainEquivL_ae_comp hg] with t ht
    rw [ht, lineEquiv_apply_zero, id]
  rw [← intervalTraceL_eq_iff_sub_mem, hgtr]
  exact intervalTraceL_eq_and_forall_energyFormH1_eq_iff

/-! ### Perturbing the coefficient -/

/-- **The Dirichlet problem `-((1 + ε) u')' = 1`, `u(0) = u(1) = 0` on `(0, 1)`.** For a constant
coefficient `1 + ε > 0`, an element `u ∈ H¹(0, 1)` of the interval domain is a weak solution,
that is `u ∈ H¹₀(0, 1)` and `∫ (1 + ε) u' v' = ∫ v` for every `v ∈ H¹₀(0, 1)`, exactly when
`u = x (1 - x) / (2 (1 + ε))`. -/
theorem mem_w1p0Submodule_and_forall_energyFormH1_one_add_smul_eq_iff {ε : ℝ} (hε : 0 < 1 + ε)
    {u : W1p volume (intervalDomain 0 1) 2} :
    (u ∈ w1p0Submodule volume (intervalDomain 0 1) 2 ∧
      ∀ v ∈ w1p0Submodule volume (intervalDomain 0 1) 2,
        energyFormH1 (fun _ => (1 + ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 u v =
          ∫ x in intervalDomain 0 1, W1p.value v x) ↔
      W1p.value u =ᵐ[volume.restrict (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => x 0 * (1 - x 0) / (2 * (1 + ε)) := by
  -- The weak form of `-((1 + ε) u')' = 1` is that of `-u'' = 1` for `(1 + ε) u`.
  have hform (v : W1p volume (intervalDomain 0 1) 2) :
      energyFormH1 (fun _ => (1 + ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 u v =
        energyFormH1 (fun _ => 1) 0 0 ((1 + ε) • u) v := by
    have h := energyFormH1_smul_coefficients (mu := volume) (Omega := intervalDomain 0 1)
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 (1 + ε) u v
    rw [smul_zero, smul_zero] at h
    rw [energyFormH1_smul_left, ← h, ← Pi.smul_def]
  have hmem : (1 + ε) • u ∈ w1p0Submodule volume (intervalDomain 0 1) 2 ↔
      u ∈ w1p0Submodule volume (intervalDomain 0 1) 2 :=
    (w1p0Submodule volume (intervalDomain 0 1) 2).toSubmodule.smul_mem_iff hε.ne'
  simp_rw [hform, ← hmem]
  rw [mem_w1p0Submodule_and_forall_energyFormH1_eq_iff]
  constructor <;> intro h
  · filter_upwards [h, W1p.value_smul_ae (1 + ε) u] with x hx hs
    rw [hs, Pi.smul_apply, smul_eq_mul] at hx
    field_simp
    linarith
  · filter_upwards [h, W1p.value_smul_ae (1 + ε) u] with x hx hs
    rw [hs, Pi.smul_apply, smul_eq_mul, hx]
    field_simp

/-- A weak solution of `-u'' = 1` on `(0, 1)` with zero boundary values is not zero: its value
`x (1 - x) / 2` is positive on `(0, 1)`. -/
theorem ne_zero_of_mem_w1p0Submodule_and_forall_energyFormH1_eq
    {u : W1p volume (intervalDomain 0 1) 2}
    (hu : u ∈ w1p0Submodule volume (intervalDomain 0 1) 2 ∧
      ∀ v ∈ w1p0Submodule volume (intervalDomain 0 1) 2,
        energyFormH1 (fun _ => 1) 0 0 u v = ∫ x in intervalDomain 0 1, W1p.value v x) :
    u ≠ 0 := by
  rintro rfl
  have h : (fun x : EuclideanSpace ℝ (Fin 1) => x 0 * (1 - x 0) / 2) =ᵐ[volume.restrict
      (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))] 0 :=
    (mem_w1p0Submodule_and_forall_energyFormH1_eq_iff.1 hu).symm.trans
      (by rw [W1p.value_zero]; exact Lp.coeFn_zero _ _ _)
  have hint := integral_congr_ae h
  rw [Pi.zero_def, integral_zero, setIntegral_intervalDomain_eq_setIntegral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one] at hint
  simp only [lineEquiv_apply_zero] at hint
  refine hint.not_gt (intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun t : ℝ => t * (1 - t) / 2).intervalIntegrable 0 1)
    (fun t ht => ?_) zero_lt_one)
  have := mul_pos ht.1 (sub_pos.2 ht.2)
  positivity

/-- **Perturbing the coefficient `1` to `1 + ε` divides the solution by `1 + ε`.** Let `u` be
the weak solution of `-u'' = 1` on `(0, 1)` with zero boundary values and `u_ε` that of
`-((1 + ε) u')' = 1`, `1 + ε > 0`. Then `u_ε = u / (1 + ε)`. -/
theorem eq_inv_smul_of_forall_energyFormH1_one_add_smul_eq {ε : ℝ} (hε : 0 < 1 + ε)
    {u uε : W1p volume (intervalDomain 0 1) 2}
    (hu : u ∈ w1p0Submodule volume (intervalDomain 0 1) 2 ∧
      ∀ v ∈ w1p0Submodule volume (intervalDomain 0 1) 2,
        energyFormH1 (fun _ => 1) 0 0 u v = ∫ x in intervalDomain 0 1, W1p.value v x)
    (huε : uε ∈ w1p0Submodule volume (intervalDomain 0 1) 2 ∧
      ∀ v ∈ w1p0Submodule volume (intervalDomain 0 1) 2,
        energyFormH1 (fun _ => (1 + ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 uε v =
          ∫ x in intervalDomain 0 1, W1p.value v x) :
    uε = (1 + ε)⁻¹ • u := by
  have h₀ := mem_w1p0Submodule_and_forall_energyFormH1_eq_iff.1 hu
  have hε' := (mem_w1p0Submodule_and_forall_energyFormH1_one_add_smul_eq_iff hε).1 huε
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [hε', h₀, W1p.value_smul_ae (1 + ε)⁻¹ u] with x hx h0 hs
  rw [hx, hs, Pi.smul_apply, smul_eq_mul, h0]
  field_simp

/-- **Perturbing the coefficient `1` to `1 + ε` changes the solution by a term of order `ε`.**
Let `u` be the weak solution of `-u'' = 1` on `(0, 1)` with zero boundary values and `u_ε` that of
`-((1 + ε) u')' = 1`, `1 + ε > 0`. Then in `H¹(0, 1)`

`‖u_ε - u‖ = |ε| / (1 + ε) ‖u‖`,

where `u ≠ 0` (`ne_zero_of_mem_w1p0Submodule_and_forall_energyFormH1_eq`). -/
theorem norm_sub_eq_of_forall_energyFormH1_one_add_smul_eq {ε : ℝ} (hε : 0 < 1 + ε)
    {u uε : W1p volume (intervalDomain 0 1) 2}
    (hu : u ∈ w1p0Submodule volume (intervalDomain 0 1) 2 ∧
      ∀ v ∈ w1p0Submodule volume (intervalDomain 0 1) 2,
        energyFormH1 (fun _ => 1) 0 0 u v = ∫ x in intervalDomain 0 1, W1p.value v x)
    (huε : uε ∈ w1p0Submodule volume (intervalDomain 0 1) 2 ∧
      ∀ v ∈ w1p0Submodule volume (intervalDomain 0 1) 2,
        energyFormH1 (fun _ => (1 + ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 uε v =
          ∫ x in intervalDomain 0 1, W1p.value v x) :
    ‖uε - u‖ = |ε| / (1 + ε) * ‖u‖ := by
  have hc : -ε / (1 + ε) = (1 + ε)⁻¹ - 1 := by
    field_simp
    ring
  have hsub : uε - u = (-ε / (1 + ε)) • u := by
    rw [eq_inv_smul_of_forall_energyFormH1_one_add_smul_eq hε hu huε, hc]
    module
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hε]

end TauCeti.Examples.DirichletProblemUnitInterval
