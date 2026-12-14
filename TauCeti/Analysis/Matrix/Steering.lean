/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.LinearAlgebra.Matrix.Control.Reachable
public import TauCeti.Topology.Algebra.Module.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.ODE.Inhomogeneous
import TauCeti.Analysis.ODE.VariationOfConstants
import TauCeti.Analysis.SpecialFunctions.Exponential.Vanishing

/-!
# Steering a continuous-time linear system

The linear map `Matrix.steeringMap A B T` sends a continuous input to the state at time `T`
of the solution of `x' = A x + B u` starting at zero. For every `T ≠ 0` its range is the span
of the columns of `A ^ k * B` over all `k`. This includes negative times since the input and
solution are defined on the whole real line.

We compare annihilators. If a functional vanishes on all endpoints, test it on an input
in a fixed direction scaled by the functional's own response to that direction. This gives
the integral of the response squared, so the response vanishes on the open interval.
Vanishing of the exponential under a continuous linear map then gives vanishing on every
power. Conversely, vanishing on all powers kills the integrand for every continuous input.

## Main results

* `Matrix.range_steeringMap`: the range equals the algebraic reachable subspace.
* `Matrix.exists_steer_iff`: an individual target is reachable if and only if its difference
  from the free response belongs to this subspace.
* `Matrix.isControllable_iff_forall_exists_steer`: controllability is equivalent to the
  existence of continuous controls joining every pair of states.

## References

* E. D. Sontag, *Mathematical Control Theory*, second edition, Theorems 3 (p. 89) and 5
  (p. 109) for positive time. Here the controls are continuous on the whole real line.
-/

public section

open NormedSpace MeasureTheory Set

namespace Matrix

variable {n m : Type*} [Fintype n] [Fintype m]
  (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ)

private theorem continuous_steeringIntegrand (u : C(ℝ, m → ℝ)) :
    Continuous fun s : ℝ ↦ exp ((T - s) • A.mulVecCLM) (B *ᵥ u s) :=
  ((differentiable_exp_smul_const ℝ A.mulVecCLM).continuous.comp
    (continuous_const.sub continuous_id)).clm_apply (continuous_const.matrix_mulVec u.continuous)

/-- The state at time `T` reached from zero by a continuous input. -/
noncomputable def steeringMap : C(ℝ, m → ℝ) →ₗ[ℝ] (n → ℝ) where
  toFun u := ∫ s in (0 : ℝ)..T, exp ((T - s) • A.mulVecCLM) (B *ᵥ u s)
  map_add' u v := by
    simp only [_root_.add_apply, mulVec_add, map_add]
    exact intervalIntegral.integral_add
      ((continuous_steeringIntegrand A B T u).intervalIntegrable _ _)
      ((continuous_steeringIntegrand A B T v).intervalIntegrable _ _)
  map_smul' c u := by
    simp only [_root_.smul_apply, mulVec_smul, map_smul, RingHom.id_apply,
      intervalIntegral.integral_smul]

/-- Variation-of-constants integral for the response to a continuous input. -/
theorem steeringMap_apply (u : C(ℝ, m → ℝ)) :
    steeringMap A B T u = ∫ s in (0 : ℝ)..T, exp ((T - s) • A.mulVecCLM) (B *ᵥ u s) :=
  (rfl)

/-- Variation of constants separates the free response from the state reached from zero. -/
theorem eq_exp_add_steeringMap {x : ℝ → n → ℝ} (u : C(ℝ, m → ℝ))
    (hx : ∀ s, HasDerivAt x (A *ᵥ x s + B *ᵥ u s) s) :
    x T = exp (T • A.mulVecCLM) (x 0) + steeringMap A B T u := by
  have hf : Continuous fun s ↦ B *ᵥ u s := continuous_const.matrix_mulVec u.continuous
  have hc : Continuous x := continuous_iff_continuousAt.2 fun s ↦ (hx s).continuousAt
  have hd : Continuous fun s ↦ A *ᵥ x s + B *ᵥ u s :=
    (continuous_const.matrix_mulVec hc).add hf
  have hpic (r : ℝ) : x r = x 0 + ∫ s in (0 : ℝ)..r, A *ᵥ x s + B *ᵥ u s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx s)
      (hd.intervalIntegrable 0 r), add_sub_cancel]
  have hsol := TauCeti.eq_propagator_apply_add_integral
    (P := fun _ ↦ A.mulVecCLM) (F := fun s ↦ B *ᵥ u s)
    (a := min 0 T) (b := max 0 T) (t₀ := 0) (t := T)
    continuous_const.integrableOn_Icc hf.integrableOn_Icc
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    hc.continuousOn (fun r _ ↦ by simpa only [mulVecCLM_apply] using hpic r)
  simpa only [steeringMap_apply, TauCeti.propagator_const, RCLike.ofReal_real_eq_id,
    id_eq, sub_zero] using hsol

/-- Test the steering map against a control in a single direction `v`, scaled by its own
scalar response. The resulting integral is a square. -/
private theorem forall_exp_mulVec_eq_zero_of_mem_dualAnnihilator
    {φ : Module.Dual ℝ (n → ℝ)} (hφ : φ ∈ (LinearMap.range (steeringMap A B T)).dualAnnihilator)
    (v : m → ℝ) : ∀ s ∈ uIoo 0 T, φ (exp (s • A.mulVecCLM) (B *ᵥ v)) = 0 := by
  let L := φ.toContinuousLinearMap
  let f : ℝ → ℝ := fun s ↦ L (exp (s • A.mulVecCLM) (B *ᵥ v))
  have hf : Continuous f :=
    L.continuous.comp ((differentiable_exp_smul_const ℝ A.mulVecCLM).continuous.clm_apply
      continuous_const)
  let u : C(ℝ, m → ℝ) := ⟨fun s ↦ f (T - s) • v,
    (hf.comp (continuous_const.sub continuous_id)).smul continuous_const⟩
  have h : L (steeringMap A B T u) = 0 :=
    ((LinearMap.range _).mem_dualAnnihilator φ).mp hφ _ ⟨u, rfl⟩
  rw [steeringMap_apply, ← L.intervalIntegral_comp_comm
    ((continuous_steeringIntegrand A B T u).intervalIntegrable _ _)] at h
  have hz : ∫ s in (0 : ℝ)..T, f (T - s) ^ 2 = 0 := by
    simpa only [u, ContinuousMap.coe_mk, mulVec_smul, map_smul, smul_eq_mul, f, sq] using h
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := T) (fun s ↦ f s ^ 2) T
  rw [sub_self, sub_zero] at he
  have hc : Continuous fun s ↦ f s ^ 2 := hf.pow 2
  have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun s ↦ sq_nonneg (f s)) (hc.intervalIntegrable _ _)).mp (he.symm.trans hz)
  rw [← uIoc_eq_union] at hae
  have hi : (fun s ↦ f s ^ 2) =ᵐ[volume.restrict (uIoo 0 T)] 0 :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae
  intro s hs
  exact sq_eq_zero_iff.mp
    (Measure.eqOn_open_of_ae_eq hi isOpen_Ioo hc.continuousOn continuousOn_const hs)

variable [DecidableEq n] {T}

/-- At any nonzero time, the states reachable from zero by continuous controls form
exactly the algebraic reachable subspace. -/
theorem range_steeringMap (hT : T ≠ 0) :
    LinearMap.range (steeringMap A B T) = reachableSubspace A B := by
  apply Subspace.dualAnnihilator_inj.mp
  ext φ
  let L := φ.toContinuousLinearMap
  let ℓ (v : m → ℝ) := L.comp (ContinuousLinearMap.apply ℝ (n → ℝ) (B *ᵥ v))
  have hℓ (v : m → ℝ) (k : ℕ) : ℓ v (A.mulVecCLM ^ k) = φ ((A ^ k * B) *ᵥ v) := by
    have hpow : A.mulVecCLM ^ k = (A ^ k).mulVecCLM := by
      apply ContinuousLinearMap.coe_injective
      rw [ContinuousLinearMap.toLinearMap_pow, toLinearMap_mulVecCLM,
        toLinearMap_mulVecCLM, mulVecLin_pow]
    rw [hpow, ← mulVec_mulVec]
    simp [ℓ, L]
  constructor
  · intro hφ
    have h0 : (0 : ℝ) ∈ closure (uIoo 0 T) := by
      rw [closure_uIoo hT.symm]
      exact left_mem_uIcc
    have hsub : reachableSubspace A B ≤ LinearMap.ker φ := by
      rw [reachableSubspace_def]
      refine iSup_le fun k y hy ↦ ?_
      obtain ⟨v, rfl⟩ := hy
      have hz := forall_exp_mulVec_eq_zero_of_mem_dualAnnihilator A B T hφ v
      exact (hℓ v k).symm.trans
        (((ℓ v).forall_map_exp_smul_eq_zero_iff (a := A.mulVecCLM) isOpen_Ioo h0).mp hz k)
    exact ((reachableSubspace A B).mem_dualAnnihilator φ).mpr fun y hy ↦ hsub hy
  · intro hφ
    rw [Submodule.mem_dualAnnihilator] at hφ ⊢
    rintro _ ⟨u, rfl⟩
    suffices h : L (steeringMap A B T u) = 0 from h
    rw [steeringMap_apply, ← L.intervalIntegral_comp_comm
      ((continuous_steeringIntegrand A B T u).intervalIntegrable _ _)]
    have hz (s : ℝ) : L (exp ((T - s) • A.mulVecCLM) (B *ᵥ u s)) = 0 := by
      refine (ℓ (u s)).map_exp_smul_eq_zero (a := A.mulVecCLM) (fun k ↦ ?_) _
      rw [hℓ]
      exact hφ _ (pow_mul_mulVec_mem_reachableSubspace _ _)
    simp only [hz, intervalIntegral.integral_zero]

/-- A continuous input steers `x₀` to `x₁` in nonzero time precisely when the desired
change from the free response belongs to the reachable subspace. -/
theorem exists_steer_iff (hT : T ≠ 0) (x₀ x₁ : n → ℝ) :
    (∃ u : ℝ → m → ℝ, Continuous u ∧ ∃ x : ℝ → n → ℝ,
      x 0 = x₀ ∧ (∀ s, HasDerivAt x (A *ᵥ x s + B *ᵥ u s) s) ∧ x T = x₁) ↔
      x₁ - exp (T • A.mulVecCLM) x₀ ∈ reachableSubspace A B := by
  rw [← range_steeringMap A B hT]
  constructor
  · rintro ⟨u, hu, x, rfl, hx, rfl⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    rw [eq_exp_add_steeringMap A B T ⟨u, hu⟩ hx, add_sub_cancel_left]
  · rintro ⟨u, hu⟩
    have hf : Continuous fun s ↦ B *ᵥ u s := continuous_const.matrix_mulVec u.continuous
    obtain ⟨x, hx0, hx⟩ := (A.mulVecCLM.existsUnique_hasDerivAt_add hf x₀ 0).exists
    simp only [mulVecCLM_apply] at hx
    refine ⟨u, u.continuous, x, hx0, hx, ?_⟩
    rw [eq_exp_add_steeringMap A B T u hx, hx0, hu, add_sub_cancel]

/-- **Continuous-time controllability.** At any nonzero time, every pair of states can be
joined by a solution with a continuous input if and only if the pair is controllable. -/
theorem isControllable_iff_forall_exists_steer (hT : T ≠ 0) :
    IsControllable A B ↔
      ∀ x₀ x₁ : n → ℝ, ∃ u : ℝ → m → ℝ, Continuous u ∧ ∃ x : ℝ → n → ℝ,
        x 0 = x₀ ∧ (∀ s, HasDerivAt x (A *ᵥ x s + B *ᵥ u s) s) ∧ x T = x₁ := by
  simp_rw [exists_steer_iff A B hT]
  rw [isControllable_iff, Submodule.eq_top_iff']
  exact ⟨fun h _ _ ↦ h _, fun h x ↦ by simpa using h 0 x⟩

end Matrix
