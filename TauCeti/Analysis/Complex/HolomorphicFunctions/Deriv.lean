/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Jet
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Differentiation of holomorphic functions in the compact-open topology

For an open set `U ⊆ ℂ`, complex differentiation is a continuous linear endomorphism
`HolomorphicFunctions.derivCLM U` of the algebra `holomorphicFunctions U`, which carries the
topology of locally uniform convergence. It satisfies the Leibniz and chain rules and commutes
with restriction to a smaller open set, and its powers are the iterated derivatives. Consequently
the finite jets at a point of `U` are continuous.

The compact-open topology is essential here. On the unit disc the functions `z ^ n / n` converge
to zero uniformly, while their derivatives `z ^ (n - 1)` converge to zero only locally uniformly
(`HolomorphicFunctions.not_tendstoUniformlyOn_deriv_pow_div`).

## Main definitions

* `TauCeti.HolomorphicFunctions.derivCLM`: differentiation as a continuous linear endomorphism.

## Main results

* `TauCeti.HolomorphicFunctions.derivCLM_eq_iff`: `derivCLM U f = g` exactly when `g` is the
  derivative of `f` at every point of `U`.
* `TauCeti.HolomorphicFunctions.derivCLM_mul` and `TauCeti.HolomorphicFunctions.derivCLM_comp`:
  the Leibniz and chain rules.
* `TauCeti.HolomorphicFunctions.derivCLM_pow_apply`: powers of `derivCLM` are iterated derivatives.
* `TauCeti.HolomorphicFunctions.continuous_jet`: finite jets are continuous.

## References

* A. Rainer, *Advanced Complex Analysis* (lecture notes, TU Wien, 2025), §11, equation (11.2)
  and Exercises 19 and 20, p. 25.

The continuity of differentiation is Mathlib's `TendstoLocallyUniformlyOn.deriv`.
-/

public noncomputable section

open Filter Set Topology TopologicalSpace

namespace TauCeti.HolomorphicFunctions

variable {U V : Opens ℂ}

/-- Differentiation of holomorphic functions on an open set, as a continuous linear endomorphism
for the compact-open topology. -/
def derivCLM (U : Opens ℂ) : holomorphicFunctions U →L[ℂ] holomorphicFunctions U where
  toFun f := of U (deriv (extend f)) ((differentiableOn_extend f).deriv U.isOpen)
  map_add' f g := by
    ext z
    have hf := (differentiableOn_extend f).differentiableAt (U.isOpen.mem_nhds z.property)
    have hg := (differentiableOn_extend g).differentiableAt (U.isOpen.mem_nhds z.property)
    simp [deriv_add hf hg]
  map_smul' c f := by
    ext z
    have h : EqOn (extend (c • f)) (c • extend f) U := fun w hw => by
      simp [extend_apply _ ⟨w, hw⟩]
    simp [h.deriv U.isOpen z.property, deriv_const_smul_field]
  cont := by
    refine continuous_iff_continuousAt.mpr fun f => tendsto_iff_tendstoLocallyUniformlyOn.mpr ?_
    have h := (tendsto_iff_tendstoLocallyUniformlyOn.mp (tendsto_id (x := 𝓝 f))).deriv
      (Eventually.of_forall differentiableOn_extend) U.isOpen
    exact (h.congr fun g z hz => (extend_of _ hz).symm).congr_right
      fun z hz => (extend_of _ hz).symm

/-- The derivative of `f` is the derivative of its extension by zero. -/
@[simp]
theorem derivCLM_apply (f : holomorphicFunctions U) (z : U) :
    (derivCLM U f).val z = deriv (extend f) z :=
  of_apply _ _ z

/-- On the domain, the extension by zero of the derivative is the derivative of the extension. -/
theorem extend_derivCLM (f : holomorphicFunctions U) :
    EqOn (extend (derivCLM U f)) (deriv (extend f)) U := fun z hz => by
  rw [extend_apply _ ⟨z, hz⟩, derivCLM_apply]

/-- At every point of `U`, the zero extension of `f` has derivative given by `derivCLM U f`. -/
theorem hasDerivAt_extend (f : holomorphicFunctions U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (extend f) (extend (derivCLM U f) z) z := by
  rw [extend_derivCLM f hz]
  exact ((differentiableOn_extend f).differentiableAt (U.isOpen.mem_nhds hz)).hasDerivAt

/-- The derivative is the unique holomorphic function on `U` whose values are the derivatives
of `f` at the points of `U`. -/
theorem derivCLM_eq_iff {f g : holomorphicFunctions U} :
    derivCLM U f = g ↔ ∀ z : U, HasDerivAt (extend f) (g.val z) z := by
  refine ⟨?_, fun h => Subtype.ext <| ContinuousMap.ext fun z => ?_⟩
  · rintro rfl z
    simpa only [extend_apply] using hasDerivAt_extend f z.property
  · rw [derivCLM_apply, (h z).deriv]

/-- The derivative is computed by any ambient holomorphic representative. -/
@[simp]
theorem derivCLM_of (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U) :
    derivCLM U (of U g hg) = of U (deriv g) (hg.deriv U.isOpen) := by
  ext z
  have h : EqOn (extend (of U g hg)) g U := fun _ => extend_of hg
  simp [h.deriv U.isOpen z.property]

/-- Constant functions have derivative zero. -/
@[simp]
theorem derivCLM_algebraMap (c : ℂ) : derivCLM U (algebraMap ℂ _ c) = 0 := by
  ext z
  simp [(extend_algebraMap_eventuallyEq z.property c).deriv_eq]

/-- The unit has derivative zero. -/
@[simp]
theorem derivCLM_one : derivCLM U 1 = 0 := by
  simpa using derivCLM_algebraMap (U := U) 1

/-- The coordinate function has derivative one. -/
@[simp]
theorem derivCLM_coordinate : derivCLM U (coordinate U) = 1 := by
  ext z
  have h : EqOn (extend (coordinate U)) id U := fun w hw => by
    simp [extend_apply _ ⟨w, hw⟩]
  simp [h.deriv U.isOpen z.property]

/-- **Leibniz rule** in the algebra of holomorphic functions. -/
@[simp]
theorem derivCLM_mul (f g : holomorphicFunctions U) :
    derivCLM U (f * g) = derivCLM U f * g + f * derivCLM U g := by
  ext z
  have hf := (differentiableOn_extend f).differentiableAt (U.isOpen.mem_nhds z.property)
  have hg := (differentiableOn_extend g).differentiableAt (U.isOpen.mem_nhds z.property)
  simp [deriv_mul hf hg]

/-- Differentiation commutes with restriction to a smaller open set. -/
@[simp]
theorem derivCLM_restrict (h : V ≤ U) (f : holomorphicFunctions U) :
    derivCLM V (restrict h f) = restrict h (derivCLM U f) := by
  ext z
  have he : EqOn (extend (restrict h f)) (extend f) V := fun _ => extend_restrict h f
  simp [he.deriv V.isOpen z.property]

/-- **Chain rule** for precomposition along a holomorphic map from `U` into `V`. -/
@[simp]
theorem derivCLM_comp (f : holomorphicFunctions U) (hf : MapsTo (extend f) U V)
    (g : holomorphicFunctions V) :
    derivCLM U (comp f hf g) = comp f hf (derivCLM V g) * derivCLM U f := by
  ext z
  have he : EqOn (extend (comp f hf g)) (extend g ∘ extend f) U := fun _ => extend_comp f hf g
  have hg := (differentiableOn_extend g).differentiableAt (V.isOpen.mem_nhds (hf z.property))
  have hf' := (differentiableOn_extend f).differentiableAt (U.isOpen.mem_nhds z.property)
  simp [he.deriv U.isOpen z.property, deriv_comp _ hg hf']

/-- The powers of `derivCLM` are the iterated derivatives. -/
theorem derivCLM_pow_apply (n : ℕ) (f : holomorphicFunctions U) (z : U) :
    ((derivCLM U ^ n) f).val z = iteratedDeriv n (extend f) z := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      (extend_derivCLM f).iteratedDeriv_of_isOpen U.isOpen n z.property, iteratedDeriv_succ']

/-- Finite jets at a point of the domain are continuous for the compact-open topology. -/
@[continuity, fun_prop]
theorem continuous_jet {a : ℂ} (ha : a ∈ U) (n : ℕ) : Continuous (jet ha n) := by
  refine continuous_pi fun i => ?_
  have h : (fun f => jet ha n f i) = fun f => ((derivCLM U ^ (i : ℕ)) f).val ⟨a, ha⟩ := by
    ext f
    rw [jet_apply, derivCLM_pow_apply]
  rw [h]
  exact (continuous_eval_const _).comp
    (continuous_subtypeVal.comp (derivCLM U ^ (i : ℕ)).continuous)

/-- The functions `z ^ n / n` converge to zero uniformly on the unit disc. -/
theorem tendstoUniformlyOn_pow_div :
    TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) => z ^ n / n) 0 atTop (Metric.ball 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
    with n hn z hz
  refine lt_of_le_of_lt ?_ hn
  rw [Pi.zero_apply, dist_zero_left, norm_div, norm_pow, Complex.norm_natCast]
  gcongr
  exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le

/-- The derivatives of `z ^ n / n` do not converge to zero uniformly on the unit disc, although by
`tendstoUniformlyOn_pow_div` the functions themselves do. Differentiation is therefore not
continuous for uniform convergence on the domain. -/
theorem not_tendstoUniformlyOn_deriv_pow_div :
    ¬ TendstoUniformlyOn (fun n : ℕ => deriv fun z : ℂ => z ^ n / n) 0 atTop
      (Metric.ball 0 1) := by
  intro h
  obtain ⟨n, hn, hn0⟩ := ((Metric.tendstoUniformlyOn_iff.mp h (1 / 2) one_half_pos).and
    (eventually_gt_atTop 0)).exists
  have hn0' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  -- The derivative `x ^ (n - 1)` tends to `1` as the real number `x` increases to `1`.
  have hlim : Tendsto (fun x : ℝ => x ^ (n - 1)) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((continuous_pow (M := ℝ) (n - 1)).tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨x, hx, hx0, hx1⟩ := ((hlim.eventually_const_lt one_half_lt_one).and
    (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have hball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_of_nonneg hx0.le]
  have hderiv : deriv (fun z : ℂ => z ^ n / n) = fun z => z ^ (n - 1) := by
    ext
    simp [hn0']
  have hd := hn x hball
  rw [hderiv] at hd
  exact hx.not_gt (by simpa [abs_of_pos hx0, -one_div] using hd)

end TauCeti.HolomorphicFunctions
