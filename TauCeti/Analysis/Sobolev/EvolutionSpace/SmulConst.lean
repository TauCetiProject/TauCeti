/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.EvolutionSpace.Basic

/-!
# Separated energy functions `t ↦ f(t) v`

Let `ι : V →L[ℝ] H` be the inclusion of a Gelfand triple `V ↪ H ↪ V*`. For a real function
`f ∈ L²(a, b)` with weak derivative `f' ∈ L²(a, b)` and a fixed vector `v ∈ V`, the function
`t ↦ f(t) v` lies in the energy space `TauCeti.EvolutionSpace ι a b = L²(a, b; V) ∩ H¹(a, b; V*)`,
with weak time derivative `t ↦ f'(t) v`, where `v` is read in `V*` through `V → H → V*`
(`TauCeti.EvolutionSpace.smulConst`). Its continuous `H`-valued representative is `t ↦ g(t) ι v`
for any `g` continuous on `[a, b]` representing `f`
(`TauCeti.EvolutionSpace.toContinuousMap_smulConst_apply`), and the energy identity of the
triple becomes the scalar identity

`(g(t)² - g(s)²) ‖ι v‖² = 2 (∫ₛᵗ f' f) ‖ι v‖²`

(`TauCeti.EvolutionSpace.sq_sub_sq_mul_eq_integral_smulConst`). Constant functions `f = 1` give
the elements of the energy space that do not move in time, and `f(t) = t` gives the elements
`t ↦ t v` growing linearly. For `V = H = ℝ` and `v = 1` the separated energy function is `f`
itself, and the energy identity is the identity `g(t)² - g(s)² = 2 ∫ₛᵗ f' f` for the absolutely
continuous representative `g` of `f`.

The elements constant in time (`TauCeti.EvolutionSpace.const`) have energy norm at most
`√(b - a) ‖v‖` and continuous representative `ι v`, so the time-trace map has operator norm at least
`‖ι‖ / √(b - a)` (`TauCeti.EvolutionSpace.opNorm_le_sqrt_mul_opNorm_toContinuousMap`). Hence, when
`ι ≠ 0`, no bound of `sup_t ‖u(t)‖` by the energy norm is uniform in the length of the interval
(`TauCeti.EvolutionSpace.not_exists_forall_opNorm_toContinuousMap_le`).

## References

* L. C. Evans, *Partial Differential Equations*, second edition, §5.9.2, Theorem 3.
-/

public section

noncomputable section

namespace TauCeti.EvolutionSpace

open MeasureTheory Set ContinuousLinearMap Filter Topology
open scoped InnerProductSpace Interval

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {a b : ℝ} {f f' : Lp ℝ 2 (volume.restrict (Ioo a b))}

/-- The weak derivative of `t ↦ f(t) v`, read in `V*`. -/
private theorem hasWeakLineDerivOn_smulConst
    (hf : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) (v : V) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι ((toSpanSingleton ℝ v).compLp f t)))
      ((toSpanSingleton ℝ (ι.gelfandDual (ι v))).compLp f') 1 := by
  refine ((hf.clm_comp (toSpanSingleton ℝ (ι.gelfandDual (ι v)))).congr_ae ?_).congr_ae_deriv
    (Filter.EventuallyEq.symm ((toSpanSingleton ℝ _).coeFn_compLp f'))
  filter_upwards [(toSpanSingleton ℝ v).coeFn_compLp f] with t ht
  simp [ht]

/-- **The separated energy function `t ↦ f(t) v`.** For `f ∈ L²(a, b)` with weak derivative
`f' ∈ L²(a, b)` and `v ∈ V`, the element of `L²(a, b; V) ∩ H¹(a, b; V*)` with value `t ↦ f(t) v`
(`TauCeti.EvolutionSpace.value_smulConst_ae`) and weak time derivative `t ↦ f'(t) v`
(`TauCeti.EvolutionSpace.timeDeriv_smulConst_ae`). -/
def smulConst (hf : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) (v : V) :
    EvolutionSpace ι a b :=
  mk ((toSpanSingleton ℝ v).compLp f) ((toSpanSingleton ℝ (ι.gelfandDual (ι v))).compLp f')
    (hasWeakLineDerivOn_smulConst hf v)

/-- The value of the separated energy function is `t ↦ f(t) v`. -/
theorem value_smulConst_ae (hf : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1)
    (v : V) :
    value (smulConst (ι := ι) hf v) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ f t • v := by
  rw [smulConst, value_mk]
  filter_upwards [(toSpanSingleton ℝ v).coeFn_compLp f] with t ht
  simp [ht]

/-- The weak time derivative of the separated energy function is `t ↦ f'(t) v`, with `v` read in
`V*` through `V → H → V*`. -/
theorem timeDeriv_smulConst_ae (hf : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1)
    (v : V) :
    timeDeriv (smulConst (ι := ι) hf v) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ f' t • ι.gelfandDual (ι v) := by
  rw [smulConst, timeDeriv_mk]
  filter_upwards [(toSpanSingleton ℝ (ι.gelfandDual (ι v))).coeFn_compLp f'] with t ht
  simp [ht]

/-- The pairing `u'(t)(u(t))` of the separated energy function is `f'(t) f(t) ‖ι v‖²`. -/
theorem timeDeriv_apply_value_smulConst_ae
    (hf : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) (v : V) :
    (fun t ↦ timeDeriv (smulConst (ι := ι) hf v) t (value (smulConst (ι := ι) hf v) t))
      =ᵐ[volume.restrict (Ioo a b)] fun t ↦ f' t * f t * ‖ι v‖ ^ 2 := by
  filter_upwards [value_smulConst_ae (ι := ι) hf v, timeDeriv_smulConst_ae (ι := ι) hf v]
    with t hv hd
  simp [hv, hd, gelfandDual_apply]
  ring

/-- The constant function `1` on `(a, b)` has weak derivative `0`. -/
private theorem hasWeakLineDerivOn_lpConst_one :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (Lp.const 2 (volume.restrict (Ioo a b)) (1 : ℝ)) (0 : Lp ℝ 2 (volume.restrict (Ioo a b)))
      1 := by
  refine ((hasWeakLineDerivOn_const (1 : ℝ)).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo a b)) (1 : ℝ)] with t ht
    rw [ht, Function.const_apply]
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with t ht
    rw [ht, Pi.zero_apply]

/-- **The energy function constant in time.** For `v ∈ V`, the element `t ↦ v` of
`L²(a, b; V) ∩ H¹(a, b; V*)` (`TauCeti.EvolutionSpace.value_const_ae`), whose weak time derivative
vanishes (`TauCeti.EvolutionSpace.timeDeriv_const`). It is the separated energy function
`t ↦ f(t) v` for `f = 1`. -/
def const (v : V) : EvolutionSpace ι a b :=
  smulConst hasWeakLineDerivOn_lpConst_one v

/-- The value of the energy function constant in time is the constant `v` in `L²(a, b; V)`. -/
@[simp]
theorem value_const (v : V) :
    value (const (ι := ι) (a := a) (b := b) v) = Lp.const 2 (volume.restrict (Ioo a b)) v := by
  refine Lp.ext ?_
  filter_upwards [value_smulConst_ae (ι := ι) hasWeakLineDerivOn_lpConst_one v,
    Lp.coeFn_const 2 (volume.restrict (Ioo a b)) (1 : ℝ),
    Lp.coeFn_const 2 (volume.restrict (Ioo a b)) v] with t hv h1 hc
  rw [const, hv, h1, hc, Function.const_apply, Function.const_apply, one_smul]

/-- The value of the energy function constant in time is `t ↦ v`. -/
theorem value_const_ae (v : V) :
    value (const (ι := ι) (a := a) (b := b) v) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ v := by
  rw [value_const]
  exact Lp.coeFn_const 2 _ v

/-- The weak time derivative of the energy function constant in time is `0`. -/
@[simp]
theorem timeDeriv_const (v : V) : timeDeriv (const (ι := ι) (a := a) (b := b) v) = 0 := by
  refine Lp.ext ((timeDeriv_smulConst_ae (ι := ι) hasWeakLineDerivOn_lpConst_one v).trans ?_)
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b)),
    Lp.coeFn_zero (StrongDual ℝ V) 2 (volume.restrict (Ioo a b))] with t h₁ h₂
  rw [h₁, h₂, Pi.zero_apply, Pi.zero_apply, zero_smul]

/-- The energy function constant in time has energy norm at most `√(b - a) ‖v‖`. -/
theorem norm_const_le (v : V) : ‖const (ι := ι) (a := a) (b := b) v‖ ≤ √(b - a) * ‖v‖ := by
  calc ‖const (ι := ι) (a := a) (b := b) v‖
      ≤ ‖value (const (ι := ι) (a := a) (b := b) v)‖ +
        ‖timeDeriv (const (ι := ι) (a := a) (b := b) v)‖ := norm_le_norm_value_add_norm_timeDeriv _
    _ = ‖Lp.const 2 (volume.restrict (Ioo a b)) v‖ := by simp
    _ ≤ √(b - a) * ‖v‖ := by
      refine (Lp.norm_const_le _ _ _).trans_eq ?_
      rcases le_total a b with h | h
      · simp [Real.volume_real_Ioo_of_le h, Real.sqrt_eq_rpow, mul_comm]
      · simp [h, Real.sqrt_eq_zero'.2 (sub_nonpos.2 h)]

variable [CompleteSpace V] [CompleteSpace H]

/-- **The continuous representative of `t ↦ f(t) v`** is `t ↦ g(t) ι v`, for any `g` continuous on
`[a, b]` that agrees with `f` almost everywhere. -/
theorem toContinuousMap_smulConst_apply (hab : a < b)
    (hf : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) (v : V) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hfg : f =ᵐ[volume.restrict (Ioo a b)] g) (t : Icc a b) :
    toContinuousMap hab (smulConst (ι := ι) hf v) t = g t • ι v := by
  have hw : toContinuousMap hab (smulConst (ι := ι) hf v) =
      ⟨fun s ↦ g s • ι v,
        (hg.comp_continuous continuous_subtypeVal Subtype.property).smul continuous_const⟩ := by
    refine (toContinuousMap_eq_iff hab _ _).2 ?_
    filter_upwards [value_smulConst_ae (ι := ι) hf v, hfg, ae_restrict_mem measurableSet_Ioo]
      with s hs hgs hmem
    simp [hs, hgs, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
  simp [hw]

/-- **The energy identity for `t ↦ f(t) v`.** If `g` is continuous on `[a, b]` and agrees with `f`
almost everywhere, then for `s, t ∈ [a, b]`,
`(g(t)² - g(s)²) ‖ι v‖² = 2 (∫ₛᵗ F) ‖ι v‖²` for every `F` agreeing almost everywhere with `f' f`,
for instance `F = f' f`. This is the energy identity of the Gelfand triple
(`TauCeti.EvolutionSpace.norm_sq_sub_norm_sq_eq_integral`) for the separated energy function. -/
theorem sq_sub_sq_mul_eq_integral_smulConst (hab : a < b)
    (hf : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) (v : V) {g F : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hfg : f =ᵐ[volume.restrict (Ioo a b)] g)
    (hF : (fun r ↦ f' r * f r) =ᵐ[volume.restrict (Ioo a b)] F) (s t : Icc a b) :
    (g t ^ 2 - g s ^ 2) * ‖ι v‖ ^ 2 = 2 * (∫ r in (s : ℝ)..t, F r) * ‖ι v‖ ^ 2 := by
  have h := norm_sq_sub_norm_sq_eq_integral hab (smulConst (ι := ι) hf v) s t
  simp only [toContinuousMap_smulConst_apply hab hf v hg hfg, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at h
  rw [sub_mul, h, mul_assoc, ← intervalIntegral.integral_mul_const]
  have hrestr : volume.restrict (Ι (s : ℝ) t) ≤ volume.restrict (Ioo a b) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc s.property t.property)) le_rfl
  refine congrArg _ (intervalIntegral.integral_congr_ae_restrict (ae_mono hrestr ?_))
  filter_upwards [timeDeriv_apply_value_smulConst_ae (ι := ι) hf v, hF] with r hr hFr
  rw [hr, ← hFr]

/-- The continuous representative of the energy function constant in time is `ι v` at every
time. -/
@[simp]
theorem toContinuousMap_const_apply (hab : a < b) (v : V) (t : Icc a b) :
    toContinuousMap hab (const (ι := ι) v) t = ι v := by
  rw [const]
  simpa using toContinuousMap_smulConst_apply hab (ι := ι) hasWeakLineDerivOn_lpConst_one v
    (continuousOn_const (c := (1 : ℝ))) (Lp.coeFn_const 2 _ 1) t

/-- **Lower bound for the time-trace constant.** The operator norm of the map
`L²(a, b; V) ∩ H¹(a, b; V*) → C([a, b]; H)` is at least `‖ι‖ / √(b - a)`, as functions constant in
time show. The corresponding upper bound `√(1 + ‖ι‖² / (b - a))` is
`TauCeti.EvolutionSpace.opNorm_toContinuousMap_le`. -/
theorem opNorm_le_sqrt_mul_opNorm_toContinuousMap (hab : a < b) :
    ‖ι‖ ≤ √(b - a) * ‖toContinuousMap (ι := ι) hab‖ := by
  refine ι.opNorm_le_bound (by positivity) fun v ↦ ?_
  calc ‖ι v‖ = ‖toContinuousMap hab (const (ι := ι) v) ⟨a, left_mem_Icc.2 hab.le⟩‖ := by
        rw [toContinuousMap_const_apply]
    _ ≤ ‖toContinuousMap hab (const (ι := ι) v)‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ‖toContinuousMap (ι := ι) hab‖ * (√(b - a) * ‖v‖) :=
      (toContinuousMap hab).le_opNorm_of_le (norm_const_le (ι := ι) (a := a) (b := b) v)
    _ = √(b - a) * ‖toContinuousMap (ι := ι) hab‖ * ‖v‖ := by ring

/-- **No time-trace constant is uniform in the interval.** Unless `ι = 0`, there is no `C` with
`sup_{t ∈ [a, b]} ‖u(t)‖ ≤ C ‖u‖` for every `b > a` and every `u` in the energy space on `(a, b)`,
since the operator norm of the time-trace map is at least `‖ι‖ / √(b - a)`
(`TauCeti.EvolutionSpace.opNorm_le_sqrt_mul_opNorm_toContinuousMap`). -/
theorem not_exists_forall_opNorm_toContinuousMap_le (hι : ι ≠ 0) (a : ℝ) :
    ¬ ∃ C, ∀ b (hab : a < b), ‖toContinuousMap (ι := ι) hab‖ ≤ C := by
  rintro ⟨C, hC⟩
  have hlim : Tendsto (fun b ↦ √(b - a) * C) (𝓝[>] a) (𝓝 0) := by
    have : Continuous fun b ↦ √(b - a) * C := by fun_prop
    simpa using (this.tendsto a).mono_left nhdsWithin_le_nhds
  have hle : ‖ι‖ ≤ 0 := ge_of_tendsto hlim <| eventually_mem_nhdsWithin.mono fun b (hb : a < b) ↦
    (opNorm_le_sqrt_mul_opNorm_toContinuousMap hb).trans (by gcongr; exact hC b hb)
  exact hι (norm_le_zero_iff.1 hle)

end TauCeti.EvolutionSpace
