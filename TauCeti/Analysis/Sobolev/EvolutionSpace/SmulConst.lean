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

## References

* L. C. Evans, *Partial Differential Equations*, second edition, §5.9.2, Theorem 3.
-/

public section

noncomputable section

namespace TauCeti.EvolutionSpace

open MeasureTheory Set ContinuousLinearMap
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
  rw [hv, hd, smul_apply, map_smul, gelfandDual_apply, real_inner_self_eq_norm_sq,
    smul_eq_mul, smul_eq_mul, mul_assoc]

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
  rw [toContinuousMap_smulConst_apply hab hf v hg hfg,
    toContinuousMap_smulConst_apply hab hf v hg hfg, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
  rw [sub_mul, h, mul_assoc, ← intervalIntegral.integral_mul_const]
  have hrestr : volume.restrict (Ι (s : ℝ) t) ≤ volume.restrict (Ioo a b) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc s.property t.property)) le_rfl
  refine congrArg _ (intervalIntegral.integral_congr_ae_restrict (ae_mono hrestr ?_))
  filter_upwards [timeDeriv_apply_value_smulConst_ae (ι := ι) hf v, hF] with r hr hFr
  rw [hr, ← hFr]

end TauCeti.EvolutionSpace
