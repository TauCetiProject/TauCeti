/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.EvolutionSpace.SmulConst
public import TauCeti.Analysis.PDE.Spectrum.Interval

/-!
# The energy identity of a Gelfand triple on explicit functions

For a Gelfand triple `V ↪ H ↪ V*`, given by `ι : V →L[ℝ] H`, an element `u` of the energy space
`L²(a, b; V) ∩ H¹(a, b; V*)` (`TauCeti.EvolutionSpace ι a b`) has a continuous representative
`w : [a, b] → H` satisfying the energy identity

`‖w(t)‖² - ‖w(s)‖² = 2 ∫ₛᵗ u'(r)(u(r)) dr`

(`TauCeti.EvolutionSpace.norm_sq_sub_norm_sq_eq_integral`). This file evaluates both sides on three
explicit families, through the separated energy functions `t ↦ f(t) v`
(`TauCeti.EvolutionSpace.smulConst`).

* **`V = H = V* = ℝ`.** Every real `f ∈ L²(a, b)` with weak derivative `f' ∈ L²(a, b)` is the
  energy-space element `t ↦ f(t) · 1` of the triple `ℝ ↪ ℝ ↪ ℝ*`
  (`TauCeti.Examples.EnergyIdentity.value_smulConst_id_one`). Its continuous representative is the
  continuous representative `g` of `f` on `[a, b]` (`toContinuousMap_smulConst_id_one_apply`),
  which is absolutely continuous (`TauCeti.HasWeakLineDerivOn.absolutelyContinuousOnInterval`),
  and the energy identity reads `g(t)² - g(s)² = 2 ∫ₛᵗ f' f`
  (`sq_sub_sq_eq_two_mul_integral`). The factor `2` is forced: for every `c ≠ 2` the identity
  `g(t)² - g(s)² = c ∫ₛᵗ f' f` fails for `f(t) = t` on `(0, 1)`
  (`not_forall_sq_sub_sq_eq_mul_integral`).
* **Constant in time.** For `v ∈ V` the function `u(t) = v` has `u' = 0`, its continuous
  representative is `ι v` at every time, and both sides of the energy identity vanish
  (`exists_timeDeriv_eq_zero`). For `V = H¹₀(0, π)`, `H = L²(0, π)` and `v = sin (k x)` this is the
  sine mode standing still (`exists_value_ae_eq_sin_and_timeDeriv_eq_zero`).
* **Linear in time.** For `v ∈ V` the function `u(t) = t v` on `(0, T)` has `u' = v`, read in
  `V*`, its continuous representative is `t ↦ t ι v`, and the energy identity between `0` and `t`
  reads `t² ‖ι v‖² = 2 ∫₀ᵗ τ ‖ι v‖² dτ` (`exists_timeDeriv_ae_eq_const`).

All declarations are in the namespace `TauCeti.Examples.EnergyIdentity`.

## References

* L. C. Evans, *Partial Differential Equations*, second edition, §5.9.2, Theorem 3.
-/

public section

noncomputable section

namespace TauCeti.Examples.EnergyIdentity

open MeasureTheory Set ContinuousLinearMap TauCeti.EvolutionSpace TauCeti.PDE
open scoped InnerProductSpace Real

/-! ### The functions `1` and `t` on an interval -/

/-- The constant `1` has weak derivative `0`. -/
private theorem hasWeakLineDerivOn_const_one (a b : ℝ) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (Lp.const 2 (volume.restrict (Ioo a b)) (1 : ℝ)) (0 : Lp ℝ 2 (volume.restrict (Ioo a b)))
      1 :=
  ((hasWeakLineDerivOn_const (1 : ℝ)).congr_ae
    (Lp.coeFn_const (μ := volume.restrict (Ioo a b)) (p := 2) (1 : ℝ)).symm).congr_ae_deriv
    (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict (Ioo a b))).symm

/-- The function `t ↦ t` is square integrable on a bounded interval. -/
private theorem memLp_id (a b : ℝ) : MemLp (fun t : ℝ ↦ t) 2 (volume.restrict (Ioo a b)) :=
  .of_bound measurable_id.aestronglyMeasurable (max |a| |b|) <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs ht.1.le ht.2.le

/-- The function `t ↦ t` has weak derivative `1`. -/
private theorem hasWeakLineDerivOn_id (a b : ℝ) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ ((memLp_id a b).toLp _)
      (Lp.const 2 (volume.restrict (Ioo a b)) (1 : ℝ)) 1 := by
  have h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t : ℝ ↦ t) (fun _ ↦ (1 : ℝ)) 1 :=
    hasWeakLineDerivOn_of_hasLineDerivAt (continuous_id.locallyIntegrable.locallyIntegrableOn _)
      (locallyIntegrableOn_const 1) fun x _ ↦ by
        simpa using (hasDerivAt_id' x).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  exact (h.congr_ae (MemLp.coeFn_toLp _).symm).congr_ae_deriv
    (Lp.coeFn_const (μ := volume.restrict (Ioo a b)) (p := 2) (1 : ℝ)).symm

/-! ### `V = H = V* = ℝ` -/

section Real

variable {a b : ℝ} {f f' : Lp ℝ 2 (volume.restrict (Ioo a b))}

/-- **`V = H = ℝ`: the energy space contains `H¹(a, b)`.** A real `f ∈ L²(a, b)` with weak
derivative `f' ∈ L²(a, b)` is the value of the energy-space element `t ↦ f(t) · 1` of the triple
`ℝ ↪ ℝ ↪ ℝ*`. -/
theorem value_smulConst_id_one (hf : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) :
    value (smulConst (ι := ContinuousLinearMap.id ℝ ℝ) hf (1 : ℝ)) = f :=
  Lp.ext <| (value_smulConst_ae hf 1).trans <| .of_eq <| by simp

/-- **`V = H = ℝ`: the continuous representative.** The continuous representative of `f`, as an
element of the energy space of `ℝ ↪ ℝ ↪ ℝ*`, is the continuous representative `g` of `f` on
`[a, b]`, which is absolutely continuous
(`TauCeti.HasWeakLineDerivOn.absolutelyContinuousOnInterval`). -/
theorem toContinuousMap_smulConst_id_one_apply (hab : a < b)
    (hf : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hfg : f =ᵐ[volume.restrict (Ioo a b)] g) (t : Icc a b) :
    toContinuousMap hab (smulConst (ι := ContinuousLinearMap.id ℝ ℝ) hf (1 : ℝ)) t = g t := by
  simp [toContinuousMap_smulConst_apply hab hf (1 : ℝ) hg hfg]

/-- **`V = H = ℝ`: the energy identity.** For a real `f ∈ L²(a, b)` with weak derivative
`f' ∈ L²(a, b)` and its continuous representative `g`, the energy identity of `ℝ ↪ ℝ ↪ ℝ*` reads
`g(t)² - g(s)² = 2 ∫ₛᵗ f' f` for all `s, t ∈ [a, b]`. -/
theorem sq_sub_sq_eq_two_mul_integral (hab : a < b)
    (hf : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hfg : f =ᵐ[volume.restrict (Ioo a b)] g) (s t : Icc a b) :
    g t ^ 2 - g s ^ 2 = 2 * ∫ r in (s : ℝ)..t, f' r * f r := by
  simpa using sq_sub_sq_mul_eq_integral_smulConst (ι := ContinuousLinearMap.id ℝ ℝ) hab hf
    (1 : ℝ) hg hfg .rfl s t

/-- **The factor `2` is forced.** For `c ≠ 2` the identity `g(1)² - g(0)² = c ∫₀¹ f' f` fails for
some `f ∈ L²(0, 1)` with weak derivative `f' ∈ L²(0, 1)` and continuous representative `g`: for
`f(t) = t` both sides of the true identity equal `1`, so `c ∫₀¹ f' f = c / 2 ≠ 1`. -/
theorem not_forall_sq_sub_sq_eq_mul_integral {c : ℝ} (hc : c ≠ 2) :
    ¬ ∀ (f f' : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (g : ℝ → ℝ),
      HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ f f' 1 → ContinuousOn g (Icc 0 1) →
        f =ᵐ[volume.restrict (Ioo 0 1)] g →
          g 1 ^ 2 - g 0 ^ 2 = c * ∫ r in (0 : ℝ)..1, f' r * f r := by
  intro h
  have hfg := MemLp.coeFn_toLp (memLp_id 0 1)
  have h₁ := h _ _ _ (hasWeakLineDerivOn_id 0 1) (continuousOn_id' _) hfg
  have h₂ := sq_sub_sq_eq_two_mul_integral one_pos (hasWeakLineDerivOn_id 0 1) (continuousOn_id' _)
    hfg ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
  simp only [one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h₁ h₂
  exact hc (mul_right_cancel₀ (right_ne_zero_of_mul (ne_of_eq_of_ne h₂.symm one_ne_zero))
    (h₁.symm.trans h₂))

end Real

/-! ### Constant and linear in time -/

section Separated

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : V →L[ℝ] H} {a b T : ℝ}

/-- **A function constant in time.** For `v ∈ V` the constant function `u(t) = v` lies in the
energy space `L²(a, b; V) ∩ H¹(a, b; V*)` with `u' = 0`, its continuous representative is `ι v` at
every time, and both sides of its energy identity
`‖w(t)‖² - ‖w(s)‖² = 2 ∫ₛᵗ u'(r)(u(r)) dr` vanish. -/
theorem exists_timeDeriv_eq_zero (hab : a < b) (v : V) :
    ∃ u : EvolutionSpace ι a b, value u =ᵐ[volume.restrict (Ioo a b)] (fun _ ↦ v) ∧
      timeDeriv u = 0 ∧ (∀ t : Icc a b, toContinuousMap hab u t = ι v) ∧
      ∀ s t : Icc a b, ‖toContinuousMap hab u t‖ ^ 2 - ‖toContinuousMap hab u s‖ ^ 2 = 0 ∧
        2 * ∫ r in (s : ℝ)..t, timeDeriv u r (value u r) = 0 := by
  have hf := hasWeakLineDerivOn_const_one a b
  have hfg := Lp.coeFn_const (μ := volume.restrict (Ioo a b)) (p := 2) (1 : ℝ)
  have htr (t : Icc a b) : toContinuousMap hab (smulConst (ι := ι) hf v) t = ι v := by
    simpa using toContinuousMap_smulConst_apply hab hf v (continuousOn_const (c := (1 : ℝ))) hfg t
  refine ⟨smulConst hf v, (value_smulConst_ae hf v).trans ?_, ?_, htr, fun s t ↦ ?_⟩
  · filter_upwards [hfg] with r hr
    rw [hr, Function.const_apply, one_smul]
  · refine Lp.ext ((timeDeriv_smulConst_ae (ι := ι) hf v).trans ?_)
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict (Ioo a b)),
      Lp.coeFn_zero (E := StrongDual ℝ V) (p := 2) (μ := volume.restrict (Ioo a b))]
      with r h₁ h₂
    rw [h₁, h₂, Pi.zero_apply, Pi.zero_apply, zero_smul]
  · have h₀ : ‖toContinuousMap hab (smulConst (ι := ι) hf v) t‖ ^ 2 -
        ‖toContinuousMap hab (smulConst (ι := ι) hf v) s‖ ^ 2 = 0 := by
      rw [htr, htr, sub_self]
    exact ⟨h₀, (norm_sq_sub_norm_sq_eq_integral hab _ s t).symm.trans h₀⟩

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **The sine mode standing still.** In the triple `H¹₀(0, π) ↪ L²(0, π) ↪ H⁻¹(0, π)`, the function
equal to `sin (k x)` at every time `t ∈ (0, T)` lies in `L²(0, T; H¹₀(0, π))` with time derivative
`0`, and both sides of its energy identity vanish. -/
theorem exists_value_ae_eq_sin_and_timeDeriv_eq_zero (hT : 0 < T) (k : ℕ) :
    ∃ u : EvolutionSpace (W1p0.valueL (mu := volume) (Omega := intervalDomain 0 π) (p := 2)) 0 T,
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        W1p.value (value u t : W1p volume (intervalDomain 0 π) 2)
          =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
            fun x ↦ Real.sin (k * x 0)) ∧
      timeDeriv u = 0 ∧
      ∀ s t : Icc 0 T, ‖toContinuousMap hT u t‖ ^ 2 - ‖toContinuousMap hT u s‖ ^ 2 = 0 ∧
        2 * ∫ r in (s : ℝ)..t, timeDeriv u r (value u r) = 0 := by
  obtain ⟨v, hv, -⟩ := exists_value_ae_eq_sin_and_energyFormH1_eq Real.pi_pos k
  obtain ⟨u, hu, h0, -, hid⟩ := exists_timeDeriv_eq_zero
    (ι := W1p0.valueL (mu := volume) (Omega := intervalDomain 0 π) (p := 2)) hT v
  refine ⟨u, ?_, h0, hid⟩
  filter_upwards [hu] with t ht
  rw [ht]
  refine hv.trans (.of_eq (funext fun x ↦ ?_))
  congr 1
  field_simp
  ring

/-- **A function linear in time.** For `v ∈ V` the function `u(t) = t v` lies in the energy space
`L²(0, T; V) ∩ H¹(0, T; V*)` with `u' = v`, read in `V*` as `ι.gelfandDual (ι v)`, and its
continuous representative is `t ↦ t ι v`. Its energy identity between `0` and `t` reads
`t² ‖ι v‖² = 2 ∫₀ᵗ τ ‖ι v‖² dτ`. -/
theorem exists_timeDeriv_ae_eq_const (hT : 0 < T) (v : V) :
    ∃ u : EvolutionSpace ι 0 T, value u =ᵐ[volume.restrict (Ioo 0 T)] (fun t ↦ t • v) ∧
      timeDeriv u =ᵐ[volume.restrict (Ioo 0 T)] (fun _ ↦ ι.gelfandDual (ι v)) ∧
      (∀ t : Icc 0 T, toContinuousMap hT u t = (t : ℝ) • ι v) ∧
      ∀ t : Icc 0 T, (t : ℝ) ^ 2 * ‖ι v‖ ^ 2 = 2 * ∫ r in (0 : ℝ)..t, r * ‖ι v‖ ^ 2 := by
  have hf := hasWeakLineDerivOn_id 0 T
  have hfg := MemLp.coeFn_toLp (memLp_id 0 T)
  refine ⟨smulConst hf v, ?_, ?_, toContinuousMap_smulConst_apply hT hf v (continuousOn_id' _) hfg,
    fun t ↦ ?_⟩
  · filter_upwards [value_smulConst_ae (ι := ι) hf v, hfg] with r hr hr'
    rw [hr, hr']
  · filter_upwards [timeDeriv_smulConst_ae (ι := ι) hf v,
      Lp.coeFn_const (μ := volume.restrict (Ioo 0 T)) (p := 2) (1 : ℝ)] with r hr hr'
    rw [hr, hr', Function.const_apply, one_smul]
  · have hF : (fun r ↦ (Lp.const 2 (volume.restrict (Ioo 0 T)) (1 : ℝ)) r *
        (memLp_id 0 T).toLp _ r) =ᵐ[volume.restrict (Ioo 0 T)] fun r ↦ r := by
      filter_upwards [hfg, Lp.coeFn_const (μ := volume.restrict (Ioo 0 T)) (p := 2) (1 : ℝ)]
        with r hr hr'
      rw [hr, hr', Function.const_apply, one_mul]
    have h := sq_sub_sq_mul_eq_integral_smulConst (ι := ι) hT hf v (continuousOn_id' _) hfg hF
      ⟨0, left_mem_Icc.2 hT.le⟩ t
    rw [intervalIntegral.integral_mul_const, ← mul_assoc, ← h]
    simp

end Separated

end TauCeti.Examples.EnergyIdentity
