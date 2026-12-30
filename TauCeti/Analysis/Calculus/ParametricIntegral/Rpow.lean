/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Differentiating moments with a varying exponent

A positive family on a compact space with a finite measure has a differentiable moment
when both the family and its time derivative are jointly continuous on a neighbourhood of
the evaluation time times the compact space, and the exponent is differentiable at that
time. Differentiating jointly in time and exponent allows exponent paths
whose derivatives need not be continuous. The result supplies the moment calculation
for logarithmic norm and entropy derivatives. Differentiation under the integral uses
`TauCeti.hasFDerivAt_integral_of_compact_support`.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {U : Set ℝ} {g g' : ℝ × X → ℝ} {q : ℝ → ℝ} {q' t : ℝ}

/-- Differentiate a moment whose positive integrand and exponent both vary in time.
The compact parameter space needs no differentiable structure, and the exponent may be any
real number and need only be differentiable at the evaluation point. The time domain need
only be a neighbourhood of that point, and positivity is required only at that point. -/
theorem hasDerivAt_integral_rpow_of_continuousOn
    (hU : U ∈ 𝓝 t) (hg : ContinuousOn g (U ×ˢ univ))
    (hg' : ContinuousOn g' (U ×ˢ univ))
    (hdg : ∀ s ∈ U, ∀ x, HasDerivAt (fun r ↦ g (r, x)) (g' (s, x)) s)
    (hdq : HasDerivAt q q' t)
    (hpos : ∀ x, 0 < g (t, x)) :
    HasDerivAt (fun s ↦ ∫ x, g (s, x) ^ q s ∂μ)
      (∫ x, g' (t, x) * q t * g (t, x) ^ (q t - 1) +
        q' * g (t, x) ^ q t * Real.log (g (t, x)) ∂μ) t := by
  have hposev : ∀ᶠ s in 𝓝 t, ∀ x, 0 < g (s, x) := by
    simpa using isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦
      (hg.continuousAt (prod_mem_nhds hU univ_mem)).eventually (lt_mem_nhds (hpos x))
  let V : Set (ℝ × ℝ) := (U ∩ {s | ∀ x, 0 < g (s, x)}) ×ˢ univ
  let G : (ℝ × ℝ) × X → ℝ := fun z ↦ g (z.1.1, z.2)
  let P : (ℝ × ℝ) × X → ℝ := fun z ↦ z.1.2
  let A : (ℝ × ℝ) × X → (ℝ × ℝ) →L[ℝ] ℝ := fun z ↦
    (z.1.2 * G z ^ (z.1.2 - 1)) •
      (g' (z.1.1, z.2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (G z ^ z.1.2 * Real.log (G z)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hc : Continuous (fun z : (ℝ × ℝ) × X ↦ (z.1.1, z.2)) :=
    (continuous_fst.fst).prodMk continuous_snd
  have hG : ContinuousOn G (V ×ˢ univ) :=
    hg.comp hc.continuousOn (fun z hz ↦ ⟨hz.1.1.1, mem_univ _⟩)
  have hG' : ContinuousOn (fun z : (ℝ × ℝ) × X ↦ g' (z.1.1, z.2)) (V ×ˢ univ) :=
    hg'.comp hc.continuousOn (fun z hz ↦ ⟨hz.1.1.1, mem_univ _⟩)
  have hP : ContinuousOn P (V ×ˢ univ) := continuous_fst.snd.continuousOn
  have hposG : ∀ z ∈ V ×ˢ univ, 0 < G z := fun z hz ↦ hz.1.1.2 _
  have hpow : ContinuousOn (fun z ↦ G z ^ P z) (V ×ˢ univ) :=
    hG.rpow hP (fun z hz ↦ Or.inl (hposG z hz).ne')
  have hA : ContinuousOn A (V ×ˢ univ) :=
    ((hP.mul (hG.rpow (hP.sub continuousOn_const)
      (fun z hz ↦ Or.inl (hposG z hz).ne'))).smul (hG'.smul continuousOn_const)).add
        ((hpow.mul (hG.log (fun z hz ↦ (hposG z hz).ne'))).smul continuousOn_const)
  have hd (p : ℝ × ℝ) (hp : p ∈ V) (x : X) :
      HasFDerivAt (fun r : ℝ × ℝ ↦ g (r.1, x) ^ r.2) (A (p, x)) p :=
    ((hdg p.1 hp.1.1 x).comp_hasFDerivAt p hasFDerivAt_fst).rpow
      hasFDerivAt_snd (hp.1.2 x)
  have hi := TauCeti.hasFDerivAt_integral_of_compact_support (μ := μ)
    (t₀ := (t, q t)) (D := fun p x ↦ g (p.1, x) ^ p.2) (D₁ := fun p x ↦ A (p, x))
    (prod_mem_nhds (inter_mem hU hposev) univ_mem) isCompact_univ
    (fun p hp ↦ hpow.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ ↦ ⟨hp, mem_univ _⟩)) hA hd (by simp)
  have hint : Integrable (fun x ↦ A ((t, q t), x)) μ :=
    (hA.comp_continuous
      (continuous_const.prodMk continuous_id : Continuous fun x : X ↦ ((t, q t), x))
      (fun _ ↦ ⟨⟨⟨mem_of_mem_nhds hU, hpos⟩, mem_univ _⟩, mem_univ _⟩)).integrable_of_compactSpace
  have h := hi.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hdq)
  rw [ContinuousLinearMap.integral_apply hint] at h
  dsimp only [Function.comp_def, id_eq] at h
  refine h.congr_deriv ?_
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by simp [A, G]; ring

end MeasureTheory
