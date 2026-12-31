/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Topology.Algebra.Support

/-!
# Integrals over the regions on either side of a graph in the plane

For a function `s : ℝ → ℝ`, this file integrates over the regions `{x < s t}` and `{x > s t}`
of the plane `ℝ × ℝ` slice by slice, and along the graph `x = s t`.

## Main statements

* `TauCeti.integral_integral_slices_eq`: the iterated integral over the slices of a measurable set
  is the set integral, and `TauCeti.integrable_integral_slices`: the slice integrals are
  integrable.
* `TauCeti.integral_integral_fderiv_fst_comp_shear`: after the shear `(t, y) ↦ (t, y + s t)` of a
  `C¹` compactly supported `g`, the time derivative integrates to minus `s'` times the space
  derivative.
* `TauCeti.integral_integral_Ioi_fderiv_fst`: for a `C¹` curve, the time derivative of a `C¹`
  compactly supported `g` integrated over `{x > s t}` is `∫ s'(t) g(t, s t) dt`.
* `TauCeti.integrable_curve_mul`: a function continuous near the graph, times the trace of a
  continuous compactly supported test function, is integrable along the graph.
* `TauCeti.tendsto_integral_integral_Ioi_add` and `TauCeti.tendsto_integral_curve_add`: the
  integrals over `{x > s t + ε}` and along the shifted graph `x = s t + ε` converge as `ε → 0⁺`.

## Provenance

Adapted from `PDE.Hyperbolic.ConservationLaw.Scalar.Shock.integral_rightRegion_fderiv` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/ConservationLaw/Scalar/Shock/Interface.lean`, Apache-2.0. The shear is done slice
by slice rather than by a change of variables on the plane.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TauCeti

variable {s : ℝ → ℝ} {g : ℝ × ℝ → ℝ}

/-! ### Iterated integrals over the slices of a set -/

/-- The slices of the region to the right of the graph of `c` are the open half-lines `(c t, ∞)`. -/
theorem prodMk_preimage_setOf_lt_snd (c : ℝ → ℝ) (t : ℝ) :
    Prod.mk t ⁻¹' {p : ℝ × ℝ | c p.1 < p.2} = Ioi (c t) := by
  ext; simp

/-- The slices of the region to the left of the graph of `c` are the open half-lines
`(-∞, c t)`. -/
theorem prodMk_preimage_setOf_snd_lt (c : ℝ → ℝ) (t : ℝ) :
    Prod.mk t ⁻¹' {p : ℝ × ℝ | p.2 < c p.1} = Iio (c t) := by
  ext; simp

/-- The iterated integral over the slices `T t = Prod.mk t ⁻¹' S` of a measurable set
`S ⊆ ℝ × ℝ` is the set integral over `S`. -/
theorem integral_integral_slices_eq {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {T : ℝ → Set ℝ} (hT : ∀ t, Prod.mk t ⁻¹' S = T t) {F : ℝ × ℝ → ℝ} (hF : IntegrableOn F S) :
    ∫ t, ∫ x in T t, F (t, x) = ∫ p in S, F p := by
  rw [Measure.volume_eq_prod, setIntegral_eq_integral_setIntegral_prodMk_left F hS
    (by rwa [← Measure.volume_eq_prod])]
  simp_rw [hT]

/-- The integrals over the slices `T t = Prod.mk t ⁻¹' S` of a measurable set `S ⊆ ℝ × ℝ` of a
function integrable on `S` form an integrable function of `t`. -/
theorem integrable_integral_slices {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {T : ℝ → Set ℝ} (hT : ∀ t, Prod.mk t ⁻¹' S = T t) {F : ℝ × ℝ → ℝ} (hF : IntegrableOn F S) :
    Integrable fun t ↦ ∫ x in T t, F (t, x) := by
  have hF' : IntegrableOn F S ((volume : Measure ℝ).prod volume) := by
    rwa [← Measure.volume_eq_prod]
  simpa only [hT] using hF'.integrable_setIntegral_prodMk_left hS

/-! ### The time derivative, after straightening the curve -/

/-- After the shear `(t, y) ↦ (t, y + s t)`, the time derivative of `g` integrated over a fixed
set of `y` and then over all times is minus the integral of `s'(t)` times the space derivative:
the time derivative of `t ↦ g (t, y + s t)` is `∂ₜg + s'(t) ∂ₓg`, and its time integral
vanishes. -/
theorem integral_integral_fderiv_fst_comp_shear (hs : ContDiff ℝ 1 s)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (S : Set ℝ) :
    ∫ t, ∫ y in S, fderiv ℝ g (t, y + s t) (1, 0) =
      -∫ t, deriv s t * ∫ y in S, fderiv ℝ g (t, y + s t) (0, 1) := by
  have hsc := hs.continuous
  have := hs.continuous_deriv le_rfl
  have := hg.continuous_fderiv one_ne_zero
  have hprod {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F) :
      Integrable F ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hF.integrable_of_hasCompactSupport hFc
  have hint_res {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F) :
      Integrable fun t ↦ ∫ y in S, F (t, y) :=
    ((hprod hF hFc).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
  set D : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g (p.1, p.2 + s p.1) (1, deriv s p.1)
  set K : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g (p.1, p.2 + s p.1) (0, 1)
  have hDc : Continuous D := by fun_prop
  have hKc : Continuous K := by fun_prop
  have hDs : HasCompactSupport D :=
    hgc.of_shear hsc fun p hp ↦ by simp [D, fderiv_of_notMem_tsupport ℝ hp]
  have hKs : HasCompactSupport K :=
    hgc.of_shear hsc fun p hp ↦ by simp [K, fderiv_of_notMem_tsupport ℝ hp]
  have hzero (y : ℝ) : ∫ t, D (t, y) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t ↦ g (t, y + s t))
      (fun t ↦ (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk ((hs.differentiable one_ne_zero t).hasDerivAt.const_add y)))
      ((hDc.comp (.prodMk_left y)).integrable_of_hasCompactSupport (hDs.comp_prodMk_left y))
      ((hg.continuous.comp (by fun_prop : Continuous fun t ↦ (t, y + s t)))
        |>.integrable_of_hasCompactSupport ((hgc.of_shear (F := fun p ↦
          g (p.1, p.2 + s p.1)) hsc fun p hp ↦ image_eq_zero_of_notMem_tsupport hp)
          |>.comp_prodMk_left y))
  have hslice (t : ℝ) : ∫ y in S, fderiv ℝ g (t, y + s t) (1, 0) =
      (∫ y in S, D (t, y)) - deriv s t * ∫ y in S, K (t, y) := by
    rw [← integral_const_mul, ← integral_sub
      (f := fun y ↦ D (t, y)) (g := fun y ↦ deriv s t * K (t, y))
      ((hDc.comp (.prodMk_right t)).integrable_of_hasCompactSupport
        (hDs.comp_prodMk_right t)).integrableOn
      (((hKc.comp (.prodMk_right t)).integrable_of_hasCompactSupport
        (hKs.comp_prodMk_right t)).const_mul _).integrableOn]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hv : ((1 : ℝ), deriv s t) = ((1 : ℝ), (0 : ℝ)) + deriv s t • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    simp only [D, K, hv, map_add, map_smul, smul_eq_mul]; ring
  have hDK : Integrable fun t ↦ deriv s t * ∫ y in S, K (t, y) := by
    simp_rw [← integral_const_mul]
    exact hint_res (F := fun p ↦ deriv s p.1 * K p) (by fun_prop) hKs.mul_left
  have hswap : ∫ t, ∫ y in S, D (t, y) = 0 := by
    rw [integral_integral_swap ((hprod hDc hDs).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self))]
    simp [hzero]
  simp_rw [hslice]
  rw [integral_sub (hint_res hDc hDs) hDK, hswap, zero_sub]

/-- The time derivative integrated to the right of the curve is the trace on the curve weighted by
the speed: `∫ₜ ∫_{x > s t} ∂ₜg = ∫ₜ s'(t) g(t, s t)`. -/
theorem integral_integral_Ioi_fderiv_fst (hs : ContDiff ℝ 1 s) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    ∫ t, ∫ x in Ioi (s t), fderiv ℝ g (t, x) (1, 0) = ∫ t, deriv s t * g (t, s t) := by
  have htr (t : ℝ) (v : ℝ × ℝ) :
      ∫ x in Ioi (s t), fderiv ℝ g (t, x) v = ∫ y in Ioi 0, fderiv ℝ g (t, y + s t) v := by
    simpa [zero_add] using (integral_comp_add_right_Ioi (fun x ↦ fderiv ℝ g (t, x) v) 0 (s t)).symm
  simp_rw [htr, integral_integral_fderiv_fst_comp_shear hs hg hgc, ← htr,
    hgc.integral_Ioi_fderiv_snd hg, ← integral_neg]
  simp

/-! ### Integrals along the curve -/

section Curve

variable {W : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}

/-- A function continuous on `S` containing the points of the curve in `W`, multiplied by the
trace of a continuous compactly supported `φ` with `tsupport φ ⊆ W`, is integrable. -/
theorem integrable_curve_mul (hs : Continuous s) {c : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hc : ContinuousOn c S) (hS : ∀ t, (t, s t) ∈ W → (t, s t) ∈ S)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
    Integrable fun t ↦ c (t, s t) * φ (t, s t) := by
  have hγ : Continuous fun t ↦ (t, s t) := by fun_prop
  simpa [smul_eq_mul] using (hφ.comp hγ).integrable_smul_of_continuousOn
    (U := (fun t ↦ (t, s t)) ⁻¹' S)
    (hφc.of_graph (s := s) fun _ ht ↦
      image_eq_zero_of_notMem_tsupport (f := φ) ht)
    ((tsupport_comp_subset_preimage φ hγ).trans fun t ht ↦ hS t (hφW ht))
    (hc.comp hγ.continuousOn fun _ ht ↦ ht)

/-- Passing to the limit `ε → 0⁺` in an integral over `x > s t + ε`. -/
theorem tendsto_integral_integral_Ioi_add (hs : Continuous s) {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F {p | s p.1 < p.2}) :
    Tendsto (fun ε ↦ ∫ t, ∫ x in Ioi (s t + ε), F (t, x)) (𝓝[>] 0)
      (𝓝 (∫ t, ∫ x in Ioi (s t), F (t, x))) := by
  let S : Set (ℝ × ℝ) := {p | s p.1 < p.2}
  let Sε (ε : ℝ) : Set (ℝ × ℝ) := {p | s p.1 + ε < p.2}
  have hS : MeasurableSet S := (isOpen_lt (hs.comp continuous_fst) continuous_snd).measurableSet
  have hSε (ε : ℝ) : MeasurableSet (Sε ε) :=
    (isOpen_lt ((hs.comp continuous_fst).add continuous_const) continuous_snd).measurableSet
  have hsub {ε : ℝ} (hε : 0 < ε) : Sε ε ⊆ S := fun p hp ↦ by dsimp [S, Sε] at hp ⊢; linarith
  have hφ : AECover (volume.restrict S) (𝓝[>] 0) Sε :=
    aecover_restrict_of_ae_imp hS (ae_of_all _ fun p (hp : s p.1 < p.2) ↦ by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hp)] with ε hε
      simp only [Sε, mem_ofPred_eq]
      linarith [hε.2]) hSε
  rw [integral_integral_slices_eq hS (prodMk_preimage_setOf_lt_snd s) hF]
  refine (hφ.integral_tendsto_of_countably_generated hF).congr'
    (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  rw [Measure.restrict_restrict (hSε ε), inter_eq_left.2 (hsub hε)]
  exact (integral_integral_slices_eq (hSε ε) (prodMk_preimage_setOf_lt_snd (s · + ε))
    (hF.mono_set (hsub hε))).symm

/-- Passing to the limit `ε → 0⁺` in the integral of `c φ` along the shifted curve
`x = s t + ε`, for `c` continuous on `W ∩ {x ≥ s t}` and a continuous compactly supported `φ` with
`tsupport φ ⊆ W`. -/
theorem tendsto_integral_curve_add (hs : Continuous s) {c : ℝ × ℝ → ℝ}
    (hc : ContinuousOn c (W ∩ {p | s p.1 ≤ p.2})) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφW : tsupport φ ⊆ W) :
    Tendsto (fun ε ↦ ∫ t, c (t, s t + ε) * φ (t, s t + ε)) (𝓝[>] 0)
      (𝓝 (∫ t, c (t, s t) * φ (t, s t))) := by
  let H : Set (ℝ × ℝ) := {p | s p.1 ≤ p.2}
  -- `c φ` is continuous on the closed right side: by `hc` inside `W`, and because `φ` vanishes
  -- on `H \ W` and near every point off its support.
  have hcφ : ContinuousOn (fun q ↦ c q * φ q) H := fun q hq ↦ by
    by_cases hqφ : q ∈ tsupport φ
    · refine (continuousWithinAt_union.2 ⟨?_, ?_⟩).mono (inter_union_sdiff H W).ge
      · exact ((hc q ⟨hφW hqφ, hq⟩).mono fun x (hx : x ∈ H ∩ W) ↦ ⟨hx.2, hx.1⟩).mul
          hφ.continuousWithinAt
      · refine (continuousWithinAt_const.mul hφ.continuousWithinAt).congr (fun x hx ↦ ?_) rfl
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (hφW h)]
    · have h0 : φ =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.1 hqφ
      exact ((continuousAt_const (y := (0 : ℝ))).congr
        (h0.mono fun x (hx : φ x = 0) ↦ by simp [hx])).continuousWithinAt
  have hcont := continuousOn_integral_of_compact_support (μ := volume)
    (f := fun ε t ↦ c (t, s t + ε) * φ (t, s t + ε)) (s := Ici 0)
    (hφc.isCompact.image continuous_fst)
    (hcφ.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2, s p.2 + p.1)).continuousOn
      fun p hp ↦ show s p.2 ≤ s p.2 + p.1 by linarith [mem_Ici.1 hp.1])
    fun ε t _ ht ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht ⟨_, h, rfl⟩, mul_zero]
  simpa only [add_zero] using
    (hcont 0 (mem_Ici.2 le_rfl)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

end Curve

end TauCeti
