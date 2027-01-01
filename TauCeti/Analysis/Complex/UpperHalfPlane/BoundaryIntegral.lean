/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ExtendFrom
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Limits of integrals over horizontal lines

Let `u` be continuous on the open upper half-plane `ℂ₊`, with a limit `g(x)` at every real point
`x`. Then `∫ φ(x) u(x + iy) dx → ∫ φ(x) g(x) dx` as `y → 0⁺` for every continuous compactly
supported `φ` (`ContinuousOn.tendsto_integral_smul_add_mul_I`). No bound on `u` is assumed: `u`
extends continuously to the closed half-plane, so it is bounded near the support of `φ`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

/-- If `u` is continuous on the upper half-plane and tends to `g(x)` at every real point `x`, then
`∫ φ(x) u(x + iy) dx → ∫ φ(x) g(x) dx` as `y → 0⁺` for continuous compactly supported `φ`. -/
theorem _root_.ContinuousOn.tendsto_integral_smul_add_mul_I {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℂ → E} {g : ℝ → E} (hu : ContinuousOn u upperHalfPlaneSet)
    (hg : ∀ x : ℝ, Tendsto u (𝓝[upperHalfPlaneSet] x) (𝓝 (g x))) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    Tendsto (fun y : ℝ ↦ ∫ x : ℝ, φ x • u (x + y * I)) (𝓝[>] 0) (𝓝 (∫ x : ℝ, φ x • g x)) := by
  -- `v` extends `u` continuously to the closed half-plane
  set v : ℂ → E := extendFrom upperHalfPlaneSet u
  have hcl (x : ℝ) : (x : ℂ) ∈ closure upperHalfPlaneSet :=
    mem_closure_iff_nhdsWithin_neBot.2 inferInstance
  have hreal {z : ℂ} (hz : 0 = z.im) : z = (z.re : ℂ) :=
    Complex.ext (ofReal_re z.re).symm (by rw [← hz, ofReal_im])
  have hv : ContinuousOn v {z | 0 ≤ z.im} := by
    refine continuousOn_extendFrom (fun z hz ↦ ?_) fun z hz ↦ ?_ <;>
      rcases (mem_ofPred.1 hz).eq_or_lt with hz | hz
    · exact hreal hz ▸ hcl z.re
    · exact subset_closure hz
    · exact ⟨g z.re, hreal hz ▸ hg z.re⟩
    · exact ⟨u z, hu z hz⟩
  have hF : ContinuousOn (fun y : ℝ ↦ ∫ x : ℝ, φ x • v (x + y * I)) (Ici 0) :=
    continuousOn_integral_of_compact_support hφc.isCompact
      ((hφ.comp continuous_snd).continuousOn.smul
        (hv.comp (by fun_prop) fun p hp ↦ by simpa using hp.1))
      fun y x _ hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have h := (hF 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  simp only [ofReal_zero, zero_mul, add_zero, v, extendFrom_eq (hcl _) (hg _)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact integral_congr_ae (.of_forall fun x ↦
    congrArg (φ x • ·) (extendFrom_extends hu _ (add_mul_I_mem_upperHalfPlaneSet x hy)))

end TauCeti
