/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Basic
import TauCeti.Topology.Algebra.Module.DilationExtension

/-!
# Meromorphic continuation along a contracting dilation

A two-sided matrix equation propagates a meromorphic solution from zero to the whole field.
-/

public section

open Filter Matrix Set Topology

namespace TauCeti

/-- A meromorphic matrix near zero satisfying a contracting two-sided dilation equation
extends entrywise to a meromorphic matrix on the whole field. -/
theorem exists_meromorphicAt_extension_of_eq_mul_comp_mul
    {𝕜 ι κ : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [Fintype κ]
    {q : 𝕜ˣ} (hq : ‖(q : 𝕜)‖ < 1)
    {l : 𝕜 → Matrix κ κ 𝕜} {r : 𝕜 → Matrix ι ι 𝕜} {f₀ : 𝕜 → Matrix κ ι 𝕜}
    (hl : ∀ z i j, _root_.MeromorphicAt (fun w ↦ l w i j) z)
    (hr : ∀ z i j, _root_.MeromorphicAt (fun w ↦ r w i j) z)
    (hf₀ : ∀ᶠ z in 𝓝 (0 : 𝕜), ∀ i j, _root_.MeromorphicAt (fun w ↦ f₀ w i j) z)
    (heq : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), f₀ z = l z * f₀ ((q : 𝕜) * z) * r z) :
    ∃ f : 𝕜 → Matrix κ ι 𝕜, f =ᶠ[𝓝 (0 : 𝕜)] f₀ ∧
      ∀ z i j, _root_.MeromorphicAt (fun w ↦ f w i j) z := by
  let a := (q : 𝕜)⁻¹
  have ha : 1 < ‖a‖ := by
    simpa [a, norm_inv] using (one_lt_inv₀ (norm_pos_iff.2 q.ne_zero)).2 hq
  classical
  -- The germ equation is punctured. Assign its value at the fixed point separately.
  let Φ (z : 𝕜) (M : Matrix κ ι 𝕜) := if z = 0 then f₀ 0 else l (a • z) * M * r (a • z)
  have heq' : ∀ᶠ z in 𝓝 (0 : 𝕜), f₀ (a • z) = Φ z (f₀ z) := by
    have ht : Tendsto (a • ·) (𝓝 (0 : 𝕜)) (𝓝 0) := by
      simpa using (continuous_const_smul a).continuousAt (x := (0 : 𝕜)).tendsto
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.1 heq)] with z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [Φ]
    have hz' : a • z ≠ 0 := smul_ne_zero (inv_ne_zero q.ne_zero) hz0
    simpa [Φ, hz0, a, smul_eq_mul, ← mul_assoc, q.ne_zero] using hz hz'
  obtain ⟨f, hf, hstep⟩ := TauCeti.exists_forall_comp_smul_eq_of_eventually ha Φ heq'
  have hstep' (z : 𝕜) (hz : z ≠ 0) : f z = l z * f ((q : 𝕜) * z) * r z := by
    simpa [Φ, mul_ne_zero q.ne_zero hz, a, smul_eq_mul, ← mul_assoc, q.ne_zero] using
      hstep ((q : 𝕜) * z)
  refine ⟨f, hf, TauCeti.forall_of_eventually_nhds_zero_of_forall_smul ha ?_ ?_⟩
  · filter_upwards [hf₀, hf.eventuallyEq_nhds] with z hz h i j
    exact (hz i j).congr (h.symm.filter_mono nhdsWithin_le_nhds |>.mono fun _ hw ↦
      congrArg (fun M ↦ M i j) hw)
  · intro z hz i j
    rcases eq_or_ne z 0 with rfl | hz0
    · simpa using hz i j
    have hqz : (q : 𝕜) * (a • z) = z := by simp [a, smul_eq_mul, q.ne_zero]
    have hcomp (k m) : _root_.MeromorphicAt (fun w ↦ f ((q : 𝕜) * w) k m) (a • z) :=
      _root_.MeromorphicAt.comp_analyticAt (hqz.symm ▸ hz k m) (by fun_prop)
    have hprod := (TauCeti.meromorphicAt_matrix_mul_apply
      (TauCeti.meromorphicAt_matrix_mul_apply (hl (a • z)) hcomp) (hr (a • z))) i j
    refine hprod.congr ?_
    exact (eventually_ne_nhdsWithin (smul_ne_zero (inv_ne_zero q.ne_zero) hz0)).mono fun w hw ↦
      congrArg (fun M ↦ M i j) (hstep' w hw).symm

end TauCeti
