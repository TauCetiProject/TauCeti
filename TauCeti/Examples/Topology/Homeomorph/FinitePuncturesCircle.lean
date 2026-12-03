/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Topology.Homeomorph.FinitePunctures

/-!
# The circle with two punctures: homeomorphisms need not extend

The extension theorem for finitely many punctures
(`TauCeti.existsUnique_homeomorph_extension`) assumes that every puncture has a basis of
compact neighbourhoods with connected deleted neighbourhoods. This file checks that the
hypothesis is needed. Remove `P = {1, -1}` from the circle: the complement is the two open arcs
`Im z > 0` and `Im z < 0`. The map that is the identity on the upper arc and reverses the lower
arc by `z ↦ -z⁻¹ = -conj z` is a homeomorphism of the complement, but it has no continuous
extension to the circle: approaching `1` along the upper arc its values tend to `1`, along the
lower arc they tend to `-1`. Hence the deleted neighbourhoods of `1` and `-1` are not connected.

## Main results

* `TauCeti.Examples.CircleTwoPunctures.arcReversal`: the homeomorphism of the complement.
* `TauCeti.Examples.CircleTwoPunctures.not_exists_continuous_extension`: it has no continuous
  extension to the circle.
* `TauCeti.Examples.CircleTwoPunctures.not_hasConnectedPunctureBasis`: `{1, -1}` has no
  connected puncture basis in the circle.
-/

public noncomputable section

open Complex Filter Set Topology

namespace TauCeti.Examples.CircleTwoPunctures

/-- The two punctures `1` and `-1` of the circle. -/
abbrev P : Set Circle := {1, -1}

/-- A point of the circle has imaginary part zero exactly when it is `1` or `-1`. -/
theorem im_eq_zero_iff (z : Circle) : (z : ℂ).im = 0 ↔ z ∈ P := by
  constructor
  · intro h
    have hn : (z : ℂ).re * (z : ℂ).re = 1 := by
      simpa [normSq_apply, h] using Circle.normSq_coe z
    rcases mul_self_eq_one_iff.mp hn with h1 | h1
    · exact .inl (Subtype.ext (Complex.ext (by simpa using h1) (by simpa using h)))
    · exact .inr (Subtype.ext (Complex.ext (by simpa using h1) (by simpa using h)))
  · rintro (rfl | rfl) <;> simp

/-- The reflection `z ↦ -z⁻¹ = -conj z`, which fixes the imaginary part and exchanges `1` and
`-1`. -/
abbrev reflect (z : Circle) : Circle := -z⁻¹

/-- The reflection preserves the imaginary part. -/
theorem im_reflect (z : Circle) : (reflect z : ℂ).im = (z : ℂ).im := by
  simp [reflect]

/-- The map on the complement: the identity on the upper arc, the reflection on the lower arc. -/
noncomputable def arcReversalFun (y : (Pᶜ : Set Circle)) : (Pᶜ : Set Circle) :=
  if ((y : Circle) : ℂ).im < 0 then
    ⟨reflect y, by
      rw [mem_compl_iff, ← im_eq_zero_iff, im_reflect, im_eq_zero_iff]
      exact y.property⟩
  else y

/-- The map reflects the lower arc and fixes the upper arc. -/
theorem coe_arcReversalFun (y : (Pᶜ : Set Circle)) :
    (arcReversalFun y : Circle) = if ((y : Circle) : ℂ).im < 0 then reflect y else y := by
  unfold arcReversalFun
  split_ifs <;> rfl

/-- The map is an involution. -/
theorem arcReversalFun_involutive : Function.Involutive arcReversalFun := by
  intro y
  apply Subtype.ext
  by_cases hy : ((y : Circle) : ℂ).im < 0
  · have h' : ((arcReversalFun y : Circle) : ℂ).im < 0 := by
      rw [coe_arcReversalFun]
      simp only [hy, ↓reduceIte, im_reflect]
    rw [coe_arcReversalFun]
    simp only [h', ↓reduceIte]
    rw [coe_arcReversalFun]
    simp only [hy, ↓reduceIte, reflect, inv_neg, inv_inv, neg_neg]
  · rw [coe_arcReversalFun, coe_arcReversalFun]
    simp only [hy, ↓reduceIte]

/-- The lower arc is clopen in the twice-punctured circle. -/
theorem isClopen_lowerArc : IsClopen {y : (Pᶜ : Set Circle) | ((y : Circle) : ℂ).im < 0} := by
  have hc : Continuous fun y : (Pᶜ : Set Circle) ↦ ((y : Circle) : ℂ).im := by fun_prop
  refine ⟨?_, isOpen_lt hc continuous_const⟩
  have : {y : (Pᶜ : Set Circle) | ((y : Circle) : ℂ).im < 0} =
      {y : (Pᶜ : Set Circle) | ((y : Circle) : ℂ).im ≤ 0} := by
    ext y
    have hne : ((y : Circle) : ℂ).im ≠ 0 := fun h ↦ y.property ((im_eq_zero_iff _).mp h)
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h hne⟩
  rw [this]
  exact isClosed_le hc continuous_const

/-- The map is continuous, the two arcs being clopen. -/
theorem continuous_arcReversalFun : Continuous arcReversalFun := by
  unfold arcReversalFun
  refine continuous_if (fun a ha ↦ ?_) (by fun_prop) continuous_id.continuousOn
  rw [isClopen_lowerArc.frontier_eq] at ha
  exact ha.elim

/-- **Reversing one arc.** The homeomorphism of the twice-punctured circle that is the identity
on the upper arc and reverses the lower arc. -/
noncomputable def arcReversal : (Pᶜ : Set Circle) ≃ₜ (Pᶜ : Set Circle) where
  toEquiv := arcReversalFun_involutive.toPerm _
  continuous_toFun := continuous_arcReversalFun
  continuous_invFun := continuous_arcReversalFun

/-- The image of a point of the complement under `arcReversal`. -/
theorem coe_arcReversal_apply (y : (Pᶜ : Set Circle)) :
    (arcReversal y : Circle) = if ((y : Circle) : ℂ).im < 0 then reflect y else y :=
  coe_arcReversalFun y

/-- **The hypothesis of the extension theorem is needed.** `arcReversal` has no continuous
extension to the circle. -/
theorem not_exists_continuous_extension :
    ¬ ∃ F : Circle → Circle, Continuous F ∧ ∀ y : (Pᶜ : Set Circle), F y = arcReversal y := by
  rintro ⟨F, hF, hext⟩
  have hlim : Tendsto (fun t ↦ F (Circle.exp t)) (𝓝 0) (𝓝 (F 1)) := by
    simpa [Function.comp_def] using (hF.comp Circle.exp.continuous).tendsto 0
  have hmem : ∀ t : ℝ, Real.sin t ≠ 0 → Circle.exp t ∈ (Pᶜ : Set Circle) := fun t ht h ↦
    ht (by simpa [Circle.coe_exp, exp_mul_I, ← ofReal_cos, ← ofReal_sin] using
      (im_eq_zero_iff _).mpr h)
  have him : ∀ t : ℝ, ((Circle.exp t : Circle) : ℂ).im = Real.sin t := fun t ↦ by
    simp [Circle.coe_exp, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  -- along the upper arc
  have hup : F 1 = 1 := by
    have hev : (fun t ↦ F (Circle.exp t)) =ᶠ[𝓝[>] 0] fun t ↦ Circle.exp t := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
      have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
      rw [show Circle.exp t = ((⟨Circle.exp t, hmem t hs.ne'⟩ : (Pᶜ : Set Circle)) : Circle)
        from rfl, hext, coe_arcReversal_apply]
      simp only [him, hs.not_gt, ↓reduceIte]
    have h1 : Tendsto (fun t ↦ Circle.exp t) (𝓝[>] 0) (𝓝 1) := by
      simpa using (Circle.exp.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ((hlim.mono_left nhdsWithin_le_nhds).congr' hev) h1
  -- along the lower arc
  have hdown : F 1 = -1 := by
    have hev : (fun t ↦ F (Circle.exp t)) =ᶠ[𝓝[<] 0] fun t ↦ reflect (Circle.exp t) := by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr Real.pi_pos)] with t ht
      have hs := Real.sin_neg_of_neg_of_neg_pi_lt ht.2 ht.1
      rw [show Circle.exp t = ((⟨Circle.exp t, hmem t hs.ne⟩ : (Pᶜ : Set Circle)) : Circle)
        from rfl, hext, coe_arcReversal_apply]
      simp only [him, hs, ↓reduceIte]
    have h1 : Tendsto (fun t ↦ reflect (Circle.exp t)) (𝓝[<] 0) (𝓝 (-1)) := by
      have := ((continuous_neg.comp continuous_inv).comp
        Circle.exp.continuous).tendsto 0
      simpa [Function.comp_def, reflect] using this.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ((hlim.mono_left nhdsWithin_le_nhds).congr' hev) h1
  have h1 := congrArg (fun z : Circle ↦ (z : ℂ).re) (hup.symm.trans hdown)
  norm_num at h1

/-- **The punctured neighbourhoods are disconnected.** The two points `1` and `-1` of the circle
have no basis of compact neighbourhoods with connected deleted neighbourhoods: otherwise
`arcReversal` would extend by `TauCeti.existsUnique_homeomorph_extension`. -/
theorem not_hasConnectedPunctureBasis : ¬ HasConnectedPunctureBasis P := by
  intro h
  obtain ⟨e, he, -⟩ := existsUnique_homeomorph_extension (Set.toFinite P) h arcReversal
  exact not_exists_continuous_extension ⟨e, e.continuous, he⟩

end TauCeti.Examples.CircleTwoPunctures
