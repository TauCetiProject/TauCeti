/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Reflection
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.MeasureTheory.Group.Measure

/-!
# Point reflections of the cylinder act isometrically on `W^{1,p}`

The point reflection `r(s, t) = (a - s, 1 - t)` maps the fundamental domain `ℝ × [0, 1]` of the
cylinder `ℝ × S¹` onto itself, and on the cylinder it is `(s, t) ↦ (a - s, -t)`. It exchanges the
two ends. The derivatives of `ξ ∘ r` are `-(∂s ξ) ∘ r` and `-(∂t ξ) ∘ r`, so on `Lᵖ` jets of the
strip the reflection of sections is the involution `TauCeti.ConformalSobolev.reflectionJetLp`,
which is stated for an arbitrary set invariant under a point reflection. The reflection of a test
section of the cylinder is a test section, so this involution preserves the Sobolev space
`W^{1,p}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.W1p`), and restricts to a linear isometric
equivalence of it.

## Main definitions

* `TauCeti.CylinderSobolev.reflection a`: the reflection `ξ ↦ ξ ∘ r` on `W^{1,p}(ℝ × S¹, V)`.

## Main results

* `TauCeti.CylinderSobolev.reflectionJetLp_jetLp`: the reflection of the `Lᵖ` jet of a test section
  is the `Lᵖ` jet of the reflected test section.
* `TauCeti.CylinderSobolev.reflectionJetLp_mem_W1p`: the reflection preserves `W^{1,p}`.
* `TauCeti.CylinderSobolev.continuousValue_reflection`: for `2 < p < ∞`, the continuous
  representative of the reflection of an element is the reflection of its continuous representative.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CylinderSobolev

open ConformalSobolev (jetReflection reflectionJetLp coeFn_reflectionJetLp)
open StripSobolev (jet jet_apply stripMeasure jetLp coeFn_jetLp jetLp_mem_jetClosure
  jetClosure_subset_of_isClosed isClosed_jetClosure coe_toJetClosure)

/-- The point reflection `(s, t) ↦ (a - s, 1 - t)` maps the strip `ℝ × [0, 1]` onto itself. -/
theorem const_sub_mem_univ_prod_Icc_iff (a : ℝ) (z : ℝ × ℝ) :
    (a, 1) - z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ↔ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
  simp [and_comm]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ξ : ℝ × ℝ → V}

/-- The reflection `(s, t) ↦ ξ (a - s, 1 - t)` of a test section is a test section. -/
theorem comp_const_sub_mem_testSection (hξ : ξ ∈ testSection V) (a : ℝ) :
    (fun z ↦ ξ ((a, 1) - z)) ∈ testSection V := by
  obtain ⟨hξ2, hξper, R, hR⟩ := mem_testSection_iff.1 hξ
  refine mem_testSection_iff.2 ⟨hξ2.comp (contDiff_const.sub contDiff_id), fun s t ↦ ?_, R + |a|,
    fun s t hs ↦ hR _ _ ?_⟩
  · have h := hξper (a - s) (1 - (t + 1))
    rw [sub_add_eq_add_sub, add_sub_add_right_eq_sub] at h
    exact h.symm
  · have := abs_sub_abs_le_abs_sub s a
    rw [abs_sub_comm] at this
    linarith

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (p) in
/-- The reflection of the `Lᵖ` jet of a test section is the `Lᵖ` jet of the reflected test
section. -/
theorem reflectionJetLp_jetLp (a : ℝ) (ξ : testSection V) :
    reflectionJetLp V (a, 1) p (const_sub_mem_univ_prod_Icc_iff a) (jetLp p (testSection V) ξ) =
      jetLp p (testSection V) ⟨_, comp_const_sub_mem_testSection ξ.property a⟩ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reflectionJetLp (a, 1) (const_sub_mem_univ_prod_Icc_iff a)
      (jetLp p (testSection V) ξ),
    (volume.measurePreserving_sub_left_restrict (a, 1)
      (const_sub_mem_univ_prod_Icc_iff a)).quasiMeasurePreserving.ae_eq_comp (coeFn_jetLp p ξ),
    coeFn_jetLp p ⟨_, comp_const_sub_mem_testSection ξ.property a⟩] with z h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃]
  simp [jet_apply, fderiv_comp_const_sub]

/-- The reflection of `Lᵖ` jets maps `W^{1,p}` of the cylinder into itself. -/
theorem reflectionJetLp_mem_W1p (a : ℝ) {f : Lp (V × V × V) p stripMeasure} (hf : f ∈ W1p V p) :
    reflectionJetLp V (a, 1) p (const_sub_mem_univ_prod_Icc_iff a) f ∈ W1p V p := by
  have h : (W1p V p : Set (Lp (V × V × V) p stripMeasure)) ⊆
      reflectionJetLp V (a, 1) p (const_sub_mem_univ_prod_Icc_iff a) ⁻¹' W1p V p :=
    jetClosure_subset_of_isClosed ((isClosed_jetClosure p (testSection V)).preimage
      (reflectionJetLp V (a, 1) p (const_sub_mem_univ_prod_Icc_iff a)).continuous) <| by
      rintro _ ⟨ξ, rfl⟩
      rw [mem_preimage, reflectionJetLp_jetLp]
      exact jetLp_mem_jetClosure _
  exact h hf

variable (V p) in
/-- **The point reflection of the cylinder on `W^{1,p}`.** The reflection `ξ ↦ ξ (a - ·, 1 - ·)`, as
a linear isometric equivalence of `W^{1,p}(ℝ × S¹, V)`. It is an involution
(`TauCeti.CylinderSobolev.reflection_symm`). -/
def reflection (a : ℝ) : W1p V p ≃ₗᵢ[ℝ] W1p V p :=
  ((reflectionJetLp V (a, 1) p (const_sub_mem_univ_prod_Icc_iff a)).submoduleMap (W1p V p)).trans <|
    LinearIsometryEquiv.ofEq _ _ <| le_antisymm
      (Submodule.map_le_iff_le_comap.2 fun _ ↦ reflectionJetLp_mem_W1p a)
      fun f hf ↦ ⟨_, reflectionJetLp_mem_W1p a hf, by simp⟩

/-- The reflection on `W^{1,p}` is the reflection of `Lᵖ` jets. -/
@[simp]
theorem coe_reflection (a : ℝ) (x : W1p V p) :
    (reflection V p a x : Lp (V × V × V) p stripMeasure) =
      reflectionJetLp V (a, 1) p (const_sub_mem_univ_prod_Icc_iff a) x :=
  (rfl)

/-- The reflection on `W^{1,p}` is an involution. -/
@[simp]
theorem reflection_reflection (a : ℝ) (x : W1p V p) :
    reflection V p a (reflection V p a x) = x :=
  Subtype.ext (by simp)

/-- The reflection on `W^{1,p}` is its own inverse. -/
@[simp]
theorem reflection_symm (a : ℝ) : (reflection V p a).symm = reflection V p a :=
  LinearIsometryEquiv.ext fun x ↦ (LinearIsometryEquiv.symm_apply_eq _).2 (by simp)

/-- The reflection of the jet of a test section is the jet of the reflected test section. -/
@[simp]
theorem reflection_toW1p (a : ℝ) (ξ : testSection V) :
    reflection V p a (toW1p p ξ) = toW1p p ⟨_, comp_const_sub_mem_testSection ξ.property a⟩ :=
  Subtype.ext <| by rw [coe_reflection, coe_toJetClosure, coe_toJetClosure, reflectionJetLp_jetLp]

/-- **The Sobolev embedding commutes with point reflections**: the continuous representative of the
reflection of an element of `W1p V p` is the reflection of its continuous representative. As these
functions have period one in `t`, the reflection `(s, t) ↦ (a - s, 1 - t)` agrees with
`z ↦ (a, 0) - z` on them. -/
theorem continuousValue_reflection [CompleteSpace V] (hp : 2 < p) (hpt : p ≠ ∞) (a : ℝ)
    (x : W1p V p) (z : ℝ × ℝ) :
    continuousValue p (reflection V p a x) z = continuousValue p x ((a, 0) - z) := by
  have hz : (a, 1) - z = (a - z.1, -z.2 + 1) := by ext <;> simp [sub_eq_neg_add]
  have h : continuousValue p (reflection V p a x) z = continuousValue p x ((a, 1) - z) := by
    refine StripSobolev.jetClosure_induction (isClosed_eq
      ((continuous_eval_const_continuousValue z).comp (reflection V p a).continuous)
      (continuous_eval_const_continuousValue _)) (fun ξ ↦ ?_) x
    rw [reflection_toW1p, coe_continuousValue_toW1p hp hpt, coe_continuousValue_toW1p hp hpt]
  rw [h, hz, continuousValue_add_one hp hpt]
  congr 1
  ext <;> simp

end TauCeti.CylinderSobolev
