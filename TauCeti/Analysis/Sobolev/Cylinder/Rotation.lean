/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Rotation of the cylinder acts isometrically on `W^{1,p}`

The Sobolev space `W^{1,p}(ℝ × S¹, V)` of the cylinder (`TauCeti.CylinderSobolev.W1p`) is the
closure of the `Lᵖ` jets of test sections on the strip `ℝ × [0, 1]`, a fundamental domain of the
cylinder. Its norm does not single out a compact piece in the direction `s`
(`TauCeti.StripSobolev.translate`); this file shows that it does not single out a seam in the
direction `t` either. Rotating the circle by `a` reads a section at `(s, t + a)`; on the
fundamental domain, a point `(s, t)` is sent to `(s, fract (t + a))`
(`TauCeti.CylinderSobolev.rotateStripMap`), which preserves the strip measure
(`TauCeti.CylinderSobolev.measurePreserving_rotateStripMap`): it is a translation of each of the
two pieces into which the line `t = 1 - fract a` cuts the strip.

Composition with this map is a linear isometric equivalence of `Lᵖ` of the strip
(`TauCeti.CylinderSobolev.rotateLp`), with `rotateLp a ∘ rotateLp b = rotateLp (a + b)` and
inverse `rotateLp (-a)`. A test section `ξ` has period one in `t`, and so does its jet, so the
rotation of its jet is the jet of the rotated test section `ξ (·, · + a)`
(`TauCeti.CylinderSobolev.rotateLp_jetLp`). Hence the rotation preserves `W^{1,p}` and restricts
to a linear isometric equivalence of it (`TauCeti.CylinderSobolev.rotate`). A norm built from
one fixed compact chart of the circle would not be invariant in this way.

## Main definitions

* `TauCeti.CylinderSobolev.rotateStripMap a`: the rotation by `a`, read on the strip.
* `TauCeti.CylinderSobolev.rotateLp a`: the rotation by `a` on `Lᵖ` of the strip.
* `TauCeti.CylinderSobolev.rotate a`: the rotation by `a` on `W^{1,p}(ℝ × S¹, V)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti.CylinderSobolev

open StripSobolev (jet stripMeasure stripMeasure_eq_prod stripMeasure_eq_restrict_univ_prod_Ico
  jetLp coeFn_jetLp jetLp_mem_jetClosure jetClosure_subset_of_isClosed isClosed_jetClosure
  coe_toJetClosure jet_comp_add_right)

/-! ### The rotation on the strip -/

/-- The rotation of the cylinder by `a`, read on the fundamental domain `ℝ × [0, 1)`:
`(s, t) ↦ (s, fract (t + a))`. -/
def rotateStripMap (a : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, Int.fract (z.2 + a))

@[simp]
theorem rotateStripMap_apply (a : ℝ) (z : ℝ × ℝ) :
    rotateStripMap a z = (z.1, Int.fract (z.2 + a)) :=
  (rfl)

/-- The rotation of the cylinder preserves the strip measure: on `t`, `t ↦ t + a` carries
Lebesgue measure on `(0, 1]` to that on `(a, a + 1]`, which the fractional part carries to
Lebesgue measure on `[0, 1)`. -/
theorem measurePreserving_rotateStripMap (a : ℝ) :
    MeasurePreserving (rotateStripMap a) stripMeasure stripMeasure := by
  have h₁ : MeasurePreserving (· + a) (volume.restrict (Ioc 0 1))
      (volume.restrict (Ioc a (a + 1))) := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) a).restrict_preimage
      (measurableSet_Ioc (a := a) (b := a + 1))
    rwa [preimage_add_const_Ioc, sub_self, add_sub_cancel_left] at h
  have h₂ := (TauCeti.measurePreserving_fract_restrict_Ioc a).comp h₁
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ico_ae_eq_Icc] at h₂
  rw [stripMeasure_eq_prod]
  exact (MeasurePreserving.id volume).prod h₂

/-- Rotating by `b`, then by `a`, is rotating by `b + a`. -/
theorem rotateStripMap_rotateStripMap (a b : ℝ) (z : ℝ × ℝ) :
    rotateStripMap a (rotateStripMap b z) = rotateStripMap (b + a) z := by
  simp only [rotateStripMap_apply, Prod.mk.injEq, true_and]
  rw [add_comm (Int.fract _), Int.fract_add_fract]
  ring_nf

/-- On the fundamental domain, rotating by `0` is the identity almost everywhere. -/
theorem rotateStripMap_zero_ae_eq : rotateStripMap 0 =ᵐ[stripMeasure] id := by
  rw [stripMeasure_eq_restrict_univ_prod_Ico]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ico)] with z hz
  simp [Int.fract_eq_self.2 hz.2]

/-! ### The rotation on `Lᵖ` of the strip -/

section Lp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The rotation of the cylinder by `a` on `Lᵖ` of the strip, `x ↦ x (·, fract (· + a))`, as a
linear isometric equivalence with inverse the rotation by `-a`
(`TauCeti.CylinderSobolev.rotateLp_symm`). -/
def rotateLp (a : ℝ) : Lp E p stripMeasure ≃ₗᵢ[ℝ] Lp E p stripMeasure :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_rotateStripMap a)
    (measurePreserving_rotateStripMap (-a)) <| by
      filter_upwards [rotateStripMap_zero_ae_eq] with z hz
      rw [Function.comp_apply, rotateStripMap_rotateStripMap, neg_add_cancel, hz]

/-- `rotateLp a` is the composition with `rotateStripMap a`. -/
theorem rotateLp_apply (a : ℝ) (x : Lp E p stripMeasure) :
    rotateLp a x = Lp.compMeasurePreserving _ (measurePreserving_rotateStripMap a) x :=
  Lp.compMeasurePreservingₗᵢEquiv_apply ℝ _ _ _ x

/-- The rotation of an `Lᵖ` class is represented by the rotation of its representative. -/
theorem coeFn_rotateLp (a : ℝ) (x : Lp E p stripMeasure) :
    rotateLp a x =ᵐ[stripMeasure] fun z ↦ x (z.1, Int.fract (z.2 + a)) := by
  rw [rotateLp_apply]
  exact Lp.coeFn_compMeasurePreserving _ _

/-- Rotating by `b`, then by `a`, is rotating by `a + b`. -/
@[simp]
theorem rotateLp_rotateLp (a b : ℝ) (x : Lp E p stripMeasure) :
    rotateLp a (rotateLp b x) = rotateLp (a + b) x := by
  refine Lp.ext ?_
  filter_upwards [coeFn_rotateLp a (rotateLp b x), coeFn_rotateLp (a + b) x,
    (measurePreserving_rotateStripMap a).quasiMeasurePreserving.ae_eq_comp
      (coeFn_rotateLp b x)] with z h₁ h₂ h₃
  simp only [Function.comp_apply, rotateStripMap_apply] at h₃
  rw [h₁, h₂, h₃, add_comm (Int.fract _), Int.fract_add_fract]
  ring_nf

/-- Rotating by `0` is the identity. -/
@[simp]
theorem rotateLp_zero (x : Lp E p stripMeasure) : rotateLp 0 x = x := by
  refine Lp.ext ?_
  filter_upwards [coeFn_rotateLp 0 x, rotateStripMap_zero_ae_eq] with z h₁ h₂
  rw [h₁, ← rotateStripMap_apply, h₂, id]

/-- The inverse of rotating by `a` is rotating by `-a`. -/
@[simp]
theorem rotateLp_symm (a : ℝ) : (rotateLp (E := E) (p := p) a).symm = rotateLp (-a) :=
  LinearIsometryEquiv.ext fun x ↦ (LinearIsometryEquiv.symm_apply_eq _).2 <| by
    rw [rotateLp_rotateLp, add_neg_cancel, rotateLp_zero]

end Lp

/-! ### The rotation on `W^{1,p}` -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ξ : ℝ × ℝ → V}

/-- A test section rotated by `a`, `ξ (·, · + a)`, is a test section. -/
theorem comp_add_snd_mem_testSection (hξ : ξ ∈ testSection V) (a : ℝ) :
    (fun z ↦ ξ (z + (0, a))) ∈ testSection V := by
  obtain ⟨hξ2, hξper, R, hR⟩ := mem_testSection_iff.1 hξ
  refine mem_testSection_iff.2 ⟨hξ2.comp (contDiff_id.add contDiff_const), fun s t ↦ ?_, R,
    fun s t hs ↦ ?_⟩
  · simp only [Prod.mk_add_mk, add_zero]
    rw [add_right_comm]
    exact hξper s (t + a)
  · simpa using hR s (t + a) hs

/-- The jet of a map of period one in `t` is unchanged when `t` is replaced by its fractional
part. -/
theorem jet_fract_of_periodic (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (s t : ℝ) :
    jet ξ (s, Int.fract t) = jet ξ (s, t) := by
  have hper : Function.Periodic (fun t ↦ jet ξ (s, t)) 1 := jet_add_one_of_periodic hξp s
  have h := hper.sub_int_mul_eq ⌊t⌋ (x := t)
  rwa [mul_one, Int.self_sub_floor] at h

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (p) in
/-- The rotation of the `Lᵖ` jet of a test section is the `Lᵖ` jet of the rotated test
section. -/
theorem rotateLp_jetLp (a : ℝ) (ξ : testSection V) :
    rotateLp a (jetLp p (testSection V) ξ) =
      jetLp p (testSection V) ⟨_, comp_add_snd_mem_testSection ξ.property a⟩ := by
  have hper := (mem_testSection_iff.1 ξ.property).2.1
  refine Lp.ext_iff.2 ?_
  filter_upwards [coeFn_rotateLp a (jetLp p (testSection V) ξ),
    (measurePreserving_rotateStripMap a).quasiMeasurePreserving.ae_eq_comp (coeFn_jetLp p ξ),
    coeFn_jetLp p ⟨_, comp_add_snd_mem_testSection ξ.property a⟩] with z h₁ h₂ h₃
  simp only [Function.comp_apply, rotateStripMap_apply] at h₂
  rw [h₁, h₃, jet_comp_add_right, h₂, jet_fract_of_periodic hper]
  congr 1
  ext <;> simp

/-- Rotation maps `W^{1,p}` of the cylinder into itself. -/
theorem rotateLp_mem_W1p (a : ℝ) {f : Lp (V × V × V) p stripMeasure} (hf : f ∈ W1p V p) :
    rotateLp a f ∈ W1p V p := by
  have h : (W1p V p : Set (Lp (V × V × V) p stripMeasure)) ⊆ rotateLp a ⁻¹' W1p V p :=
    jetClosure_subset_of_isClosed
      ((isClosed_jetClosure p (testSection V)).preimage (rotateLp a).continuous) <| by
      rintro _ ⟨ξ, rfl⟩
      rw [mem_preimage, rotateLp_jetLp]
      exact jetLp_mem_jetClosure _
  exact h hf

/-- An `Lᵖ` jet lies in `W^{1,p}` of the cylinder exactly when its rotation does. -/
@[simp]
theorem rotateLp_mem_W1p_iff (a : ℝ) {f : Lp (V × V × V) p stripMeasure} :
    rotateLp a f ∈ W1p V p ↔ f ∈ W1p V p := by
  refine ⟨fun h ↦ ?_, rotateLp_mem_W1p a⟩
  simpa using rotateLp_mem_W1p (-a) h

variable (V p) in
/-- **Rotation of the cylinder on `W^{1,p}`.** The rotation by `a`, `x ↦ x (·, fract (· + a))` on
the strip, as a linear isometric equivalence of `W^{1,p}(ℝ × S¹, V)`. Its inverse is the rotation
by `-a` (`TauCeti.CylinderSobolev.rotate_symm`). -/
def rotate (a : ℝ) : W1p V p ≃ₗᵢ[ℝ] W1p V p :=
  ((rotateLp a).submoduleMap (W1p V p)).trans <|
    LinearIsometryEquiv.ofEq _ _ <| le_antisymm
      (Submodule.map_le_iff_le_comap.2 fun _ ↦ rotateLp_mem_W1p a)
      fun f hf ↦ ⟨_, rotateLp_mem_W1p (-a) hf, by simp⟩

/-- Rotation on `W^{1,p}` is rotation of `Lᵖ` jets. -/
@[simp]
theorem coe_rotate (a : ℝ) (x : W1p V p) :
    (rotate V p a x : Lp (V × V × V) p stripMeasure) = rotateLp a x :=
  (rfl)

/-- The rotation of an element of `W^{1,p}` is represented by the rotation of its
representative. -/
theorem coeFn_rotate (a : ℝ) (x : W1p V p) :
    (rotate V p a x : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ (x : Lp (V × V × V) p stripMeasure) (z.1, Int.fract (z.2 + a)) :=
  coeFn_rotateLp a _

/-- The rotation of the jet of a test section is the jet of the rotated test section. -/
@[simp]
theorem rotate_toW1p (a : ℝ) (ξ : testSection V) :
    rotate V p a (toW1p p ξ) = toW1p p ⟨_, comp_add_snd_mem_testSection ξ.property a⟩ :=
  Subtype.ext <| by rw [coe_rotate, coe_toJetClosure, coe_toJetClosure, rotateLp_jetLp]

/-- Rotating by `b`, then by `a`, is rotating by `a + b`. -/
@[simp]
theorem rotate_rotate (a b : ℝ) (x : W1p V p) :
    rotate V p a (rotate V p b x) = rotate V p (a + b) x :=
  Subtype.ext <| by simp

/-- The inverse of the rotation by `a` on `W^{1,p}` is the rotation by `-a`. -/
@[simp]
theorem rotate_symm (a : ℝ) : (rotate V p a).symm = rotate V p (-a) :=
  LinearIsometryEquiv.ext fun x ↦ (rotate V p a).symm_apply_eq.2 <| Subtype.ext <| by simp

end TauCeti.CylinderSobolev
