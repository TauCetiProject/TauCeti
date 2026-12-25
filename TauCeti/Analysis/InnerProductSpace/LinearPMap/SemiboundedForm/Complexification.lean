/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
import TauCeti.Analysis.InnerProductSpace.Complexification.CompleteSpace

/-!
# Complexification of semibounded forms

A semibounded form `q` on a subspace of a real inner product space `H` extends to the form

`q_ℂ (u + i u', v + i v') = q u v + q u' v' + i (q u v' - q u' v)`

on the complexification of its domain, a subspace of the Hilbert complexification of `H`. The form
`q_ℂ` has the lower bounds of `q`, and it is densely defined, respectively closed, exactly when `q`
is. If `q` is densely defined, the operator of `q_ℂ` is the complexification of the operator of `q`.

## Main definitions

* `TauCeti.SemiboundedForm.complexify`: the complexified form.
* `TauCeti.SemiboundedForm.complexifyFormSpaceEquiv`: the form space of `q_ℂ` is the Hilbert
  complexification of the form space of `q`.

## Main results

* `TauCeti.SemiboundedForm.isLowerBound_complexify_iff`: the lower bounds agree.
* `TauCeti.SemiboundedForm.isClosed_complexify_iff`: `q_ℂ` is closed exactly when `q` is.
* `TauCeti.SemiboundedForm.operator_complexify`: the operator of `q_ℂ` is the complexification of
  the operator of `q`.
-/

public section

noncomputable section

open TauCeti WithLp
open scoped InnerProductSpace

namespace TauCeti.SemiboundedForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q : SemiboundedForm ℝ H)

/-- The real part of a vector of the complexified form domain. -/
private def rePart : q.domain.complexifyL2 →ₗ[ℝ] q.domain where
  toFun z := ⟨z.val.ofLp.re, ((q.domain.mem_complexifyL2 _).1 z.property).1⟩
  map_add' _ _ := rfl
  map_smul' r z := Subtype.ext (by simp)

/-- The imaginary part of a vector of the complexified form domain. -/
private def imPart : q.domain.complexifyL2 →ₗ[ℝ] q.domain where
  toFun z := ⟨z.val.ofLp.im, ((q.domain.mem_complexifyL2 _).1 z.property).2⟩
  map_add' _ _ := rfl
  map_smul' r z := Subtype.ext (by simp)

private theorem rePart_apply (z : q.domain.complexifyL2) :
    rePart q z = ⟨z.val.ofLp.re, ((q.domain.mem_complexifyL2 _).1 z.property).1⟩ := rfl

private theorem imPart_apply (z : q.domain.complexifyL2) :
    imPart q z = ⟨z.val.ofLp.im, ((q.domain.mem_complexifyL2 _).1 z.property).2⟩ := rfl

private theorem rePart_smul (c : ℂ) (z : q.domain.complexifyL2) :
    rePart q (c • z) = c.re • rePart q z - c.im • imPart q z :=
  Subtype.ext (by simp [rePart_apply, imPart_apply, Complexification.smul_re])

private theorem imPart_smul (c : ℂ) (z : q.domain.complexifyL2) :
    imPart q (c • z) = c.im • rePart q z + c.re • imPart q z :=
  Subtype.ext (by simp [rePart_apply, imPart_apply, Complexification.smul_im])

/-- The **complexification** of a semibounded form `q` on a real inner product space: the form
`q(u, v) + q(u', v') + i (q(u, v') - q(u', v))` at `u + i u'` and `v + i v'`, on the
complexification of the form domain. -/
def complexify : SemiboundedForm ℂ (WithLp 2 (Complexification H)) where
  domain := q.domain.complexifyL2
  form := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun z w ↦ ⟨q.form (rePart q z) (rePart q w) + q.form (imPart q z) (imPart q w),
      q.form (rePart q z) (imPart q w) - q.form (imPart q z) (rePart q w)⟩)
    (fun z₁ z₂ w ↦ by apply Complex.ext <;> simp <;> ring)
    (fun c z w ↦ by
      apply Complex.ext <;> simp [rePart_smul, imPart_smul] <;> ring)
    (fun z w₁ w₂ ↦ by apply Complex.ext <;> simp <;> ring)
    (fun c z w ↦ by
      apply Complex.ext <;> simp [rePart_smul, imPart_smul] <;> ring)
  form_apply_eq_star z w := by
    have h (u v : q.domain) : q.form u v = q.form v u := by
      simpa using q.form_apply_eq_star u v
    apply Complex.ext
    · simp [h (rePart q z), h (imPart q z)]
    · simp [h (rePart q z), h (imPart q z)]
  exists_lowerBound := by
    obtain ⟨γ, hγ⟩ := q.exists_lowerBound
    refine ⟨γ, fun z ↦ ?_⟩
    rw [complexification_norm_sq_eq, mul_add]
    exact add_le_add (hγ (rePart q z)) (hγ (imPart q z))

@[simp]
theorem complexify_domain : q.complexify.domain = q.domain.complexifyL2 :=
  (rfl)

theorem mem_complexify_domain {z : WithLp 2 (Complexification H)} :
    z ∈ q.complexify.domain ↔ z.ofLp.re ∈ q.domain ∧ z.ofLp.im ∈ q.domain := by
  rw [complexify_domain, Submodule.mem_complexifyL2]

/-- The real part of the complexified form. -/
@[simp]
theorem complexify_form_apply_re (z w : q.complexify.domain) :
    (q.complexify.form z w).re =
      q.form ⟨z.val.ofLp.re, (q.mem_complexify_domain.1 z.property).1⟩
          ⟨w.val.ofLp.re, (q.mem_complexify_domain.1 w.property).1⟩ +
        q.form ⟨z.val.ofLp.im, (q.mem_complexify_domain.1 z.property).2⟩
          ⟨w.val.ofLp.im, (q.mem_complexify_domain.1 w.property).2⟩ :=
  (rfl)

/-- The imaginary part of the complexified form. -/
@[simp]
theorem complexify_form_apply_im (z w : q.complexify.domain) :
    (q.complexify.form z w).im =
      q.form ⟨z.val.ofLp.re, (q.mem_complexify_domain.1 z.property).1⟩
          ⟨w.val.ofLp.im, (q.mem_complexify_domain.1 w.property).2⟩ -
        q.form ⟨z.val.ofLp.im, (q.mem_complexify_domain.1 z.property).2⟩
          ⟨w.val.ofLp.re, (q.mem_complexify_domain.1 w.property).1⟩ :=
  (rfl)

/-- The complexified form domain is dense exactly when the form domain is. -/
theorem dense_complexify_domain_iff :
    Dense (q.complexify.domain : Set (WithLp 2 (Complexification H))) ↔
      Dense (q.domain : Set H) := by
  rw [complexify_domain, Submodule.dense_complexifyL2_iff]

/-- A form and its complexification have the same lower bounds. -/
@[simp]
theorem isLowerBound_complexify_iff {γ : ℝ} :
    q.complexify.IsLowerBound γ ↔ q.IsLowerBound γ := by
  rw [isLowerBound_iff, isLowerBound_iff]
  constructor
  · intro h u
    have hu := h ⟨toLp 2 (Complexification.ofReal (u : H)),
      q.mem_complexify_domain.2 ⟨by simp, by simp⟩⟩
    have h0 : (⟨0, q.domain.zero_mem⟩ : q.domain) = 0 := rfl
    simpa [h0] using hu
  · intro h z
    rw [complexification_norm_sq_eq, mul_add]
    exact (add_le_add (h _) (h _)).trans_eq (q.complexify_form_apply_re z z).symm

/-- A form and its complexification have the same admissible shifts. -/
@[simp]
theorem isAdmissibleShift_complexify_iff {α : ℝ} :
    q.complexify.IsAdmissibleShift α ↔ q.IsAdmissibleShift α := by
  simp only [isAdmissibleShift_iff, isLowerBound_complexify_iff]

/-- The vectors of the complexified form domain, as pairs of vectors of the form space. -/
private def complexifyFormSpaceLinearEquiv {α : ℝ} (hα : q.IsAdmissibleShift α) :
    q.complexify.domain ≃ₗ[ℂ] WithLp 2 (Complexification (q.FormSpace α hα)) where
  toFun z := toLp 2 ⟨q.toFormSpace hα (rePart q z), q.toFormSpace hα (imPart q z)⟩
  invFun w := ⟨toLp 2 ⟨((q.toFormSpace hα).symm w.ofLp.re : H),
    ((q.toFormSpace hα).symm w.ofLp.im : H)⟩, q.mem_complexify_domain.2
      ⟨((q.toFormSpace hα).symm w.ofLp.re).property,
        ((q.toFormSpace hα).symm w.ofLp.im).property⟩⟩
  map_add' z w := ofLp_injective 2 <| Complexification.ext
    ((congrArg (q.toFormSpace hα) (map_add (rePart q) z w)).trans (map_add _ _ _))
    ((congrArg (q.toFormSpace hα) (map_add (imPart q) z w)).trans (map_add _ _ _))
  map_smul' c z := ofLp_injective 2 <| Complexification.ext
    ((congrArg (q.toFormSpace hα) (rePart_smul q c z)).trans (by simp [Complexification.smul_re]))
    ((congrArg (q.toFormSpace hα) (imPart_smul q c z)).trans (by simp [Complexification.smul_im]))
  left_inv z := Subtype.ext <| ofLp_injective 2 <| Complexification.ext
    (congrArg Subtype.val ((q.toFormSpace hα).symm_apply_apply (rePart q z)))
    (congrArg Subtype.val ((q.toFormSpace hα).symm_apply_apply (imPart q z)))
  right_inv w := ofLp_injective 2 <| Complexification.ext
    ((q.toFormSpace hα).apply_symm_apply w.ofLp.re)
    ((q.toFormSpace hα).apply_symm_apply w.ofLp.im)

private theorem complexifyFormSpaceLinearEquiv_apply {α : ℝ} (hα : q.IsAdmissibleShift α)
    (z : q.complexify.domain) : q.complexifyFormSpaceLinearEquiv hα z =
      toLp 2 ⟨q.toFormSpace hα ⟨z.val.ofLp.re, (q.mem_complexify_domain.1 z.property).1⟩,
        q.toFormSpace hα ⟨z.val.ofLp.im, (q.mem_complexify_domain.1 z.property).2⟩⟩ :=
  rfl

private theorem inner_complexifyFormSpaceLinearEquiv {α : ℝ} (hα : q.IsAdmissibleShift α)
    (z w : q.complexify.domain) :
    ⟪q.complexifyFormSpaceLinearEquiv hα z, q.complexifyFormSpaceLinearEquiv hα w⟫_ℂ =
      ⟪q.complexify.toFormSpace (q.isAdmissibleShift_complexify_iff.2 hα) z,
        q.complexify.toFormSpace (q.isAdmissibleShift_complexify_iff.2 hα) w⟫_ℂ := by
  rw [inner_toFormSpace, shiftedInner_def, complexifyFormSpaceLinearEquiv_apply,
    complexifyFormSpaceLinearEquiv_apply]
  apply Complex.ext
  · simp [shiftedInner_def]
    ring
  · simp [shiftedInner_def]
    ring

/-- The form space of the complexified form is the Hilbert complexification of the form space. -/
def complexifyFormSpaceEquiv {α : ℝ} (hα : q.IsAdmissibleShift α) :
    q.complexify.FormSpace α (q.isAdmissibleShift_complexify_iff.2 hα) ≃ₗᵢ[ℂ]
      WithLp 2 (Complexification (q.FormSpace α hα)) :=
  LinearEquiv.isometryOfInner
    ((q.complexify.toFormSpace (q.isAdmissibleShift_complexify_iff.2 hα)).symm ≪≫ₗ
      q.complexifyFormSpaceLinearEquiv hα) fun x y ↦ by
    simpa using q.inner_complexifyFormSpaceLinearEquiv hα ((q.complexify.toFormSpace _).symm x)
      ((q.complexify.toFormSpace _).symm y)

/-- `TauCeti.SemiboundedForm.complexifyFormSpaceEquiv` takes real and imaginary parts. -/
@[simp]
theorem complexifyFormSpaceEquiv_toFormSpace {α : ℝ} (hα : q.IsAdmissibleShift α)
    (z : q.complexify.domain) :
    q.complexifyFormSpaceEquiv hα
        (q.complexify.toFormSpace (q.isAdmissibleShift_complexify_iff.2 hα) z) =
      toLp 2 ⟨q.toFormSpace hα ⟨z.val.ofLp.re, (q.mem_complexify_domain.1 z.property).1⟩,
        q.toFormSpace hα ⟨z.val.ofLp.im, (q.mem_complexify_domain.1 z.property).2⟩⟩ :=
  (congrArg (q.complexifyFormSpaceLinearEquiv hα)
    ((q.complexify.toFormSpace _).symm_apply_apply z)).trans
      (q.complexifyFormSpaceLinearEquiv_apply hα z)

/-- **A real form is closed exactly when its complexification is.** -/
@[simp]
theorem isClosed_complexify_iff : q.complexify.IsClosed ↔ q.IsClosed := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  rw [isClosed_iff_completeSpace _ (q.isAdmissibleShift_complexify_iff.2 hα),
    q.isClosed_iff_completeSpace hα]
  exact (q.complexifyFormSpaceEquiv hα).toIsometryEquiv.completeSpace_iff.trans
    completeSpace_complexification_iff

/-- **The operator of the complexified form is the complexification of the operator**, with equal
domains. -/
theorem operator_complexify (hd : Dense (q.domain : Set H)) :
    q.complexify.operator (q.dense_complexify_domain_iff.2 hd) = (q.operator hd).complexifyL2 := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext fun ⟨z, h⟩ ↦ ?_)
  rw [mem_graph_operator_iff, LinearPMap.mem_graph_complexifyL2_iff, mem_graph_operator_iff,
    mem_graph_operator_iff]
  have h0 : (⟨0, q.domain.zero_mem⟩ : q.domain) = 0 := rfl
  constructor
  · rintro ⟨u, rfl, hu⟩
    -- Test against real vectors.
    have hv (v : q.domain) := hu ⟨toLp 2 (Complexification.ofReal (v : H)),
      q.mem_complexify_domain.2 ⟨by simp, by simp⟩⟩
    refine ⟨⟨⟨u.val.ofLp.re, (q.mem_complexify_domain.1 u.property).1⟩, rfl, fun v ↦ ?_⟩,
      ⟨⟨u.val.ofLp.im, (q.mem_complexify_domain.1 u.property).2⟩, rfl, fun v ↦ ?_⟩⟩
    · simpa [h0] using congrArg Complex.re (hv v)
    · simpa [h0] using congrArg Complex.im (hv v)
  · rintro ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
    have hzr : z.ofLp.re ∈ q.domain := ha ▸ a.property
    have hzi : z.ofLp.im ∈ q.domain := hb ▸ b.property
    have hr (v : q.domain) : q.form ⟨z.ofLp.re, hzr⟩ v = ⟪h.ofLp.re, (v : H)⟫_ℝ := by
      rw [← ha' v]
      exact congrArg (fun u ↦ q.form u v) (Subtype.ext ha.symm)
    have hi (v : q.domain) : q.form ⟨z.ofLp.im, hzi⟩ v = ⟪h.ofLp.im, (v : H)⟫_ℝ := by
      rw [← hb' v]
      exact congrArg (fun u ↦ q.form u v) (Subtype.ext hb.symm)
    refine ⟨⟨z, q.mem_complexify_domain.2 ⟨hzr, hzi⟩⟩, rfl, fun v ↦ ?_⟩
    apply Complex.ext
    · rw [complexify_form_apply_re, hr, hi, complexification_re_inner]
    · rw [complexify_form_apply_im, hr, hi, complexification_im_inner]

end TauCeti.SemiboundedForm
