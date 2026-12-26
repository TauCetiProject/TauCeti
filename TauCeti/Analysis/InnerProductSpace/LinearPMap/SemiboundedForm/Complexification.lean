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

* `TauCeti.SemiboundedForm.complexifyL2`: the complexified form.
* `TauCeti.SemiboundedForm.complexifyL2FormSpaceEquiv`: the form space of `q_ℂ` is the Hilbert
  complexification of the form space of `q`.

## Main results

* `TauCeti.SemiboundedForm.isLowerBound_complexifyL2_iff`: the lower bounds agree.
* `TauCeti.SemiboundedForm.isClosed_complexifyL2_iff`: `q_ℂ` is closed exactly when `q` is.
* `TauCeti.SemiboundedForm.operator_complexifyL2`: the operator of `q_ℂ` is the complexification of
  the operator of `q`.
-/

public section

noncomputable section

open TauCeti WithLp
open scoped InnerProductSpace

namespace TauCeti.SemiboundedForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q : SemiboundedForm ℝ H)

/-- The **complexification** of a semibounded form `q` on a real inner product space: the form
`q(u, v) + q(u', v') + i (q(u, v') - q(u', v))` at `u + i u'` and `v + i v'`, on the
complexification of the form domain. -/
def complexifyL2 : SemiboundedForm ℂ (WithLp 2 (Complexification H)) where
  domain := q.domain.complexifyL2
  form := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun z w ↦
      ⟨q.form (q.domain.complexifyL2Re z) (q.domain.complexifyL2Re w) +
          q.form (q.domain.complexifyL2Im z) (q.domain.complexifyL2Im w),
        q.form (q.domain.complexifyL2Re z) (q.domain.complexifyL2Im w) -
          q.form (q.domain.complexifyL2Im z) (q.domain.complexifyL2Re w)⟩)
    (fun z₁ z₂ w ↦ by apply Complex.ext <;> simp <;> ring)
    (fun c z w ↦ by apply Complex.ext <;> simp <;> ring)
    (fun z w₁ w₂ ↦ by apply Complex.ext <;> simp <;> ring)
    (fun c z w ↦ by apply Complex.ext <;> simp <;> ring)
  form_apply_eq_star z w := by
    have h (u v : q.domain) : q.form u v = q.form v u := by
      simpa using q.form_apply_eq_star u v
    apply Complex.ext
    · simp [h (q.domain.complexifyL2Re z), h (q.domain.complexifyL2Im z)]
    · simp [h (q.domain.complexifyL2Re z), h (q.domain.complexifyL2Im z)]
  exists_lowerBound := by
    obtain ⟨γ, hγ⟩ := q.exists_lowerBound
    refine ⟨γ, fun z ↦ ?_⟩
    rw [complexification_norm_sq_eq, mul_add]
    simpa using add_le_add (hγ (q.domain.complexifyL2Re z)) (hγ (q.domain.complexifyL2Im z))

@[simp]
theorem complexifyL2_domain : q.complexifyL2.domain = q.domain.complexifyL2 :=
  (rfl)

theorem mem_complexifyL2_domain {z : WithLp 2 (Complexification H)} :
    z ∈ q.complexifyL2.domain ↔ z.ofLp.re ∈ q.domain ∧ z.ofLp.im ∈ q.domain := by
  rw [complexifyL2_domain, Submodule.mem_complexifyL2]

/-- The real part of the complexified form. -/
@[simp]
theorem complexifyL2_form_apply_re (z w : q.complexifyL2.domain) :
    (q.complexifyL2.form z w).re =
      q.form (q.domain.complexifyL2Re ⟨z, q.complexifyL2_domain.le z.property⟩)
          (q.domain.complexifyL2Re ⟨w, q.complexifyL2_domain.le w.property⟩) +
        q.form (q.domain.complexifyL2Im ⟨z, q.complexifyL2_domain.le z.property⟩)
          (q.domain.complexifyL2Im ⟨w, q.complexifyL2_domain.le w.property⟩) :=
  (rfl)

/-- The imaginary part of the complexified form. -/
@[simp]
theorem complexifyL2_form_apply_im (z w : q.complexifyL2.domain) :
    (q.complexifyL2.form z w).im =
      q.form (q.domain.complexifyL2Re ⟨z, q.complexifyL2_domain.le z.property⟩)
          (q.domain.complexifyL2Im ⟨w, q.complexifyL2_domain.le w.property⟩) -
        q.form (q.domain.complexifyL2Im ⟨z, q.complexifyL2_domain.le z.property⟩)
          (q.domain.complexifyL2Re ⟨w, q.complexifyL2_domain.le w.property⟩) :=
  (rfl)

/-- The complexified form agrees with `q` on real vectors. -/
@[simp]
theorem complexifyL2_form_toLp_ofReal (u v : q.domain)
    (hu : toLp 2 (Complexification.ofReal (u : H)) ∈ q.complexifyL2.domain)
    (hv : toLp 2 (Complexification.ofReal (v : H)) ∈ q.complexifyL2.domain) :
    q.complexifyL2.form ⟨toLp 2 (Complexification.ofReal (u : H)), hu⟩
      ⟨toLp 2 (Complexification.ofReal (v : H)), hv⟩ = (q.form u v : ℂ) := by
  apply Complex.ext <;> simp

/-- The complexified form domain is dense exactly when the form domain is. -/
theorem dense_complexifyL2_domain_iff :
    Dense (q.complexifyL2.domain : Set (WithLp 2 (Complexification H))) ↔
      Dense (q.domain : Set H) := by
  rw [complexifyL2_domain, Submodule.dense_complexifyL2_iff]

/-- A form and its complexification have the same lower bounds. -/
@[simp]
theorem isLowerBound_complexifyL2_iff {γ : ℝ} :
    q.complexifyL2.IsLowerBound γ ↔ q.IsLowerBound γ := by
  rw [isLowerBound_iff, isLowerBound_iff]
  constructor
  · intro h u
    have hu := h ⟨toLp 2 (Complexification.ofReal (u : H)),
      q.mem_complexifyL2_domain.2 ⟨by simp, by simp⟩⟩
    simpa using hu
  · intro h z
    rw [complexification_norm_sq_eq, mul_add]
    simpa using add_le_add
      (h (q.domain.complexifyL2Re ⟨z, q.complexifyL2_domain.le z.property⟩))
      (h (q.domain.complexifyL2Im ⟨z, q.complexifyL2_domain.le z.property⟩))

/-- A form and its complexification have the same admissible shifts. -/
@[simp]
theorem isAdmissibleShift_complexifyL2_iff {α : ℝ} :
    q.complexifyL2.IsAdmissibleShift α ↔ q.IsAdmissibleShift α := by
  simp only [isAdmissibleShift_iff, isLowerBound_complexifyL2_iff]

/-- The vectors of the complexified form domain, as pairs of vectors of the form space. -/
private def complexifyL2FormSpaceLinearEquiv {α : ℝ} (hα : q.IsAdmissibleShift α) :
    q.complexifyL2.domain ≃ₗ[ℂ] WithLp 2 (Complexification (q.FormSpace α hα)) where
  toFun z := toLp 2
    ⟨q.toFormSpace hα (q.domain.complexifyL2Re z), q.toFormSpace hα (q.domain.complexifyL2Im z)⟩
  invFun w := ⟨toLp 2 ⟨((q.toFormSpace hα).symm w.ofLp.re : H),
    ((q.toFormSpace hα).symm w.ofLp.im : H)⟩, q.mem_complexifyL2_domain.2
      ⟨((q.toFormSpace hα).symm w.ofLp.re).property,
        ((q.toFormSpace hα).symm w.ofLp.im).property⟩⟩
  map_add' z w := ofLp_injective 2 <| Complexification.ext
    ((congrArg (q.toFormSpace hα) (map_add q.domain.complexifyL2Re z w)).trans (map_add _ _ _))
    ((congrArg (q.toFormSpace hα) (map_add q.domain.complexifyL2Im z w)).trans (map_add _ _ _))
  map_smul' c z := ofLp_injective 2 <| Complexification.ext
    ((congrArg (q.toFormSpace hα) (q.domain.complexifyL2Re_smul c z)).trans
      (by simp [Complexification.smul_re]))
    ((congrArg (q.toFormSpace hα) (q.domain.complexifyL2Im_smul c z)).trans
      (by simp [Complexification.smul_im]))
  left_inv z := Subtype.ext <| ofLp_injective 2 <| Complexification.ext
    ((congrArg Subtype.val ((q.toFormSpace hα).symm_apply_apply (q.domain.complexifyL2Re z))).trans
      (q.domain.coe_complexifyL2Re_apply z))
    ((congrArg Subtype.val ((q.toFormSpace hα).symm_apply_apply (q.domain.complexifyL2Im z))).trans
      (q.domain.coe_complexifyL2Im_apply z))
  right_inv w := ofLp_injective 2 <| Complexification.ext
    ((congrArg (q.toFormSpace hα) (Subtype.ext (q.domain.coe_complexifyL2Re_apply _))).trans
      ((q.toFormSpace hα).apply_symm_apply w.ofLp.re))
    ((congrArg (q.toFormSpace hα) (Subtype.ext (q.domain.coe_complexifyL2Im_apply _))).trans
      ((q.toFormSpace hα).apply_symm_apply w.ofLp.im))

private theorem complexifyL2FormSpaceLinearEquiv_apply {α : ℝ} (hα : q.IsAdmissibleShift α)
    (z : q.complexifyL2.domain) : q.complexifyL2FormSpaceLinearEquiv hα z =
      toLp 2 ⟨q.toFormSpace hα (q.domain.complexifyL2Re ⟨z, q.complexifyL2_domain.le z.property⟩),
        q.toFormSpace hα (q.domain.complexifyL2Im ⟨z, q.complexifyL2_domain.le z.property⟩)⟩ :=
  rfl

private theorem inner_complexifyL2FormSpaceLinearEquiv {α : ℝ} (hα : q.IsAdmissibleShift α)
    (z w : q.complexifyL2.domain) :
    ⟪q.complexifyL2FormSpaceLinearEquiv hα z, q.complexifyL2FormSpaceLinearEquiv hα w⟫_ℂ =
      ⟪q.complexifyL2.toFormSpace (q.isAdmissibleShift_complexifyL2_iff.2 hα) z,
        q.complexifyL2.toFormSpace (q.isAdmissibleShift_complexifyL2_iff.2 hα) w⟫_ℂ := by
  rw [inner_toFormSpace, shiftedInner_def, complexifyL2FormSpaceLinearEquiv_apply,
    complexifyL2FormSpaceLinearEquiv_apply]
  apply Complex.ext
  · simp [shiftedInner_def]
    ring
  · simp [shiftedInner_def]
    ring

/-- The form space of the complexified form is the Hilbert complexification of the form space. -/
def complexifyL2FormSpaceEquiv {α : ℝ} (hα : q.IsAdmissibleShift α) :
    q.complexifyL2.FormSpace α (q.isAdmissibleShift_complexifyL2_iff.2 hα) ≃ₗᵢ[ℂ]
      WithLp 2 (Complexification (q.FormSpace α hα)) :=
  LinearEquiv.isometryOfInner
    ((q.complexifyL2.toFormSpace (q.isAdmissibleShift_complexifyL2_iff.2 hα)).symm ≪≫ₗ
      q.complexifyL2FormSpaceLinearEquiv hα) fun x y ↦ by
    simpa using q.inner_complexifyL2FormSpaceLinearEquiv hα ((q.complexifyL2.toFormSpace _).symm x)
      ((q.complexifyL2.toFormSpace _).symm y)

/-- `TauCeti.SemiboundedForm.complexifyL2FormSpaceEquiv` takes real and imaginary parts. -/
@[simp]
theorem complexifyL2FormSpaceEquiv_toFormSpace {α : ℝ} (hα : q.IsAdmissibleShift α)
    (z : q.complexifyL2.domain) :
    q.complexifyL2FormSpaceEquiv hα
        (q.complexifyL2.toFormSpace (q.isAdmissibleShift_complexifyL2_iff.2 hα) z) =
      toLp 2 ⟨q.toFormSpace hα (q.domain.complexifyL2Re ⟨z, q.complexifyL2_domain.le z.property⟩),
        q.toFormSpace hα (q.domain.complexifyL2Im ⟨z, q.complexifyL2_domain.le z.property⟩)⟩ :=
  (congrArg (q.complexifyL2FormSpaceLinearEquiv hα)
    ((q.complexifyL2.toFormSpace _).symm_apply_apply z)).trans
      (q.complexifyL2FormSpaceLinearEquiv_apply hα z)

/-- **A real form is closed exactly when its complexification is.** -/
@[simp]
theorem isClosed_complexifyL2_iff : q.complexifyL2.IsClosed ↔ q.IsClosed := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  rw [isClosed_iff_completeSpace _ (q.isAdmissibleShift_complexifyL2_iff.2 hα),
    q.isClosed_iff_completeSpace hα]
  exact (q.complexifyL2FormSpaceEquiv hα).toIsometryEquiv.completeSpace_iff.trans
    completeSpace_complexification_iff

/-- **The operator of the complexified form is the complexification of the operator**, with equal
domains. -/
theorem operator_complexifyL2 (hd : Dense (q.domain : Set H)) :
    q.complexifyL2.operator (q.dense_complexifyL2_domain_iff.2 hd) =
      (q.operator hd).complexifyL2 := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext fun ⟨z, h⟩ ↦ ?_)
  rw [mem_graph_operator_iff, LinearPMap.mem_graph_complexifyL2_iff, mem_graph_operator_iff,
    mem_graph_operator_iff]
  constructor
  · rintro ⟨u, rfl, hu⟩
    -- Test against real vectors.
    have hv (v : q.domain) := hu ⟨toLp 2 (Complexification.ofReal (v : H)),
      q.mem_complexifyL2_domain.2 ⟨by simp, by simp⟩⟩
    refine ⟨⟨q.domain.complexifyL2Re ⟨u, q.complexifyL2_domain.le u.property⟩,
        q.domain.coe_complexifyL2Re_apply _, fun v ↦ ?_⟩,
      ⟨q.domain.complexifyL2Im ⟨u, q.complexifyL2_domain.le u.property⟩,
        q.domain.coe_complexifyL2Im_apply _, fun v ↦ ?_⟩⟩
    · simpa using congrArg Complex.re (hv v)
    · simpa using congrArg Complex.im (hv v)
  · rintro ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
    have hz : z ∈ q.complexifyL2.domain :=
      q.mem_complexifyL2_domain.2 ⟨ha ▸ a.property, hb ▸ b.property⟩
    obtain rfl : q.domain.complexifyL2Re ⟨z, q.complexifyL2_domain.le hz⟩ = a :=
      Subtype.ext (by simpa using ha.symm)
    obtain rfl : q.domain.complexifyL2Im ⟨z, q.complexifyL2_domain.le hz⟩ = b :=
      Subtype.ext (by simpa using hb.symm)
    refine ⟨⟨z, hz⟩, rfl, fun v ↦ ?_⟩
    apply Complex.ext
    · simp [ha', hb']
    · simp [ha', hb']

end TauCeti.SemiboundedForm
