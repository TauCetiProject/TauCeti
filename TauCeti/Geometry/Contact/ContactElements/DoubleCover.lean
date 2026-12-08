/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.ContactElements
public import TauCeti.Geometry.Contact.Contactomorphism
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# The cooriented double cover of the space of contact elements

The space of contact elements of the plane, `ℝ² × ℝP¹ = ℝ² × AddCircle π`, carries a contact
structure `ξ` that is not coorientable
(`TauCeti.not_exists_isCoorientation_contactElementDistribution`): the one-form
`α = cos τ dx + sin τ dy` on `ℝ² × ℝ` (`TauCeti.contactElementForm`) defines `ξ` on the cover, but
the deck transformation `τ ↦ τ + π` sends it to `-α`. This file shows that the obstruction
disappears on the double cover `ℝ² × S¹ = ℝ² × AddCircle (2π)`, the space of *cooriented*
contact elements, a line of the tangent plane together with a choice of unit normal
`(cos τ, sin τ)`.

* The form `α` is `2π`-periodic in `τ`, so it descends to a one-form on `ℝ² × AddCircle (2π)`
  (`TauCeti.contactElementCircleForm`): the unique smooth form whose pullback along the quotient
  map `((x, y), τ) ↦ ((x, y), [τ])` is `α` (`TauCeti.mpullback_contactElementCircleForm`,
  `TauCeti.eq_contactElementCircleForm_iff`), with value `cos τ a + sin τ b` on a tangent vector
  `((a, b), c)` at `((x, y), [τ])` (`TauCeti.contactElementCircleForm_apply_coe`). It is a
  contact form (`TauCeti.isContactForm_contactElementCircleForm`), because the quotient map is a
  surjective local diffeomorphism.
* The double cover `(q, [τ]_{2π}) ↦ (q, [τ]_π)` (`TauCeti.contactElementDoubleCover`) is a
  surjective local diffeomorphism with derivative the identity in the real tangent coordinates.
  Its two-point fibres are exchanged by the deck involution `(q, θ) ↦ (q, θ + π)`
  (`TauCeti.contactElementDeck`, `TauCeti.contactElementDoubleCover_eq_iff`).
* The double cover pulls `ξ` back to the kernel of the global contact form
  `contactElementCircleForm`
  (`TauCeti.comap_mfderiv_contactElementDistribution_contactElementDoubleCover`). Hence the
  pulled-back contact structure is coorientable
  (`TauCeti.exists_isCoorientation_comap_contactElementDistribution`), while `ξ` itself is not.
* The deck involution pulls `contactElementCircleForm` back to its negative
  (`TauCeti.mpullback_contactElementDeck_contactElementCircleForm`). So it is a contactomorphism of
  the pulled-back contact structure (`TauCeti.isContactomorphism_contactElementDeck`) that
  reverses its coorientation (`TauCeti.not_preservesCoorientation_contactElementDeck`): the
  coorientation of `contactElementCircleForm` is not invariant under the deck involution, matching
  the absence of any coorientation on the space of contact elements.

## Main definitions

* `TauCeti.contactElementCircleForm`: the contact form `cos τ dx + sin τ dy` on
  `ℝ² × AddCircle (2π)`.
* `TauCeti.contactElementDoubleCover`: the double cover `ℝ² × AddCircle (2π) → ℝ² × AddCircle π`.
* `TauCeti.contactElementDeck`: its deck involution `(q, θ) ↦ (q, θ + π)`.

## Main results

* `TauCeti.isContactForm_contactElementCircleForm`: `cos τ dx + sin τ dy` is a contact form on
  `ℝ² × AddCircle (2π)`.
* `TauCeti.comap_mfderiv_contactElementDistribution_contactElementDoubleCover`: the double cover
  pulls the contact structure of the space of contact elements back to its kernel.
* `TauCeti.exists_isCoorientation_comap_contactElementDistribution`: the pulled-back contact
  structure is coorientable.
* `TauCeti.mpullback_contactElementDeck_contactElementCircleForm`,
  `TauCeti.not_preservesCoorientation_contactElementDeck`: the deck involution sends the form to
  its negative and reverses the coorientation.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 1.2 (the spaces of contact elements and of cooriented contact elements) and
  Section 2.1 (coorientability).
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer GTM 60 (1989),
  Appendix 4 (contact elements and the contact structure of their space).
-/

public section

noncomputable section

open Function Real
open scoped Manifold ContDiff

namespace TauCeti

local instance contactElementDoubleCoverPiPos : Fact (0 < π) := ⟨pi_pos⟩

local instance contactElementDoubleCoverTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-! ### The contact form on `ℝ² × AddCircle (2π)` -/

/-- A translation of `ℝ² × ℝ` has derivative the identity. -/
private theorem mfderiv_add_const_apply (c p : (ℝ × ℝ) × ℝ)
    (v : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) p) :
    mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (· + c) p v = v := by
  rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  rfl

/-- The translation of `ℝ² × ℝ` by `2π k` in the angle `τ`. -/
private def periodVec (k : ℤ) : (ℝ × ℝ) × ℝ := (0, k * (2 * π))

/-- The form `cos τ dx + sin τ dy` is the pullback of a smooth form on `ℝ² × AddCircle (2π)`,
since it is invariant under the translations of `τ` by integer multiples of `2π`, which act
transitively on the fibres of the quotient map. -/
private theorem exists_mpullback_eq_contactElementForm :
    ∃ β : SmoothForm (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × AddCircle (2 * π)) ℝ 1,
      SmoothForm.mpullback (Prod.map id ((↑) : ℝ → AddCircle (2 * π)))
        (AddCircle.isLocalDiffeomorph_prodMap_id_coe (2 * π) ∞).contMDiff β =
        contactElementForm := by
  refine ((AddCircle.isLocalDiffeomorph_prodMap_id_coe (2 * π) ∞).exists_smoothForm_mpullback_eq_iff
    (surjective_id.prodMap QuotientAddGroup.mk_surjective) (σ := fun k p ↦ p + periodVec k)
    (fun k ↦ (contDiff_id.add contDiff_const).contMDiff) (fun k ↦ funext fun p ↦ ?_)
    (fun p p' h ↦ .inr ?_)).2 fun k ↦ SmoothBundleForm.ext_eval₁ fun p v ↦ ?_
  · refine Prod.ext (by simp [periodVec])
      ((QuotientAddGroup.eq (s := AddSubgroup.zmultiples (2 * π))).2 ⟨-k, ?_⟩)
    simp [periodVec, zsmul_eq_mul]
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨k, hk⟩ := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (2 * π))).1 h₂
    refine ⟨k, Prod.ext (by simpa [periodVec] using h₁) ?_⟩
    simp only [zsmul_eq_mul] at hk
    simp only [periodVec, Prod.snd_add]
    linarith
  · rw [SmoothForm.coe_mpullback, mpullback_apply_one, mfderiv_add_const_apply,
      contactElementForm_apply p v]
    refine (contactElementForm_apply (p + periodVec k) v).trans ?_
    simp [periodVec, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The contact form `cos τ dx + sin τ dy` on `ℝ² × AddCircle (2π)`, with coordinates
`((x, y), [τ])`: the descent of `TauCeti.contactElementForm` along the quotient map
`ℝ² × ℝ → ℝ² × AddCircle (2π)` (`TauCeti.mpullback_contactElementCircleForm`). Its kernel at
`((x, y), [τ])` consists of the tangent vectors whose `ℝ²`-component is perpendicular to
`(cos τ, sin τ)`. -/
def contactElementCircleForm :
    SmoothForm (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × AddCircle (2 * π)) ℝ 1 :=
  exists_mpullback_eq_contactElementForm.choose

/-- The quotient map `ℝ² × ℝ → ℝ² × AddCircle (2π)` pulls `contactElementCircleForm` back to
`cos τ dx + sin τ dy`. -/
theorem mpullback_contactElementCircleForm :
    SmoothForm.mpullback (Prod.map id ((↑) : ℝ → AddCircle (2 * π)))
      (AddCircle.isLocalDiffeomorph_prodMap_id_coe (2 * π) ∞).contMDiff
      contactElementCircleForm = contactElementForm :=
  exists_mpullback_eq_contactElementForm.choose_spec

/-- `contactElementCircleForm` is the unique smooth one-form on `ℝ² × AddCircle (2π)` whose
pullback along the quotient map from `ℝ² × ℝ` is `cos τ dx + sin τ dy`. -/
theorem eq_contactElementCircleForm_iff
    {β : SmoothForm (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × AddCircle (2 * π)) ℝ 1} :
    β = contactElementCircleForm ↔
      SmoothForm.mpullback (Prod.map id ((↑) : ℝ → AddCircle (2 * π)))
        (AddCircle.isLocalDiffeomorph_prodMap_id_coe (2 * π) ∞).contMDiff β =
        contactElementForm := by
  refine ⟨fun h ↦ h ▸ mpullback_contactElementCircleForm, fun h ↦ ?_⟩
  have hf := AddCircle.isLocalDiffeomorph_prodMap_id_coe (E := ℝ × ℝ) (2 * π) ∞
  refine SmoothForm.mpullback_injective_of_surjective hf.contMDiff
    (surjective_id.prodMap QuotientAddGroup.mk_surjective)
    (fun p ↦ (hf.isInvertible_mfderiv (by simp) p).surjective) ?_
  rw [h, mpullback_contactElementCircleForm]

/-- The form `contactElementCircleForm` evaluates a tangent vector `v = ((a, b), c)` at
`((x, y), [τ])` as `cos τ a + sin τ b`. -/
@[simp]
theorem contactElementCircleForm_apply_coe (q : ℝ × ℝ) (τ : ℝ)
    (v : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      ((q, (τ : AddCircle (2 * π))) : (ℝ × ℝ) × AddCircle (2 * π))) :
    contactElementCircleForm.val (q, τ) ![v] = cos τ * v.1.1 + sin τ * v.1.2 := by
  -- Read the pullback identity on a tangent vector `w` of the cover at `(q, τ)`.
  have key (w : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) (q, τ)) :
      contactElementCircleForm.val (Prod.map id ((↑) : ℝ → AddCircle (2 * π)) (q, τ))
        ![mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
          (Prod.map id ((↑) : ℝ → AddCircle (2 * π))) (q, τ) w] =
        cos τ * w.1.1 + sin τ * w.1.2 := by
    rw [← mpullback_apply_one, ← SmoothForm.coe_mpullback _
      (AddCircle.isLocalDiffeomorph_prodMap_id_coe (2 * π) ∞).contMDiff,
      mpullback_contactElementCircleForm, contactElementForm_apply]
  -- The differential of the quotient map is the identity, read in the charts of the circle.
  exact (congrArg (fun w ↦ contactElementCircleForm.val (q, τ) ![w])
    (AddCircle.mfderiv_prodMap_id_coe_apply (2 * π) (q, τ) v).symm).trans (key v)

/-- The value of `contactElementCircleForm` at a point given as `(q, [τ])`. -/
private theorem contactElementCircleForm_apply_of_eq {z : (ℝ × ℝ) × AddCircle (2 * π)}
    {q : ℝ × ℝ} {τ : ℝ} (hz : z = (q, (τ : AddCircle (2 * π))))
    (v : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) z) :
    contactElementCircleForm.val z ![v] = cos τ * v.1.1 + sin τ * v.1.2 := by
  subst hz
  exact contactElementCircleForm_apply_coe q τ v

/-- **The form `cos τ dx + sin τ dy` is a contact form on `ℝ² × AddCircle (2π)`.** -/
theorem isContactForm_contactElementCircleForm : contactElementCircleForm.IsContactForm := by
  have hf := AddCircle.isLocalDiffeomorph_prodMap_id_coe (E := ℝ × ℝ) (2 * π) ∞
  have h := isContactForm_contactElementForm
  rw [← mpullback_contactElementCircleForm] at h
  exact (SmoothForm.isContactForm_mpullback_iff _
    (fun p ↦ (hf.isInvertible_mfderiv (by simp) p).bijective)
    (surjective_id.prodMap QuotientAddGroup.mk_surjective) _).1 h

/-! ### The double cover of the space of contact elements -/

/-- `2π` is an integer multiple of `π`, so `AddCircle (2π)` covers `AddCircle π`. -/
private theorem two_pi_mem_zmultiples_pi : 2 * π ∈ AddSubgroup.zmultiples π :=
  ⟨2, by simp [zsmul_eq_mul]⟩

/-- The **double cover** `ℝ² × AddCircle (2π) → ℝ² × AddCircle π` of the space of contact
elements of the plane, `(q, [τ]_{2π}) ↦ (q, [τ]_π)`. It sends a cooriented contact element, a
line of `ℝ²` with the unit normal `(cos τ, sin τ)`, to the line it contains. -/
def contactElementDoubleCover : (ℝ × ℝ) × AddCircle (2 * π) → (ℝ × ℝ) × AddCircle π :=
  Prod.map id (AddCircle.coverMap two_pi_mem_zmultiples_pi)

/-- The double cover reduces the angle modulo `π`. -/
@[simp]
theorem contactElementDoubleCover_mk_coe (q : ℝ × ℝ) (τ : ℝ) :
    contactElementDoubleCover (q, (τ : AddCircle (2 * π))) = (q, (τ : AddCircle π)) :=
  Prod.ext rfl (AddCircle.coverMap_coe _ τ)

/-- The double cover does not move the point of the plane. -/
@[simp]
theorem fst_contactElementDoubleCover (z : (ℝ × ℝ) × AddCircle (2 * π)) :
    (contactElementDoubleCover z).1 = z.1 :=
  (rfl)

/-- The double cover is surjective. -/
theorem contactElementDoubleCover_surjective : Surjective contactElementDoubleCover :=
  surjective_id.prodMap (AddCircle.coverMap_surjective _)

/-- The double cover is an analytic local diffeomorphism. -/
theorem isLocalDiffeomorph_contactElementDoubleCover (n : ℕ∞ω) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) n
      contactElementDoubleCover :=
  (Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) n).isLocalDiffeomorph.prodMap
    (AddCircle.isLocalDiffeomorph_coverMap _ n)

/-- The double cover has derivative the identity, the tangent spaces of both circles being read
in their charts. -/
@[simp]
theorem mfderiv_contactElementDoubleCover (z : (ℝ × ℝ) × AddCircle (2 * π)) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDoubleCover z =
      ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ) := by
  rw [contactElementDoubleCover, mfderiv_prodMap mdifferentiableAt_id
    (AddCircle.hasMFDerivAt_coverMap two_pi_mem_zmultiples_pi z.2).mdifferentiableAt, mfderiv_id,
    AddCircle.mfderiv_coverMap]
  -- The product tangent model is `(ℝ × ℝ) × ℝ`; both factor derivatives are identities.
  refine ContinuousLinearMap.ext fun v ↦ ?_
  exact Prod.ext (ContinuousLinearMap.id_apply (R₁ := ℝ) (v.1 : ℝ × ℝ))
    (ContinuousLinearMap.id_apply (R₁ := ℝ) (v.2 : ℝ))

/-- The differential of the double cover sends each tangent vector to itself, the tangent spaces
of both circles being read in their charts. -/
theorem mfderiv_contactElementDoubleCover_apply (z : (ℝ × ℝ) × AddCircle (2 * π))
    (v : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) z) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDoubleCover z v = v :=
  congr($(mfderiv_contactElementDoubleCover z) v)

/-- **The double cover pulls the contact structure of the space of contact elements back to the
kernel of `cos τ dx + sin τ dy`.** -/
theorem comap_mfderiv_contactElementDistribution_contactElementDoubleCover :
    (fun z ↦ (contactElementDistribution (contactElementDoubleCover z)).comap
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
        contactElementDoubleCover z).toLinearMap) =
      contactElementCircleForm.kerDistribution := by
  ext ⟨q, θ⟩ v
  induction θ using QuotientAddGroup.induction_on with | H τ => ?_
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, mem_contactElementDistribution,
    mfderiv_contactElementDoubleCover_apply, SmoothForm.mem_kerDistribution,
    contactElementCircleForm_apply_coe, contactElementDoubleCover_mk_coe,
    mem_contactElementLine_coe]

/-- **The space of cooriented contact elements is cooriented.** The contact structure that the
double cover pulls back from the space of contact elements has a coorientation, that of the
global contact form `contactElementCircleForm`, although the contact structure of the space of
contact elements itself has none
(`TauCeti.not_exists_isCoorientation_contactElementDistribution`). -/
theorem exists_isCoorientation_comap_contactElementDistribution :
    ∃ o, IsCoorientation (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (fun z ↦ (contactElementDistribution (contactElementDoubleCover z)).comap
        (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
          contactElementDoubleCover z).toLinearMap) o := by
  rw [comap_mfderiv_contactElementDistribution_contactElementDoubleCover]
  exact ⟨_, SmoothForm.isCoorientation_coorientation fun z ↦
    ⟨isContactForm_contactElementCircleForm.apply_ne_zero z,
      (SmoothForm.kerDistribution_eq_ker _ z).symm⟩⟩

/-! ### The deck involution -/

/-- The **deck involution** `(q, θ) ↦ (q, θ + π)` of the double cover of the space of contact
elements: it reverses the unit normal of a cooriented contact element and keeps its line. -/
def contactElementDeck :
    ((ℝ × ℝ) × AddCircle (2 * π)) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ), 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)⟯
      ((ℝ × ℝ) × AddCircle (2 * π)) where
  toEquiv := (Equiv.refl (ℝ × ℝ)).prodCongr (Equiv.addRight ((π : ℝ) : AddCircle (2 * π)))
  contMDiff_toFun := contMDiff_id.prodMap contMDiff_add_right
  contMDiff_invFun := contMDiff_id.prodMap contMDiff_add_right

/-- The deck involution adds `π` to the angle. -/
theorem contactElementDeck_apply (z : (ℝ × ℝ) × AddCircle (2 * π)) :
    contactElementDeck z = (z.1, z.2 + (π : ℝ)) :=
  (rfl)

/-- The deck involution is an involution. -/
@[simp]
theorem contactElementDeck_contactElementDeck (z : (ℝ × ℝ) × AddCircle (2 * π)) :
    contactElementDeck (contactElementDeck z) = z := by
  obtain ⟨q, θ⟩ := z
  rw [contactElementDeck_apply, contactElementDeck_apply, add_assoc, ← AddCircle.coe_add,
    show π + π = 2 * π by ring, AddCircle.coe_period, add_zero]

/-- The deck involution lies over the double cover. -/
@[simp]
theorem contactElementDoubleCover_contactElementDeck (z : (ℝ × ℝ) × AddCircle (2 * π)) :
    contactElementDoubleCover (contactElementDeck z) = contactElementDoubleCover z := by
  obtain ⟨q, θ⟩ := z
  induction θ using QuotientAddGroup.induction_on with | H τ => ?_
  rw [contactElementDeck_apply, ← AddCircle.coe_add, contactElementDoubleCover_mk_coe,
    contactElementDoubleCover_mk_coe, AddCircle.coe_add_period]

/-- **The fibres of the double cover.** Two points of `ℝ² × AddCircle (2π)` have the same image in
the space of contact elements exactly when they are equal or exchanged by the deck involution. -/
theorem contactElementDoubleCover_eq_iff {z z' : (ℝ × ℝ) × AddCircle (2 * π)} :
    contactElementDoubleCover z = contactElementDoubleCover z' ↔
      z' = z ∨ z' = contactElementDeck z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨q, θ⟩ := z
    obtain ⟨q', θ'⟩ := z'
    induction θ using QuotientAddGroup.induction_on with | H τ => ?_
    induction θ' using QuotientAddGroup.induction_on with | H τ' => ?_
    rw [contactElementDoubleCover_mk_coe, contactElementDoubleCover_mk_coe, Prod.mk.injEq] at h
    obtain ⟨hq, hτ⟩ := h
    obtain ⟨k, hk⟩ := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples π)).1 hτ
    simp only [zsmul_eq_mul] at hk
    -- `τ' - τ = k π`: for even `k` the two angles agree modulo `2π`, for odd `k` they differ by
    -- `π`.
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · refine .inl (Prod.ext hq.symm ((QuotientAddGroup.eq
        (s := AddSubgroup.zmultiples (2 * π))).2 ⟨-m, ?_⟩))
      simp only [zsmul_eq_mul]
      push_cast at hk ⊢
      linarith
    · refine .inr (Prod.ext hq.symm ?_)
      rw [contactElementDeck_apply, ← AddCircle.coe_add]
      refine (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (2 * π))).2 ⟨-m, ?_⟩
      simp only [zsmul_eq_mul]
      push_cast at hk ⊢
      linarith
  · rintro (rfl | rfl)
    · rfl
    · exact (contactElementDoubleCover_contactElementDeck z).symm

/-- The deck involution has derivative the identity, the tangent spaces of the circle being read
in its charts. -/
@[simp]
theorem mfderiv_contactElementDeck (z : (ℝ × ℝ) × AddCircle (2 * π)) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDeck z =
      ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ) := by
  obtain ⟨q, θ⟩ := z
  induction θ using QuotientAddGroup.induction_on with | H τ => ?_
  have hadd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (· + ((π : ℝ) : AddCircle (2 * π)))
      (τ : AddCircle (2 * π)) (ContinuousLinearMap.id ℝ ℝ) :=
    AddCircle.hasMFDerivAt_of_comp_coe_eq (f := (· + π))
      (funext fun t ↦ (AddCircle.coe_add (2 * π) t π).symm) ((hasFDerivAt_id τ).add_const π)
  -- As a map, the deck involution is the product of the identity and the translation by `π`.
  have hdeck : ⇑contactElementDeck =
      Prod.map id (· + ((π : ℝ) : AddCircle (2 * π))) := funext contactElementDeck_apply
  rw [hdeck, mfderiv_prodMap mdifferentiableAt_id hadd.mdifferentiableAt, mfderiv_id,
    hadd.mfderiv]
  -- The product tangent model is `(ℝ × ℝ) × ℝ`; both factor derivatives are identities.
  refine ContinuousLinearMap.ext fun v ↦ ?_
  exact Prod.ext (ContinuousLinearMap.id_apply (R₁ := ℝ) (v.1 : ℝ × ℝ))
    (ContinuousLinearMap.id_apply (R₁ := ℝ) (v.2 : ℝ))

/-- The differential of the deck involution sends each tangent vector to itself, the tangent
spaces of the circle being read in its charts. -/
theorem mfderiv_contactElementDeck_apply (z : (ℝ × ℝ) × AddCircle (2 * π))
    (v : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) z) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) contactElementDeck z v = v :=
  congr($(mfderiv_contactElementDeck z) v)

/-- **The deck involution reverses the contact form.** It pulls `cos τ dx + sin τ dy` back to
`-(cos τ dx + sin τ dy)`, since `cos (τ + π) = -cos τ` and `sin (τ + π) = -sin τ`. -/
theorem mpullback_contactElementDeck_contactElementCircleForm :
    SmoothForm.mpullback contactElementDeck contactElementDeck.contMDiff contactElementCircleForm =
      -contactElementCircleForm := by
  refine SmoothBundleForm.ext_eval₁ fun ⟨q, θ⟩ v ↦ ?_
  induction θ using QuotientAddGroup.induction_on with | H τ => ?_
  have hz : contactElementDeck ((q, (τ : AddCircle (2 * π))) : (ℝ × ℝ) × AddCircle (2 * π)) =
      (q, ((τ + π : ℝ) : AddCircle (2 * π))) := by
    rw [contactElementDeck_apply, AddCircle.coe_add]
  rw [SmoothForm.coe_mpullback, mpullback_apply_one, contactElementCircleForm_apply_of_eq hz,
    mfderiv_contactElementDeck_apply, SmoothForm.neg_toRoughForm, Pi.neg_apply, _root_.neg_apply,
    contactElementCircleForm_apply_coe, cos_add_pi, sin_add_pi]
  ring

/-- The deck involution is a contactomorphism of the kernel of `contactElementCircleForm`. -/
theorem isContactomorphism_contactElementDeck :
    contactElementDeck.IsContactomorphism contactElementCircleForm contactElementCircleForm := by
  rw [Diffeomorph.isContactomorphism_def, mpullback_contactElementDeck_contactElementCircleForm,
    SmoothForm.kerDistribution_neg]

/-- **The deck involution reverses the coorientation** of the kernel of
`contactElementCircleForm`: it pulls the form back to a negative, not a positive, multiple of
itself. -/
theorem not_preservesCoorientation_contactElementDeck :
    ¬ contactElementDeck.PreservesCoorientation contactElementCircleForm
      contactElementCircleForm := by
  intro h
  obtain ⟨c, hc, hcx⟩ := Diffeomorph.preservesCoorientation_def.1 h (0, 0)
  rw [mpullback_contactElementDeck_contactElementCircleForm, SmoothForm.neg_toRoughForm,
    Pi.neg_apply] at hcx
  have hzero : (1 + c) • contactElementCircleForm.val (0, 0) = 0 := by
    rw [add_smul, one_smul, ← hcx, add_neg_cancel]
  exact isContactForm_contactElementCircleForm.apply_ne_zero _
    ((smul_eq_zero.1 hzero).resolve_left (by linarith))

end TauCeti
