/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.ContactElements
public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Contact.Standard
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# The space of contact elements as a twisted one-jet space

The space of contact elements of the plane is `ℝ² × ℝP¹ = ℝ² × AddCircle π`, with the contact
structure `ξ` of tangent vectors whose `ℝ²`-component lies on the contact element at their base
point (`TauCeti.contactElementDistribution`). On its cover `ℝ² × ℝ`, with coordinates `(x, y, τ)`,
`ξ` is the kernel of `α = cos τ dx + sin τ dy` (`TauCeti.contactElementForm`). This file identifies
it with the one-jet space of the Möbius line bundle over `ℝP¹`, and shows that its fibres are
Legendrian circles along which the contact line is not trivial.

**Jet coordinates.** Write `(x, y)` in the frame rotated by the angle `τ`:

`z = x cos τ + y sin τ`,  `p = -x sin τ + y cos τ`.

The map `((x, y), τ) ↦ (τ, p, z)` is a diffeomorphism of `ℝ² × ℝ` onto `ℝ × ℝ × ℝ`
(`TauCeti.contactElementJetDiffeomorph`). Since `dz = cos τ dx + sin τ dy + p dτ`, it pulls the
one-jet form `dz - p dτ` (`TauCeti.innerProductContactForm ℝ`, in the coordinates `(τ, p, z)`)
back to `α` exactly (`TauCeti.isStrictContactomorphism_contactElementJetDiffeomorph`). So the cover
of the space of contact elements is the one-jet space `J¹ℝ = T*ℝ × ℝ` of functions of `τ`, with
its standard contact form.

**The twisted one-jet space.** The deck transformation `τ ↦ τ + π` of the cover becomes
`(τ, p, z) ↦ (τ + π, -p, -z)` in jet coordinates (`TauCeti.contactElementJetDiffeomorph_add_pi`,
`TauCeti.contactElementJetDeck`), which pulls `dz - p dτ` back to `-(dz - p dτ)`
(`TauCeti.mpullback_contactElementJetDeck_innerProductContactForm`). A function `f` of `τ` with
`f (τ + π) = -f τ` is a section of the Möbius line bundle `(ℝ × ℝ) / ((τ, z) ∼ (τ + π, -z))` over
`ℝ / πℤ`, and this deck transformation is the induced map
`(τ, f' τ, f τ) ↦ (τ + π, f' (τ + π), f (τ + π))` of its one-jets. Hence the space of contact
elements, with its contact structure, is the quotient of `J¹ℝ` by this transformation: the one-jet
space of the Möbius line bundle, whose contact structure is the kernel of the twisted form
`dz - p dτ`, well defined up to sign.

**Legendrian fibres with nontrivial contact line.** The line `τ ↦ (q, τ)` over `q ∈ ℝ²` goes, in
jet coordinates, to the one-jet `τ ↦ (τ, f' τ, f τ)` of `f τ = q₁ cos τ + q₂ sin τ`, which
satisfies `f (τ + π) = -f τ` (`TauCeti.contactElementJetDiffeomorph_mk`); the fibre over `q = 0` is
the zero section. Accordingly the circle `θ ↦ (q, θ)` of contact elements at `q` is a Legendrian
embedding of `AddCircle π` (`TauCeti.isLegendrianEmbedding_prodMk_contactElementDistribution`).
Along it the contact line is not trivial: the annihilator line of `ξ` has no continuous section
vanishing nowhere along the circle
(`TauCeti.not_exists_continuous_annihilatorSpace_contactElementDistribution_prodMk`). So these are
compact embedded Legendrian submanifolds with nontrivial contact line, and their neighbourhood
model is the twisted one-jet space of the Möbius line bundle rather than the one-jet space
`J¹(AddCircle π)` with a global form `dz - λ`.

## Main definitions

* `TauCeti.contactElementJetDiffeomorph`: the jet coordinates `((x, y), τ) ↦ (τ, p, z)`.
* `TauCeti.contactElementJetDeck`: the deck transformation `(τ, p, z) ↦ (τ + π, -p, -z)` of the
  twisted one-jet space.

## Main results

* `TauCeti.isStrictContactomorphism_contactElementJetDiffeomorph`: the jet coordinates pull
  `dz - p dτ` back to `cos τ dx + sin τ dy`.
* `TauCeti.mpullback_contactElementJetDeck_innerProductContactForm`: the deck transformation
  reverses `dz - p dτ`.
* `TauCeti.contactElementJetDiffeomorph_add_pi`: the jet coordinates intertwine the deck
  transformations.
* `TauCeti.contactElementJetDiffeomorph_mk`: the fibres are one-jet graphs of sections of the
  Möbius line bundle.
* `TauCeti.isLegendrianEmbedding_prodMk_contactElementDistribution`: the fibres are Legendrian.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer GTM 60 (1989),
  Appendix 4 (contact elements, the space of one-jets and Legendrian fibres).
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 1.2 (the space of contact elements and the one-jet space).
-/

public section

noncomputable section

open Function Real
open scoped Manifold ContDiff

namespace TauCeti

local instance : Fact (0 < π) := ⟨pi_pos⟩

/-! ### Jet coordinates on the cover -/

/-- The **jet coordinates** of the space of contact elements, on its cover `ℝ² × ℝ`: the
diffeomorphism `((x, y), τ) ↦ (τ, p, z)` onto `ℝ × ℝ × ℝ`, where `z = x cos τ + y sin τ` and
`p = -x sin τ + y cos τ` are the coordinates of `(x, y)` in the frame rotated by `τ`. It pulls
the one-jet form `dz - p dτ` back to `cos τ dx + sin τ dy`
(`TauCeti.isStrictContactomorphism_contactElementJetDiffeomorph`). -/
def contactElementJetDiffeomorph :
    ((ℝ × ℝ) × ℝ) ≃ₘ⟮𝓘(ℝ, (ℝ × ℝ) × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun w := (w.2, -w.1.1 * sin w.2 + w.1.2 * cos w.2, w.1.1 * cos w.2 + w.1.2 * sin w.2)
  invFun u := ((u.2.2 * cos u.1 - u.2.1 * sin u.1, u.2.2 * sin u.1 + u.2.1 * cos u.1), u.1)
  left_inv w := by
    obtain ⟨⟨x, y⟩, τ⟩ := w
    have hs := sin_sq_add_cos_sq τ
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · dsimp only
      linear_combination x * hs
    · dsimp only
      linear_combination y * hs
  right_inv u := by
    obtain ⟨τ, p, z⟩ := u
    have hs := sin_sq_add_cos_sq τ
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only
      linear_combination p * hs
    · dsimp only
      linear_combination z * hs
  contMDiff_toFun := by
    simp only [Equiv.coe_fn_mk]
    exact ContDiff.contMDiff (by fun_prop)
  contMDiff_invFun := by
    simp only [Equiv.coe_fn_symm_mk]
    exact ContDiff.contMDiff (by fun_prop)

@[simp]
theorem contactElementJetDiffeomorph_apply (w : (ℝ × ℝ) × ℝ) :
    contactElementJetDiffeomorph w =
      (w.2, -w.1.1 * sin w.2 + w.1.2 * cos w.2, w.1.1 * cos w.2 + w.1.2 * sin w.2) :=
  (rfl)

@[simp]
theorem contactElementJetDiffeomorph_symm_apply (u : ℝ × ℝ × ℝ) :
    contactElementJetDiffeomorph.symm u =
      ((u.2.2 * cos u.1 - u.2.1 * sin u.1, u.2.2 * sin u.1 + u.2.1 * cos u.1), u.1) :=
  (rfl)

/-- The differential of the jet coordinates: at `w = ((x, y), τ)` it sends `v = ((a, b), c)` to
`(c, -a sin τ + b cos τ - c z, a cos τ + b sin τ + c p)`, where `(τ, p, z)` are the jet coordinates
of `w`. -/
theorem mfderiv_contactElementJetDiffeomorph_apply (w : (ℝ × ℝ) × ℝ)
    (v : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) w) :
    mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) contactElementJetDiffeomorph w v =
      (v.2, -v.1.1 * sin w.2 + v.1.2 * cos w.2 - v.2 * (w.1.1 * cos w.2 + w.1.2 * sin w.2),
        v.1.1 * cos w.2 + v.1.2 * sin w.2 + v.2 * (-w.1.1 * sin w.2 + w.1.2 * cos w.2)) := by
  have hsin := (hasDerivAt_sin w.2).comp_hasFDerivAt w (hasFDerivAt_snd (𝕜 := ℝ) (p := w))
  have hcos := (hasDerivAt_cos w.2).comp_hasFDerivAt w (hasFDerivAt_snd (𝕜 := ℝ) (p := w))
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := w)).fst
  have hy := (hasFDerivAt_fst (𝕜 := ℝ) (p := w)).snd
  have h : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ ↦
      (x.2, -x.1.1 * sin x.2 + x.1.2 * cos x.2, x.1.1 * cos x.2 + x.1.2 * sin x.2)) _ w :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := w)).prodMk
      (((hx.neg.mul hsin).add (hy.mul hcos)).prodMk ((hx.mul hcos).add (hy.mul hsin)))
  have hΨ : ⇑contactElementJetDiffeomorph = fun x : (ℝ × ℝ) × ℝ ↦
      (x.2, -x.1.1 * sin x.2 + x.1.2 * cos x.2, x.1.1 * cos x.2 + x.1.2 * sin x.2) :=
    funext contactElementJetDiffeomorph_apply
  -- Evaluate the derivative on a vector of the model space `ℝ² × ℝ`.
  have key (u : (ℝ × ℝ) × ℝ) : fderiv ℝ (fun x : (ℝ × ℝ) × ℝ ↦
      (x.2, -x.1.1 * sin x.2 + x.1.2 * cos x.2, x.1.1 * cos x.2 + x.1.2 * sin x.2)) w u =
      (u.2, -u.1.1 * sin w.2 + u.1.2 * cos w.2 - u.2 * (w.1.1 * cos w.2 + w.1.2 * sin w.2),
        u.1.1 * cos w.2 + u.1.2 * sin w.2 + u.2 * (-w.1.1 * sin w.2 + w.1.2 * cos w.2)) := by
    rw [h.fderiv]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  rw [hΨ, (hasMFDerivAt_iff_hasFDerivAt.2 h).mfderiv, ← h.fderiv]
  exact key v

/-- **The jet coordinates are a strict contactomorphism**: they pull the one-jet form `dz - p dτ`
of `ℝ × ℝ × ℝ` back to the form `cos τ dx + sin τ dy` of the cover of the space of contact
elements. -/
theorem isStrictContactomorphism_contactElementJetDiffeomorph :
    contactElementJetDiffeomorph.IsStrictContactomorphism contactElementForm
      (innerProductContactForm ℝ) := by
  rw [Diffeomorph.isStrictContactomorphism_def]
  refine Subtype.ext (funext fun w ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  -- A one-form only sees the single entry `v 0` of `v`.
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, SmoothForm.mpullback_apply_one, innerProductContactForm_apply,
    mfderiv_contactElementJetDiffeomorph_apply, contactElementJetDiffeomorph_apply,
    contactElementForm_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
  simp only [RCLike.mul_re, RCLike.re_to_real, RCLike.im_to_real, mul_zero, sub_zero]
  ring

/-! ### The deck transformation of the twisted one-jet space -/

/-- The **deck transformation of the twisted one-jet space** `(τ, p, z) ↦ (τ + π, -p, -z)` of
`ℝ × ℝ × ℝ`. It reverses the sign of the one-jet form `dz - p dτ`
(`TauCeti.mpullback_contactElementJetDeck_innerProductContactForm`), and the jet coordinates carry
the deck transformation `τ ↦ τ + π` of the cover of the space of contact elements to it
(`TauCeti.contactElementJetDiffeomorph_add_pi`). -/
def contactElementJetDeck :
    (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun u := (u.1 + π, -u.2.1, -u.2.2)
  invFun u := (u.1 - π, -u.2.1, -u.2.2)
  left_inv u := by simp
  right_inv u := by simp
  contMDiff_toFun := by
    simp only [Equiv.coe_fn_mk]
    exact ContDiff.contMDiff (by fun_prop)
  contMDiff_invFun := by
    simp only [Equiv.coe_fn_symm_mk]
    exact ContDiff.contMDiff (by fun_prop)

@[simp]
theorem contactElementJetDeck_apply (u : ℝ × ℝ × ℝ) :
    contactElementJetDeck u = (u.1 + π, -u.2.1, -u.2.2) :=
  (rfl)

@[simp]
theorem contactElementJetDeck_symm_apply (u : ℝ × ℝ × ℝ) :
    contactElementJetDeck.symm u = (u.1 - π, -u.2.1, -u.2.2) :=
  (rfl)

/-- The differential of the deck transformation `(τ, p, z) ↦ (τ + π, -p, -z)` is
`(a, b, c) ↦ (a, -b, -c)`. -/
theorem mfderiv_contactElementJetDeck_apply (u : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) u) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) contactElementJetDeck u v = (v.1, -v.2.1, -v.2.2) := by
  have h : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ (x.1 + π, -x.2.1, -x.2.2)) _ u :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := u)).add_const π).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := u)).fst.neg.prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := u)).snd.neg)
  -- Evaluate the derivative on a vector of the model space `ℝ × ℝ × ℝ`.
  have key (w : ℝ × ℝ × ℝ) : fderiv ℝ (fun x : ℝ × ℝ × ℝ ↦ (x.1 + π, -x.2.1, -x.2.2)) u w =
      (w.1, -w.2.1, -w.2.2) := by
    rw [h.fderiv]
    simp
  have hΨ : ⇑contactElementJetDeck = fun x : ℝ × ℝ × ℝ ↦ (x.1 + π, -x.2.1, -x.2.2) :=
    funext contactElementJetDeck_apply
  rw [hΨ, (hasMFDerivAt_iff_hasFDerivAt.2 h).mfderiv, ← h.fderiv]
  exact key v

/-- The deck transformation `(τ, p, z) ↦ (τ + π, -p, -z)` pulls the one-jet form `dz - p dτ` back
to its negative. So it preserves the contact structure `ker (dz - p dτ)` and reverses its
coorientation. -/
theorem mpullback_contactElementJetDeck_innerProductContactForm :
    SmoothForm.mpullback contactElementJetDeck contactElementJetDeck.contMDiff
      (innerProductContactForm ℝ) = -innerProductContactForm ℝ := by
  refine Subtype.ext (funext fun u ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  -- A one-form only sees the single entry `v 0` of `v`.
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, SmoothForm.mpullback_apply_one, mfderiv_contactElementJetDeck_apply,
    contactElementJetDeck_apply]
  refine (innerProductContactForm_apply ℝ _ _).trans ?_
  simp only [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    innerProductContactForm_apply, inner_neg_left]
  ring

/-- The jet coordinates carry the deck transformation `τ ↦ τ + π` of the cover `ℝ² × ℝ` of the
space of contact elements to the deck transformation `(τ, p, z) ↦ (τ + π, -p, -z)` of the twisted
one-jet space. -/
theorem contactElementJetDiffeomorph_add_pi (w : (ℝ × ℝ) × ℝ) :
    contactElementJetDiffeomorph (w.1, w.2 + π) =
      contactElementJetDeck (contactElementJetDiffeomorph w) := by
  simp only [contactElementJetDiffeomorph_apply, contactElementJetDeck_apply, sin_add_pi,
    cos_add_pi]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring

/-! ### The fibres of the space of contact elements -/

/-- **The fibres are one-jet graphs.** The jet coordinates send the line `τ ↦ (q, τ)` over
`q ∈ ℝ²` to the one-jet `τ ↦ (τ, f' τ, f τ)` of `f τ = q₁ cos τ + q₂ sin τ`, which satisfies
`f (τ + π) = -f τ`. The line over `q = 0` goes to the zero section. -/
theorem contactElementJetDiffeomorph_mk (q : ℝ × ℝ) (τ : ℝ) :
    contactElementJetDiffeomorph (q, τ) =
      (τ, deriv (fun t ↦ q.1 * cos t + q.2 * sin t) τ, q.1 * cos τ + q.2 * sin τ) := by
  have h : HasDerivAt (fun t ↦ q.1 * cos t + q.2 * sin t) (-q.1 * sin τ + q.2 * cos τ) τ := by
    convert ((hasDerivAt_cos τ).const_mul q.1).add ((hasDerivAt_sin τ).const_mul q.2) using 1
    ring
  rw [contactElementJetDiffeomorph_apply, h.deriv]

/-- **The fibres of the space of contact elements are Legendrian.** For every `q ∈ ℝ²`, the circle
`θ ↦ (q, θ)` of contact elements at `q` is a Legendrian embedding of `AddCircle π` into
`ℝ² × AddCircle π`. -/
theorem isLegendrianEmbedding_prodMk_contactElementDistribution (q : ℝ × ℝ) :
    IsLegendrianEmbedding 𝓘(ℝ) contactElementDistribution
      (Prod.mk q : AddCircle π → (ℝ × ℝ) × AddCircle π) := by
  have hs : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ (Prod.mk q : AddCircle π → _) :=
    contMDiff_const.prodMk contMDiff_id
  have hd (θ : AddCircle π) (v : TangentSpace 𝓘(ℝ) θ) :
      mfderiv 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (Prod.mk q) θ v = ((0, 0), v) := by
    have h := (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) q θ).prodMk
      (hasMFDerivAt_id (I := 𝓘(ℝ)) θ)
    -- The derivative `(0, id)` of `θ ↦ (q, θ)` evaluates to `((0, 0), v)`.
    exact congr($(h.mfderiv) v)
  refine ⟨⟨isContactDistribution_contactElementDistribution, ?_, ?_, by simp⟩,
    isEmbedding_prodMkRight q⟩
  · refine isImmersion_iff_forall_isImmersionAt.2 fun θ ↦ ?_
    refine (hs.contMDiffOn.isImmersionAt_iff_injective_mfderiv isOpen_univ (Set.mem_univ θ)
      (by simp)).2 fun u v huv ↦ ?_
    rw [hd, hd] at huv
    exact congr(($huv).2)
  · refine isHorizontalMap_iff_range_mfderiv_le.2 fun θ ↦ ?_
    rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, hd]
    exact mem_contactElementDistribution.2 (Submodule.zero_mem _)

end TauCeti
