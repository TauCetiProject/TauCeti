/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Moser
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Topology.VectorBundle.Hom

/-!
# Smooth families of contact forms

A smooth family of one-forms on a manifold `M`, parametrized by a manifold `N`, is represented by
a single smooth one-form `α` on `N × M`, whose *slice* at `t ∈ N` is the form `α_t = ι_t^* α` on
`M`, pulled back along the inclusion `ι_t : y ↦ (t, y)`. This file shows that when the slices are
contact forms for all parameters in an open set `U ⊆ N`, the vector fields which the contact forms
determine pointwise depend smoothly on the parameter in `U` as well as on the point:

* the Reeb vector fields `R_(α_t)`
  (`TauCeti.SmoothForm.contMDiffOn_reebVectorField_mpullback_prodMk`);
* for a second smooth one-form `β` on `N × M`, the horizontal contact-Moser vector fields `Y_t` of
  `(α_t, β_t)`, the solutions of `α_t(Y_t) = 0` and `(ι_(Y_t) dα_t + β_t)|ker α_t = 0`
  (`TauCeti.SmoothForm.contMDiffOn_contactMoserVectorField_mpullback_prodMk`).

Both are maps `(t, y) ↦ (y, X_t(y))` from `N × M` to the tangent bundle of `M`, smooth on `U × M`.
For `N = ℝ` this is the form in which time-dependent vector fields enter the time-dependent flow
`TauCeti.timeDependentFlowOf`. In Gray's stability theorem, `β_t` is the time derivative
`∂_t α_t`, the slice of the Lie derivative of `α` along the time coordinate field, and the flow of
`Y_t` pulls each `α_t` back to a positive multiple of `α_0`.

Being contact is an open condition on the slices: the pairs `(t, y)` such that `α_t` is contact
at `y` form an open subset of `N × M`
(`TauCeti.SmoothForm.isOpen_setOf_isContactFormAt_mpullback_prodMk`); for a single form, its
contact points form an open subset of `M` (`TauCeti.SmoothForm.isOpen_setOf_isContactFormAt`). On a
compact `M` the parameters `t` with `α_t` a contact form form an open subset of `N`
(`TauCeti.SmoothForm.isOpen_setOf_isContactForm_mpullback_prodMk`). A family which is contact
for the parameters of a compact set is therefore contact for the parameters of a neighbourhood.
In particular, for one-forms `α` and `β` on a compact `M`, the parameters `t` with `α + t β` a
contact form form an open subset of `ℝ` (`TauCeti.SmoothForm.isOpen_setOf_isContactForm_add_smul`),
so small perturbations of a contact form along a line are contact
(`TauCeti.SmoothForm.IsContactForm.eventually_isContactForm_add_smul`).

The proofs read the slices as families of forms along the projection `N × M → M`. The slices of a
smooth form are jointly smooth (`TauCeti.SmoothForm.contMDiff_mpullback_prodMk`), and so are their
exterior derivatives (`TauCeti.SmoothForm.contMDiff_mextDeriv_mpullback_prodMk`). The pointwise
constructions then depend smoothly on the parameter
(`TauCeti.SmoothForm.contMDiffAt_sectionAlong_reebVectorField`,
`TauCeti.SmoothForm.contMDiffAt_sectionAlong_contactMoserVectorField`).

## Main results

* `TauCeti.SmoothForm.isOpen_setOf_isContactFormAt_mpullback_prodMk`: the contact points of the
  slices form an open set; `TauCeti.SmoothForm.isOpen_setOf_isContactForm_mpullback_prodMk`: on a
  compact manifold, so do the parameters of the contact slices.
* `TauCeti.SmoothForm.isOpen_setOf_isContactFormAt`: the contact points of a single form are open.
* `TauCeti.SmoothForm.isOpen_setOf_isContactForm_add_smul`: on a compact manifold, the contact
  parameters of a line of one-forms form an open set, so small perturbations of a contact form
  along a line are contact (`TauCeti.SmoothForm.IsContactForm.eventually_isContactForm_add_smul`).
* `TauCeti.SmoothForm.contMDiffOn_reebVectorField_mpullback_prodMk`: the Reeb vector fields of the
  slices depend smoothly on the parameter in an open set where the slices are contact.
* `TauCeti.SmoothForm.contMDiffOn_contactMoserVectorField_mpullback_prodMk`: the contact-Moser
  vector fields of the slices depend smoothly on the parameter in an open set where the slices are
  contact.
* `TauCeti.SmoothForm.contMDiff_reebVectorField_mpullback_prodMk` and
  `TauCeti.SmoothForm.contMDiff_contactMoserVectorField_mpullback_prodMk`: the global versions, when
  every slice is contact.
* `TauCeti.SmoothForm.contMDiff_apply_reebVectorField_mpullback_prodMk`: when every slice is
  contact, the Reeb components `(t, y) ↦ β_t(R_(α_t)(y))` of a second family form a smooth
  function; `TauCeti.SmoothForm.contMDiffAt_apply_reebVectorField_mpullback_prodMk` is the version
  at a point `p`, for slices that are contact at the points near `p`.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Theorem 2.2.2 (Gray stability).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

variable {E H M EN HN N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- **The contact points of the slices of a form are open.** For a smooth one-form `α` on
`N × M`, the set of pairs `(t, y)` such that the slice `α_t = ι_t^* α` is contact at `y` is open. -/
theorem isOpen_setOf_isContactFormAt_mpullback_prodMk (α : SmoothForm (J.prod I) (N × M) ℝ 1) :
    IsOpen {p : N × M | IsContactFormAt
      (mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) α).val p.2} := by
  by_cases hodd : Odd (finrank ℝ E)
  · -- In odd dimension, the contact points are those where the contact flat map is invertible.
    simp_rw [isContactFormAt_iff_isInvertible_contactFlat hodd]
    -- The bundles and the base map are given explicitly: unification would otherwise read the
    -- section along the identity of `M`.
    exact Continuous.isOpen_setOf_clm_bundle_isInvertible (𝕜 := ℝ) (F₁ := E)
      (F₂ := E →L[ℝ] ℝ) (E₁ := TangentSpace I) (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
      (b := Prod.snd)
      (ϕ := fun p : N × M ↦
        (mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) α).contactFlat p.2)
      (ContMDiff.continuous fun p ↦ contMDiffAt_sectionAlong_contactFlat (b := Prod.snd)
        (α := fun q : N × M ↦ mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) α)
        (contMDiff_mpullback_prodMk α p) (contMDiff_mextDeriv_mpullback_prodMk α p))
  · -- In even dimension no one-form is contact anywhere.
    convert isOpen_empty using 1
    refine Set.eq_empty_of_forall_notMem fun p hp ↦ hodd ?_
    exact (isContactFormAt_iff_isContact.1 hp).odd_finrank (isAlt_bilinFormAt _ p.2)

/-- **The contact points of a form are open.** For a smooth one-form `α` on `M`, the set of points
at which `α` is contact is open. It is the set of contact points of the constant family
`(t, y) ↦ α_y` on `ℝ × M`, at the parameter `0`. -/
theorem isOpen_setOf_isContactFormAt (α : SmoothForm I M ℝ 1) :
    IsOpen {x | IsContactFormAt α.val x} := by
  have h := (isOpen_setOf_isContactFormAt_mpullback_prodMk
    (mpullback (Prod.snd : ℝ × M → M) (contMDiff_snd (I := 𝓘(ℝ, ℝ))) α)).preimage
      (continuous_const.prodMk continuous_id : Continuous fun x : M ↦ ((0 : ℝ), x))
  simpa only [mpullback_prodMk_mpullback_snd, Set.preimage_ofPred_eq] using h

/-- **Contact slices form an open set of parameters on a compact manifold.** If `M` is compact,
the set of parameters `t ∈ N` such that the slice `α_t = ι_t^* α` of a smooth one-form `α` on
`N × M` is a contact form is open. -/
theorem isOpen_setOf_isContactForm_mpullback_prodMk [CompactSpace M]
    (α : SmoothForm (J.prod I) (N × M) ℝ 1) :
    IsOpen
      {t : N | (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm} := by
  refine isOpen_iff_mem_nhds.2 fun t ht ↦ ?_
  -- By compactness of `M`, the open set of contact points contains `V × M` for a neighbourhood
  -- `V` of `t`.
  have h : ∀ᶠ s in 𝓝 t, ∀ y ∈ Set.univ,
      IsContactFormAt (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val y :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ ↦
      (isOpen_setOf_isContactFormAt_mpullback_prodMk α).mem_nhds (x := (t, y))
        (isContactForm_iff_forall_isContactFormAt.1 ht y)
  filter_upwards [h] with s hs
  exact isContactForm_iff_forall_isContactFormAt.2 fun y ↦ hs y (Set.mem_univ y)

/-- **Being contact is open along a line.** On a compact manifold, the parameters `t` for which
`α + t β` is a contact form form an open subset of `ℝ`. -/
theorem isOpen_setOf_isContactForm_add_smul [CompactSpace M] (α β : SmoothForm I M ℝ 1) :
    IsOpen {t : ℝ | (α + t • β).IsContactForm} := by
  -- The slices of the family `lineMapFamily α (α + β)` with time function `id` are `α + t β`.
  simpa only [mpullback_prodMk_lineMapFamily, add_sub_cancel_left, id] using
    isOpen_setOf_isContactForm_mpullback_prodMk (lineMapFamily α (α + β) contDiff_id)

/-- **Small perturbations of a contact form are contact.** On a compact manifold, if `α` is a
contact form then so is `α + t β` for every small enough `t`, whatever the one-form `β`. -/
theorem IsContactForm.eventually_isContactForm_add_smul [CompactSpace M]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) (β : SmoothForm I M ℝ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (α + t • β).IsContactForm :=
  (isOpen_setOf_isContactForm_add_smul α β).mem_nhds (by simpa using hα)

/-- **Reeb vector fields of a smooth family of contact forms.** If the slices `α_t = ι_t^* α` of a
smooth one-form `α` on `N × M` are contact forms for all `t` in an open set `U ⊆ N`, then the Reeb
vector fields `R_(α_t)` depend smoothly on `t ∈ U`: the map `(t, y) ↦ (y, R_(α_t)(y))` is smooth on
`U × M`. -/
theorem contMDiffOn_reebVectorField_mpullback_prodMk (α : SmoothForm (J.prod I) (N × M) ℝ 1)
    {U : Set N} (hU : IsOpen U)
    (hc : ∀ t ∈ U, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm) :
    ContMDiffOn (J.prod I) I.tangent ∞ (fun p : N × M ↦
      (⟨p.2, (mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) α).reebVectorField
        p.2⟩ : TangentBundle I M)) (U ×ˢ Set.univ) := fun p hp ↦
  (contMDiffAt_sectionAlong_reebVectorField (b := Prod.snd)
    (α := fun q : N × M ↦ mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) α)
    (Filter.mem_of_superset ((hU.preimage continuous_fst).mem_nhds hp.1) fun q hq ↦
      isContactForm_iff_forall_isContactFormAt.1 (hc q.1 hq) q.2)
    (contMDiff_mpullback_prodMk α p)
    (contMDiff_mextDeriv_mpullback_prodMk α p)).contMDiffWithinAt

/-- **Reeb vector fields of a smooth family of contact forms.** If every slice `α_t = ι_t^* α` of
a smooth one-form `α` on `N × M` is a contact form, then the Reeb vector fields `R_(α_t)` depend
smoothly on `t`: the map `(t, y) ↦ (y, R_(α_t)(y))` is smooth. -/
theorem contMDiff_reebVectorField_mpullback_prodMk (α : SmoothForm (J.prod I) (N × M) ℝ 1)
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm) :
    ContMDiff (J.prod I) I.tangent ∞ (fun p : N × M ↦
      (⟨p.2, (mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) α).reebVectorField
        p.2⟩ : TangentBundle I M)) := by
  rw [← contMDiffOn_univ, ← Set.univ_prod_univ]
  exact contMDiffOn_reebVectorField_mpullback_prodMk α isOpen_univ fun t _ ↦ hc t

/-- **Reeb components of a smooth family of one-forms, at a point.** If the slices
`α_t = ι_t^* α` of a smooth one-form `α` on `N × M` are contact forms at `y` for all `(t, y)` near
`p`, and `β` is a second smooth one-form on `N × M` with slices `β_t`, then the function
`(t, y) ↦ β_t(R_(α_t)(y))` on `N × M` is smooth at `p`. -/
theorem contMDiffAt_apply_reebVectorField_mpullback_prodMk
    (α β : SmoothForm (J.prod I) (N × M) ℝ 1) {p : N × M}
    (hc : ∀ᶠ q in 𝓝 p, IsContactFormAt
      (mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) α).val q.2) :
    ContMDiffAt (J.prod I) 𝓘(ℝ) ∞ (fun q : N × M ↦
      (mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) β).val q.2
        ![(mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) α).reebVectorField
          q.2]) p := by
  have hβ := (contMDiffAt_sectionAlong_degreeOneEquiv_iff (b := Prod.snd)
    (α := fun q : N × M ↦ mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) β)).2
    (contMDiff_mpullback_prodMk β p)
  have hR := contMDiffAt_sectionAlong_reebVectorField (b := Prod.snd)
    (α := fun q : N × M ↦ mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) α)
    hc (contMDiff_mpullback_prodMk α p) (contMDiff_mextDeriv_mpullback_prodMk α p)
  simpa [degreeOneEquiv_apply_apply_vec] using hβ.clm_bundle_apply_scalar hR

/-- **Reeb components of a smooth family of one-forms.** If every slice `α_t = ι_t^* α` of a
smooth one-form `α` on `N × M` is a contact form, and `β` is a second smooth one-form on `N × M`
with slices `β_t`, then the function `(t, y) ↦ β_t(R_(α_t)(y))` on `N × M` is smooth. -/
theorem contMDiff_apply_reebVectorField_mpullback_prodMk
    (α β : SmoothForm (J.prod I) (N × M) ℝ 1)
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm) :
    ContMDiff (J.prod I) 𝓘(ℝ) ∞ fun p : N × M ↦
      (mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) β).val p.2
        ![(mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) α).reebVectorField
          p.2] := fun _ ↦
  contMDiffAt_apply_reebVectorField_mpullback_prodMk α β
    (.of_forall fun q ↦ isContactForm_iff_forall_isContactFormAt.1 (hc q.1) q.2)

/-- **Contact-Moser vector fields of a smooth family of contact forms.** If the slices
`α_t = ι_t^* α` of a smooth one-form `α` on `N × M` are contact forms for all `t` in an open set
`U ⊆ N`, and `β` is a second smooth one-form on `N × M` with slices `β_t`, then the horizontal
contact-Moser vector fields `Y_t` of `(α_t, β_t)` depend smoothly on `t ∈ U`: the map
`(t, y) ↦ (y, Y_t(y))` is smooth on `U × M`. -/
theorem contMDiffOn_contactMoserVectorField_mpullback_prodMk
    (α β : SmoothForm (J.prod I) (N × M) ℝ 1) {U : Set N} (hU : IsOpen U)
    (hc : ∀ t ∈ U, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm) :
    ContMDiffOn (J.prod I) I.tangent ∞ (fun p : N × M ↦
      (⟨p.2, (mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id)
        α).contactMoserVectorField
          (mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) β) p.2⟩ :
        TangentBundle I M)) (U ×ˢ Set.univ) := fun p hp ↦
  (contMDiffAt_sectionAlong_contactMoserVectorField (b := Prod.snd)
    (α := fun q : N × M ↦ mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) α)
    (β := fun q : N × M ↦ mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) β)
    (Filter.mem_of_superset ((hU.preimage continuous_fst).mem_nhds hp.1) fun q hq ↦
      isContactForm_iff_forall_isContactFormAt.1 (hc q.1 hq) q.2)
    (contMDiff_mpullback_prodMk α p)
    (contMDiff_mextDeriv_mpullback_prodMk α p) (contMDiff_mpullback_prodMk β p)).contMDiffWithinAt

/-- **Contact-Moser vector fields of a smooth family of contact forms.** If every slice
`α_t = ι_t^* α` of a smooth one-form `α` on `N × M` is a contact form, and `β` is a second smooth
one-form on `N × M` with slices `β_t`, then the horizontal contact-Moser vector fields `Y_t` of
`(α_t, β_t)` depend smoothly on `t`: the map `(t, y) ↦ (y, Y_t(y))` is smooth. -/
theorem contMDiff_contactMoserVectorField_mpullback_prodMk
    (α β : SmoothForm (J.prod I) (N × M) ℝ 1)
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm) :
    ContMDiff (J.prod I) I.tangent ∞ (fun p : N × M ↦
      (⟨p.2, (mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id)
        α).contactMoserVectorField
          (mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) β) p.2⟩ :
        TangentBundle I M)) := by
  rw [← contMDiffOn_univ, ← Set.univ_prod_univ]
  exact contMDiffOn_contactMoserVectorField_mpullback_prodMk α β isOpen_univ fun t _ ↦ hc t

end TauCeti.SmoothForm
