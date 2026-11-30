/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Gray.Diffeotopy

/-!
# Gray stability for small perturbations of a contact form

Let `α` be a contact form on a compact manifold `M` without boundary, and let `β` be any smooth
one-form on `M`. This file shows that the straight-line perturbations `α + t β` of `α` behave as
Gray's stability theorem predicts.

* **Being contact is open along the line.** The parameters `t` for which `α + t β` is a contact
  form form an open subset of `ℝ` (`TauCeti.SmoothForm.isOpen_setOf_isContactForm_add_smul`). It is
  the set of contact parameters of the family `t ↦ α + t β`, read as a form on `ℝ × M`
  (`TauCeti.SmoothForm.lineMapFamily`). So if `α` is contact, so is `α + t β` for every small
  enough `t` (`TauCeti.SmoothForm.IsContactForm.eventually_isContactForm_add_smul`).
* **Gray stability along a segment.** If `α + t β` is a contact form for every `t ∈ [0, 1]`, then
  there are a diffeotopy `Φ` of `M` and a positive function `g` with
  `Φ_t^* (α + t β) = g_t α` for every `t ∈ [0, 1]`
  (`TauCeti.SmoothForm.exists_diffeotopy_mpullback_add_smul_eq_pos_smul`). This is Gray's theorem
  `TauCeti.SmoothForm.exists_diffeotopy_mpullback_eq_pos_smul` for the family `α + t β`.
* **Small perturbations.** Combining the two, for every one-form `β` and every small enough `ε`,
  the family `α_t = α + t ε β`, `t ∈ [0, 1]`, is carried to `α` by a diffeotopy up to a positive
  multiplier
  (`TauCeti.SmoothForm.IsContactForm.eventually_exists_diffeotopy_mpullback_add_smul_eq_pos_smul`).
  In particular every contact form `α + ε β` close enough to `α` along this line defines a contact
  structure isotopic to `ker α`.

The positive multiplier cannot be dropped: for `β = α` the forms `α + t α = (1 + t) α` have the
same kernel, but their contact volumes differ
(`TauCeti.SmoothForm.IsContactForm.contactVolume_smul`). Compactness of `M` is used both for the
openness and for the completeness of the Gray vector field.

## Main results

* `TauCeti.SmoothForm.isOpen_setOf_isContactForm_add_smul`: the contact parameters of a line of
  one-forms form an open set.
* `TauCeti.SmoothForm.IsContactForm.eventually_isContactForm_add_smul`: small perturbations of a
  contact form along a line are contact.
* `TauCeti.SmoothForm.exists_diffeotopy_mpullback_add_smul_eq_pos_smul`: Gray stability along a
  segment of contact forms.
* `TauCeti.SmoothForm.IsContactForm.eventually_exists_diffeotopy_mpullback_add_smul_eq_pos_smul`:
  Gray stability for small perturbations.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Theorem 2.2.2 (Gray stability).
* J. W. Gray, *Some global properties of contact structures*, Annals of Mathematics 69 (1959),
  421–450.
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {α β : SmoothForm I M ℝ 1}

variable [FiniteDimensional ℝ E] [CompactSpace M]

/-- **Being contact is open along a line.** On a compact manifold, the parameters `t` for which
`α + t β` is a contact form form an open subset of `ℝ`. -/
theorem isOpen_setOf_isContactForm_add_smul (α β : SmoothForm I M ℝ 1) :
    IsOpen {t : ℝ | (α + t • β).IsContactForm} := by
  -- The slices of the family `lineMapFamily α (α + β)` with time function `id` are `α + t β`.
  simpa only [mpullback_prodMk_lineMapFamily, add_sub_cancel_left, id] using
    isOpen_setOf_isContactForm_mpullback_prodMk (lineMapFamily α (α + β) contDiff_id)

/-- **Small perturbations of a contact form are contact.** On a compact manifold, if `α` is a
contact form then so is `α + t β` for every small enough `t`, whatever the one-form `β`. -/
theorem IsContactForm.eventually_isContactForm_add_smul (hα : α.IsContactForm)
    (β : SmoothForm I M ℝ 1) : ∀ᶠ t in 𝓝 (0 : ℝ), (α + t • β).IsContactForm :=
  (isOpen_setOf_isContactForm_add_smul α β).mem_nhds (by simpa using hα)

variable [I.Boundaryless] [T2Space M]

/-- **Gray's stability theorem along a segment.** Let `M` be compact, Hausdorff and without
boundary, and let `α` and `β` be smooth one-forms on `M` such that `α + t β` is a contact form for
every `t ∈ [0, 1]`. Then there are a diffeotopy `Φ` of `M` and a positive function `g` with
`Φ_t^* (α + t β) = g_t α` for every `t ∈ [0, 1]`. -/
theorem exists_diffeotopy_mpullback_add_smul_eq_pos_smul
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (α + t • β).IsContactForm) :
    ∃ Φ : Diffeotopy I ∞ M, ∃ g : unitInterval → M → ℝ, (∀ t x, 0 < g t x) ∧
      ∀ (t : unitInterval) (x : M),
        TauCeti.mpullback I I (fun y ↦ Φ (t, y)) (α + (t : ℝ) • β).val x = g t x • α.val x := by
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        (lineMapFamily α (α + β) contDiff_id)).IsContactForm := by
    rw [mpullback_prodMk_lineMapFamily, add_sub_cancel_left, id]
    exact h t ht
  simpa only [mpullback_prodMk_lineMapFamily, add_sub_cancel_left, id, zero_smul, add_zero] using
    exists_diffeotopy_mpullback_eq_pos_smul hc

/-- **Gray stability for small perturbations of a contact form.** Let `α` be a contact form on a
compact Hausdorff manifold `M` without boundary and `β` any smooth one-form on `M`. For every small
enough `ε`, there are a diffeotopy `Φ` of `M` and a positive function `g` with
`Φ_t^* (α + t ε β) = g_t α` for every `t ∈ [0, 1]`: the family `α + t ε β` is carried to `α` up
to a positive multiplier. -/
theorem IsContactForm.eventually_exists_diffeotopy_mpullback_add_smul_eq_pos_smul
    (hα : α.IsContactForm) (β : SmoothForm I M ℝ 1) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ Φ : Diffeotopy I ∞ M, ∃ g : unitInterval → M → ℝ, (∀ t x, 0 < g t x) ∧
      ∀ (t : unitInterval) (x : M),
        TauCeti.mpullback I I (fun y ↦ Φ (t, y)) (α + ((t : ℝ) * ε) • β).val x =
          g t x • α.val x := by
  obtain ⟨δ, hδ, hcontact⟩ := Metric.eventually_nhds_iff.1 (hα.eventually_isContactForm_add_smul β)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε
  -- For `t ∈ [0, 1]`, the parameter `t ε` is at most `|ε| < δ` away from `0`.
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (α + t • ε • β).IsContactForm := by
    rw [smul_smul]
    refine hcontact ?_
    rw [Real.dist_0_eq_abs, abs_mul, abs_of_nonneg ht.1]
    rw [Metric.mem_ball, Real.dist_0_eq_abs] at hε
    nlinarith [abs_nonneg ε, ht.2]
  simpa only [smul_smul] using exists_diffeotopy_mpullback_add_smul_eq_pos_smul h

end TauCeti.SmoothForm
