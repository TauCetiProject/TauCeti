/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Distribution
public import TauCeti.Geometry.Contact.Volume

/-!
# The volume criterion for contact structures

A one-form `α` on a manifold of dimension `2 n + 1` is a contact form exactly when `α ∧ (dα)ⁿ`
vanishes nowhere (`TauCeti.SmoothForm.isContactForm_iff_wedge_wedgePow_apply_ne_zero`). A contact
structure `D` (`TauCeti.IsContactDistribution`) is defined instead by the nondegeneracy of its
line-valued Levi form `L_D : D × D → TM ⧸ D`, with no defining form chosen, and in general it is the
kernel of no global one-form. This file states the volume criterion for contact structures, through
their local defining forms.

* **The pointwise criterion.** Let `D` be a `C¹` distribution and `α` a smooth one-form whose
  kernel is `D` near `x`. The Levi form of `D` is nondegenerate at `x`, that is,
  `u ↦ L_D (u, ·)` is an isomorphism `D_x ≃ Hom(D_x, T_x M ⧸ D_x)`, exactly when
  `(α ∧ (dα)ⁿ)ₓ ≠ 0`
  (`TauCeti.bijective_distributionLeviForm_iff_wedge_wedgePow_apply_ne_zero`). So the volume
  criterion and the Levi nondegeneracy are the same condition, read through any local defining
  form. Both are equivalent to `α` being a contact form at `x`: `α_x` identifies the contact line
  `T_x M ⧸ D_x` with `ℝ` and carries `L_D` to `dα_x` on `D_x`
  (`TauCeti.RoughForm.isContactFormAt_iff_bijective_distributionLeviForm`), and
  `α ∧ (dα)ⁿ ≠ 0` at `x` exactly when `dα_x` is nondegenerate on `ker α_x`
  (`TauCeti.SmoothForm.isContactFormAt_iff_wedge_wedgePow_apply_ne_zero`).
* **Local defining forms.** Every smooth one-form defining a contact structure near `x` satisfies
  `(α ∧ (dα)ⁿ)ₓ ≠ 0` (`TauCeti.IsContactDistribution.wedge_wedgePow_apply_ne_zero`). In
  particular a local contact form, a smooth one-form on an open subset `U` with kernel `D` there,
  satisfies the volume criterion on all of its domain
  (`TauCeti.IsContactDistribution.wedge_wedgePow_apply_ne_zero_of_kerDistribution_eq`).
* **The criterion for hyperplane fields.** A `C^k` hyperplane field, `1 ≤ k`, which near every
  point `x` is the kernel of a smooth one-form `α` with `(α ∧ (dα)ⁿ)ₓ ≠ 0` is a contact structure
  (`TauCeti.IsContactDistribution.of_forall_exists_wedge_wedgePow_apply_ne_zero`). On a Hausdorff
  manifold every smooth contact structure is near each point the kernel of a smooth one-form, so
  for smooth hyperplane fields this is a characterization
  (`TauCeti.isContactDistribution_iff_forall_exists_wedge_wedgePow_apply_ne_zero`).

For instance, the hyperplane field of contact elements of the plane is a contact structure, the
kernel of no global one-form (`TauCeti.not_exists_smoothForm_ker_eq_contactElementDistribution`),
and the criterion applies to it through its local defining forms.

## Main results

* `TauCeti.bijective_distributionLeviForm_iff_wedge_wedgePow_apply_ne_zero`: the Levi form of a
  `C¹` distribution is nondegenerate at `x` exactly when a local defining form satisfies
  `(α ∧ (dα)ⁿ)ₓ ≠ 0`.
* `TauCeti.IsContactDistribution.wedge_wedgePow_apply_ne_zero`,
  `TauCeti.IsContactDistribution.wedge_wedgePow_apply_ne_zero_of_kerDistribution_eq`: local
  defining forms of a contact structure satisfy the volume criterion.
* `TauCeti.IsContactDistribution.of_forall_exists_wedge_wedgePow_apply_ne_zero`,
  `TauCeti.isContactDistribution_iff_forall_exists_wedge_wedgePow_apply_ne_zero`: a hyperplane
  field is a contact structure exactly when it is locally the kernel of one-forms satisfying the
  volume criterion.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Section 1.1 (the condition `α ∧ (dα)ⁿ ≠ 0` for local defining forms, Lemma 1.1.3).
-/

public section

noncomputable section

open Filter Function Module
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {n : ℕ} {k : ℕ∞ω} {D : Π x : M, Submodule ℝ (TangentSpace I x)}

/-- **The volume criterion for the Levi form.** Let `D` be a `C¹` distribution on a manifold of
dimension `2 n + 1`, and let `α` be a smooth one-form whose kernel is `D` near `x`. The Levi form of
`D` is nondegenerate at `x`, that is, `u ↦ L_D (u, ·)` is an isomorphism from `D x` onto
`Hom(D x, T_x M ⧸ D x)`, exactly when `(α ∧ (dα)ⁿ)ₓ ≠ 0`. -/
theorem bijective_distributionLeviForm_iff_wedge_wedgePow_apply_ne_zero {r : ℕ}
    (hD : IsContMDiffDistribution I 1 r D) (hn : finrank ℝ E = 2 * n + 1)
    {α : SmoothForm I M ℝ 1} {x : M} (hαD : ∀ᶠ y in 𝓝 x, α.kerDistribution y = D y) :
    Bijective (distributionLeviForm D x) ↔
      (SmoothForm.wedge α ((mextDerivₗ I 1 α).wedgePow n)).val x ≠ 0 := by
  obtain ⟨U, hU, hxU, X, hX⟩ := isContMDiffDistribution_iff.1 hD x
  rw [← SmoothForm.isContactFormAt_iff_wedge_wedgePow_apply_ne_zero hn,
    RoughForm.isContactFormAt_iff_bijective_distributionLeviForm hX (hU.mem_nhds hxU)
      (α.mdifferentiableAt x)
      (hαD.mono fun y hy ↦ (SmoothForm.kerDistribution_eq_ker α y).symm.trans hy)]
  refine (and_iff_right_of_imp fun hL hα ↦ ?_).symm
  /- If `α_x = 0`, then `D x` is all of `T_x M`, so the contact line `T_x M ⧸ D x` is zero and the
  Levi form vanishes. Being injective, it then forces `D x = 0`, while `T_x M` has positive
  dimension. -/
  have htop : D x = ⊤ := by
    rw [← hαD.self_of_nhds, SmoothForm.kerDistribution_eq_top_iff]
    exact hα
  have : Subsingleton (TangentSpace I x ⧸ D x) := Submodule.Quotient.subsingleton_iff.2 htop
  have hzero (u : D x) : u = 0 :=
    hL.injective (LinearMap.ext fun _ ↦ Subsingleton.elim _ _ :
      distributionLeviForm D x u = distributionLeviForm D x 0)
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (by omega : 0 < finrank ℝ E)
  exact hv (congrArg Subtype.val (hzero ⟨v, htop ▸ Submodule.mem_top⟩))

namespace IsContactDistribution

/-- **Local defining forms of a contact structure satisfy the volume criterion.** On a manifold of
dimension `2 n + 1`, if the kernel of a smooth one-form `α` is the `C^k` contact structure `D`
near `x`, with `1 ≤ k`, then `(α ∧ (dα)ⁿ)ₓ ≠ 0`. -/
theorem wedge_wedgePow_apply_ne_zero (hD : IsContactDistribution I k D) (hk : 1 ≤ k)
    (hn : finrank ℝ E = 2 * n + 1) {α : SmoothForm I M ℝ 1} {x : M}
    (hαD : ∀ᶠ y in 𝓝 x, α.kerDistribution y = D y) :
    (SmoothForm.wedge α ((mextDerivₗ I 1 α).wedgePow n)).val x ≠ 0 :=
  (bijective_distributionLeviForm_iff_wedge_wedgePow_apply_ne_zero
    (hD.isContMDiffDistribution.of_le hk) hn hαD).1 (hD.bijective_distributionLeviForm x)

/-- **Local contact forms satisfy the volume criterion on their domain.** Let `D` be a `C^k`
contact structure, with `1 ≤ k`, on a manifold of dimension `2 n + 1`, and let `α` be a smooth
one-form on an open subset `U` whose kernel is `D` at every point of `U`. Then `α ∧ (dα)ⁿ` vanishes
nowhere on `U`. -/
theorem wedge_wedgePow_apply_ne_zero_of_kerDistribution_eq (hD : IsContactDistribution I k D)
    (hk : 1 ≤ k) (hn : finrank ℝ E = 2 * n + 1) {U : TopologicalSpace.Opens M}
    {α : SmoothForm I U ℝ 1} (hαD : α.kerDistribution = fun y : U ↦ D y) (y : U) :
    (SmoothForm.wedge α ((mextDerivₗ I 1 α).wedgePow n)).val y ≠ 0 :=
  (hD.comp_subtypeVal hk U).wedge_wedgePow_apply_ne_zero hk hn (.of_forall (congrFun hαD))

/-- **The volume criterion detects contact structures.** On a manifold of dimension `2 n + 1`, a
`C^k` hyperplane field `D`, with `1 ≤ k`, which near every point `x` is the kernel of a smooth
one-form `α` with `(α ∧ (dα)ⁿ)ₓ ≠ 0` is a contact structure. -/
theorem of_forall_exists_wedge_wedgePow_apply_ne_zero
    (hD : IsContMDiffDistribution I k (finrank ℝ E - 1) D) (hk : 1 ≤ k)
    (hn : finrank ℝ E = 2 * n + 1)
    (h : ∀ x, ∃ α : SmoothForm I M ℝ 1, (∀ᶠ y in 𝓝 x, α.kerDistribution y = D y) ∧
      (SmoothForm.wedge α ((mextDerivₗ I 1 α).wedgePow n)).val x ≠ 0) :
    IsContactDistribution I k D := by
  refine ⟨hD, fun x ↦ ?_, fun x ↦ ?_⟩
  · -- A smooth one-form whose volume form is nonzero at `x` is nonzero there, and its kernel at
    -- `x` is `D x`.
    obtain ⟨α, hαD, hα⟩ := h x
    rw [← hαD.self_of_nhds, Ne, SmoothForm.kerDistribution_eq_top_iff]
    exact ((SmoothForm.isContactFormAt_iff_wedge_wedgePow_apply_ne_zero hn α x).2 hα).ne_zero
  · obtain ⟨α, hαD, hα⟩ := h x
    exact (bijective_distributionLeviForm_iff_wedge_wedgePow_apply_ne_zero (hD.of_le hk) hn
      hαD).2 hα

end IsContactDistribution

/-- **The volume criterion for contact structures.** On a Hausdorff manifold of dimension
`2 n + 1`, a smooth hyperplane field `D` is a contact structure exactly when near every point `x`
it is the kernel of a smooth one-form `α` with `(α ∧ (dα)ⁿ)ₓ ≠ 0`. Every smooth one-form defining
a contact structure near `x` then has this property
(`TauCeti.IsContactDistribution.wedge_wedgePow_apply_ne_zero`). -/
theorem isContactDistribution_iff_forall_exists_wedge_wedgePow_apply_ne_zero [T2Space M]
    [IsManifold I ∞ M] (hD : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) D)
    (hn : finrank ℝ E = 2 * n + 1) :
    IsContactDistribution I ∞ D ↔ ∀ x, ∃ α : SmoothForm I M ℝ 1,
      (∀ᶠ y in 𝓝 x, α.kerDistribution y = D y) ∧
        (SmoothForm.wedge α ((mextDerivₗ I 1 α).wedgePow n)).val x ≠ 0 := by
  refine ⟨fun h x ↦ ?_, IsContactDistribution.of_forall_exists_wedge_wedgePow_apply_ne_zero hD
    (by simp) hn⟩
  obtain ⟨α, hαD⟩ := h.exists_smoothForm_eventually_kerDistribution_eq x
  exact ⟨α, hαD, h.wedge_wedgePow_apply_ne_zero (by simp) hn hαD⟩

end TauCeti
