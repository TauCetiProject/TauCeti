/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Modal.CanonicalModel
public import TauCeti.Logic.Modal.Convergent
public import TauCeti.Logic.Modal.System

/-!
# Canonicity of the Geach schemas

In the canonical model of a set `Ax` of extra axioms, `n` steps of the canonical relation lead from
`Γ` to `Δ` exactly when `Δ` contains `φ` whenever `Γ` contains `□ⁿφ`
(`TauCeti.Modal.relPow_canonicalRel_iff`). With this description, the Geach axiom
`◇ʰ□ⁱφ → □ʲ◇ᵏφ` makes the canonical relation `(h, i, j, k)`-convergent: the two sets of formulas
that a common successor of `y` and `z` must contain are jointly consistent.

## Main statements

* `TauCeti.Modal.convergent_canonicalRel`: if every instance of the Geach schema with parameters
  `(h, i, j, k)` is a theorem, the canonical relation is `(h, i, j, k)`-convergent.
* `TauCeti.Modal.equivalence_canonicalRel`: if every instance of T and of 5 is a theorem, as in
  S5, the canonical relation is an equivalence relation.
* `TauCeti.Modal.canonicalRel_iff_forall_box_mem_iff`: when the canonical relation is an
  equivalence relation, two canonical worlds are related exactly when they contain the same boxed
  formulas.

## References

* James Garson, *Modal Logic*, Stanford Encyclopedia of Philosophy, revision of 23 January 2023,
  §9, reporting the canonicity of the Geach schemas due to Lemmon and Scott.
* E. J. Lemmon and D. Scott, *An Introduction to Modal Logic*, Blackwell, 1977.
* Richard Zach, *Boxes and Diamonds*, Fall 2025, Theorem 4.16, p. 71, for the schemas D, T, B, 4
  and 5.
-/

public section

universe u

namespace TauCeti.Modal

open Formula Relation

variable {α : Type u} {Ax : Set (Formula α)}

/-- **Canonicity of the Geach schemas.** If every instance of `◇ʰ□ⁱφ → □ʲ◇ᵏφ` is a theorem, the
canonical relation is `(h, i, j, k)`-convergent. -/
theorem convergent_canonicalRel {h i j k : ℕ} (hAx : ∀ φ ∈ geachAxioms h i j k, Proves Ax φ) :
    Convergent h i j k (canonicalRel Ax) := by
  refine convergent_iff.mpr fun x y z hxy hxz => ?_
  have hz : ∀ φ, Derives Ax (box^[k] ⁻¹' z.val) φ → φ ∈ box^[k] ⁻¹' z.val :=
    fun _ hd => z.property.derives_iff.mp hd.box_iterate
  have hc : Consistent Ax (box^[i] ⁻¹' y.val ∪ box^[k] ⁻¹' z.val) := by
    refine consistent_iff.mpr fun hd => ?_
    obtain ⟨χ, hχ, hd⟩ := hd.exists_imp_of_union (nonempty_of_forall_derives_mem hz)
      (directedOn_of_forall_derives_mem hz)
    rw [← neg_def] at hd
    have hy : box^[i] χ.neg ∈ y.val := y.property.derives_iff.mp hd.box_iterate
    have hg := x.property.derives_iff.mp (hAx _ (mem_geachAxioms.mpr ⟨χ.neg, rfl⟩)).derives
    rw [geachFormula_def, x.property.imp_mem_iff, dia_iterate_mem_iff_exists_relPow_canonicalRel,
      box_iterate_mem_iff_forall_relPow_canonicalRel] at hg
    obtain ⟨u, hzu, hu⟩ := dia_iterate_mem_iff_exists_relPow_canonicalRel.mp
      ((hg.resolve_left (not_not.mpr ⟨y, hxy, hy⟩)) z hxz)
    exact u.property.neg_mem_iff.mp hu
      (box_iterate_mem_iff_forall_relPow_canonicalRel.mp hχ u hzu)
  obtain ⟨u, hsub, hu⟩ := exists_isMaxConsistent_of_consistent hc
  exact ⟨⟨u, hu⟩, relPow_canonicalRel_iff.mpr fun φ hφ => hsub (Or.inl hφ),
    relPow_canonicalRel_iff.mpr fun φ hφ => hsub (Or.inr hφ)⟩

/-- If every instance of T and of 5 is a theorem, as in S5, the canonical relation is an
equivalence relation. -/
theorem equivalence_canonicalRel (hT : ∀ φ ∈ (axT : Set (Formula α)), Proves Ax φ)
    (h5 : ∀ φ ∈ (ax5 : Set (Formula α)), Proves Ax φ) : Equivalence (canonicalRel Ax) :=
  equivalence_iff_convergent.mpr ⟨convergent_canonicalRel (geachAxioms_eq_axT (α := α) ▸ hT),
    convergent_canonicalRel (geachAxioms_eq_ax5 (α := α) ▸ h5)⟩

/-- When the canonical relation is an equivalence relation, as in S5, two canonical worlds are
related exactly when they contain the same boxed formulas. -/
theorem canonicalRel_iff_forall_box_mem_iff (he : Equivalence (canonicalRel Ax))
    {Γ Δ : CanonicalWorld Ax} :
    canonicalRel Ax Γ Δ ↔ ∀ φ, box φ ∈ Γ.val ↔ box φ ∈ Δ.val := by
  refine ⟨fun h φ => ?_, fun h => canonicalRel_iff.mpr fun φ hφ =>
    canonicalRel_iff.mp (he.refl Δ) φ ((h φ).mp hφ)⟩
  simp only [box_mem_iff_forall_canonicalRel]
  exact ⟨fun hΓ Θ hΔΘ => hΓ Θ (he.trans h hΔΘ), fun hΔ Θ hΓΘ => hΔ Θ (he.trans (he.symm h) hΓΘ)⟩

end TauCeti.Modal
