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
`Γ` to `Δ` exactly when `Δ` contains `φ` whenever `Γ` contains `□ⁿφ`, and exactly when `Γ`
contains `◇ⁿφ` whenever `Δ` contains `φ`. With these descriptions, the Geach axiom
`◇ʰ□ⁱφ → □ʲ◇ᵏφ` makes the canonical relation `(h, i, j, k)`-convergent: the two sets of formulas
that a common successor of `y` and `z` must contain are jointly consistent.

## Main statements

* `TauCeti.Modal.box_iterate_mem_iff_forall_relPow_canonicalRel` and
  `TauCeti.Modal.dia_iterate_mem_iff_exists_relPow_canonicalRel`: `□ⁿφ` and `◇ⁿφ` belong to a
  canonical world exactly when `φ` belongs to all, respectively some, of the worlds `n` steps away.
* `TauCeti.Modal.relPow_canonicalRel_iff` and
  `TauCeti.Modal.relPow_canonicalRel_iff_forall_dia_iterate_mem`: `n`-step canonical accessibility
  in terms of `□ⁿ` and of `◇ⁿ`.
* `TauCeti.Modal.convergent_canonicalRel`: if every instance of the Geach schema with parameters
  `(h, i, j, k)` is a theorem, the canonical relation is `(h, i, j, k)`-convergent.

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

variable {α : Type u} {Ax : Set (Formula α)} {Γ Δ : CanonicalWorld Ax} {φ : Formula α} {n : ℕ}

/-- `□ⁿφ` belongs to a canonical world exactly when `φ` belongs to every world reached from it in
`n` canonical steps. -/
theorem box_iterate_mem_iff_forall_relPow_canonicalRel :
    box^[n] φ ∈ Γ.val ↔ ∀ Δ, relPow (canonicalRel Ax) n Γ Δ → φ ∈ Δ.val := by
  rw [← sat_canonical_iff, sat_box_iterate]
  simp only [sat_canonical_iff]

/-- `◇ⁿφ` belongs to a canonical world exactly when `φ` belongs to some world reached from it in
`n` canonical steps. -/
theorem dia_iterate_mem_iff_exists_relPow_canonicalRel :
    dia^[n] φ ∈ Γ.val ↔ ∃ Δ, relPow (canonicalRel Ax) n Γ Δ ∧ φ ∈ Δ.val := by
  rw [← sat_canonical_iff, sat_dia_iterate]
  simp only [sat_canonical_iff]

/-- `n` canonical steps lead from `Γ` to `Δ` exactly when `Γ` contains `◇ⁿφ` for every `φ` in
`Δ`. -/
theorem relPow_canonicalRel_iff_forall_dia_iterate_mem :
    relPow (canonicalRel Ax) n Γ Δ ↔ ∀ φ ∈ Δ.val, dia^[n] φ ∈ Γ.val := by
  refine ⟨fun h φ hφ => dia_iterate_mem_iff_exists_relPow_canonicalRel.mpr ⟨Δ, h, hφ⟩,
    fun h => ?_⟩
  induction n generalizing Γ with
  | zero =>
    rw [relPow_zero]
    exact ((isMaxConsistent_iff_maximal.mp Δ.property).eq_of_subset Γ.property.consistent h
      |> Subtype.ext).symm
  | succ n ih =>
    have hΔ : ∀ φ, Derives Ax Δ.val φ → φ ∈ Δ.val := fun _ hd => Δ.property.derives_iff.mp hd
    have hc : Consistent Ax (box ⁻¹' Γ.val ∪ dia^[n] '' Δ.val) := by
      refine consistent_iff.mpr fun hd => ?_
      obtain ⟨_, ⟨χ, hχ, rfl⟩, hd⟩ := hd.exists_imp_of_union
        ((nonempty_of_forall_derives_mem hΔ).image _)
        (directedOn_image.mpr ((directedOn_of_forall_derives_mem hΔ).mono
          fun _ _ hab => Proves.dia_iterate_imp_dia_iterate n hab))
      rw [← neg_def] at hd
      have hdia := h χ hχ
      rw [Function.iterate_succ_apply', dia_def, Γ.property.neg_mem_iff] at hdia
      exact hdia (Γ.property.derives_iff.mp hd.box)
    obtain ⟨Θ, hsub, hΘ⟩ := exists_isMaxConsistent_of_consistent hc
    exact relPow_succ_iff.mpr ⟨⟨Θ, hΘ⟩, canonicalRel_iff.mpr fun ψ hψ => hsub (Or.inl hψ),
      ih fun φ hφ => hsub (Or.inr ⟨φ, hφ, rfl⟩)⟩

/-- `n` canonical steps lead from `Γ` to `Δ` exactly when `Δ` contains `φ` whenever `Γ` contains
`□ⁿφ`. For `n = 1` this is the definition of `canonicalRel`. -/
theorem relPow_canonicalRel_iff :
    relPow (canonicalRel Ax) n Γ Δ ↔ ∀ φ, box^[n] φ ∈ Γ.val → φ ∈ Δ.val := by
  refine ⟨fun h φ hφ => box_iterate_mem_iff_forall_relPow_canonicalRel.mp hφ Δ h, fun h => ?_⟩
  refine relPow_canonicalRel_iff_forall_dia_iterate_mem.mpr fun φ hφ => ?_
  by_contra hn
  refine Δ.property.neg_mem_iff.mp (h _ ?_) hφ
  refine box_iterate_mem_iff_forall_relPow_canonicalRel.mpr fun Θ hΘ => ?_
  exact Θ.property.neg_mem_iff.mpr fun hΘφ =>
    hn (dia_iterate_mem_iff_exists_relPow_canonicalRel.mpr ⟨Θ, hΘ, hΘφ⟩)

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

end TauCeti.Modal
