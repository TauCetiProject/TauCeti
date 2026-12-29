/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Modal.Consistency
public import TauCeti.Logic.Modal.Semantics

/-!
# The canonical model of a normal modal logic

The successors of a maximal consistent set are exactly the maximal consistent
extensions of the contents of its boxes. By Lindenbaum's lemma a formula belongs
to every such successor precisely when it follows from those contents. The rule rk
then puts its box in the original world. This gives the modal step of the truth lemma.

Iterating, `n` canonical steps lead from `Γ` to `Δ` exactly when `Δ` contains `φ` whenever `Γ`
contains `□ⁿφ`, and exactly when `Γ` contains `◇ⁿφ` whenever `Δ` contains `φ`. By Lindenbaum's
lemma and the truth lemma, every local consequence over a class of frames containing the canonical
frame is derivable.

## Main statements

* `TauCeti.Modal.canonicalRel_iff_forall_box_mem_iff`: when the canonical relation is an
  equivalence relation, two canonical worlds are related exactly when they contain the same boxed
  formulas.
* `TauCeti.Modal.sat_canonical_iff`: the truth lemma.
* `TauCeti.Modal.box_iterate_mem_iff_forall_relPow_canonicalRel` and
  `TauCeti.Modal.dia_iterate_mem_iff_exists_relPow_canonicalRel`: `□ⁿφ` and `◇ⁿφ` belong to a
  canonical world exactly when `φ` belongs to all, respectively some, of the worlds `n` steps away.
* `TauCeti.Modal.relPow_canonicalRel_iff` and
  `TauCeti.Modal.relPow_canonicalRel_iff_forall_dia_iterate_mem`: `n`-step canonical accessibility
  in terms of `□ⁿ` and of `◇ⁿ`.
* `TauCeti.Modal.proves_iff_forall_canonicalWorld_mem`: the theorems are the formulas that belong
  to every canonical world.
* `TauCeti.Modal.derives_of_entails`: completeness with respect to any class of frames that
  contains the canonical frame.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Lemma 4.7, Proposition 4.8,
  Definition 4.11 and Proposition 4.12.
-/

public section

universe u

namespace TauCeti.Modal

open Formula Relation

variable {α : Type u}

/-- The worlds of the canonical model are the maximal consistent sets. -/
abbrev CanonicalWorld (Ax : Set (Formula α)) : Type u :=
  {Γ : Set (Formula α) // IsMaxConsistent Ax Γ}

/-- A canonical successor contains the contents of every box in the source world. -/
def canonicalRel (Ax : Set (Formula α)) (Γ Δ : CanonicalWorld Ax) : Prop :=
  ∀ φ, box φ ∈ Γ.val → φ ∈ Δ.val

/-- A variable holds at the canonical worlds containing it. -/
def canonicalVal (Ax : Set (Formula α)) (p : α) : Set (CanonicalWorld Ax) :=
  {Γ | var p ∈ Γ.val}

variable {Ax : Set (Formula α)} {Γ Δ : CanonicalWorld Ax} {φ : Formula α}

theorem canonicalRel_iff : canonicalRel Ax Γ Δ ↔ ∀ φ, box φ ∈ Γ.val → φ ∈ Δ.val := (Iff.rfl)

@[simp] theorem mem_canonicalVal {p : α} : Γ ∈ canonicalVal Ax p ↔ var p ∈ Γ.val := (Iff.rfl)

/-- A box belongs to a canonical world precisely when its content belongs to all successors. -/
theorem box_mem_iff_forall_canonicalRel :
    box φ ∈ Γ.val ↔ ∀ Δ, canonicalRel Ax Γ Δ → φ ∈ Δ.val := by
  refine ⟨fun h _ hR => canonicalRel_iff.mp hR φ h, fun h => ?_⟩
  apply Γ.property.derives_iff.mp
  apply Derives.box
  rw [derives_iff_forall_isMaxConsistent]
  exact fun Δ hsub hΔ => h ⟨Δ, hΔ⟩ (canonicalRel_iff.mpr fun _ hx => hsub hx)

/-- A diamond belongs to a canonical world precisely when some successor contains its content. -/
theorem dia_mem_iff_exists_canonicalRel :
    φ.dia ∈ Γ.val ↔ ∃ Δ, canonicalRel Ax Γ Δ ∧ φ ∈ Δ.val := by
  rw [dia_def, Γ.property.neg_mem_iff, box_mem_iff_forall_canonicalRel]
  rw [not_forall]
  exact exists_congr fun Δ => by rw [Classical.not_imp, Δ.property.neg_mem_iff, not_not]

/-- When the canonical relation is an equivalence relation, as in S5, two canonical worlds are
related exactly when they contain the same boxed formulas. -/
theorem canonicalRel_iff_forall_box_mem_iff (he : Equivalence (canonicalRel Ax)) :
    canonicalRel Ax Γ Δ ↔ ∀ φ, box φ ∈ Γ.val ↔ box φ ∈ Δ.val := by
  refine ⟨fun h φ => ?_, fun h => canonicalRel_iff.mpr fun φ hφ =>
    canonicalRel_iff.mp (he.refl Δ) φ ((h φ).mp hφ)⟩
  simp only [box_mem_iff_forall_canonicalRel]
  exact ⟨fun hΓ Θ hΔΘ => hΓ Θ (he.trans h hΔΘ), fun hΔ Θ hΓΘ => hΔ Θ (he.trans (he.symm h) hΓΘ)⟩

/-- **Truth lemma**. Truth at a canonical world coincides with membership.
The higher priority lets this rule apply before `sat_box` and `sat_imp` expand satisfaction. -/
@[simp high] theorem sat_canonical_iff (Ax : Set (Formula α)) (Γ : CanonicalWorld Ax)
    (φ : Formula α) :
    Sat (canonicalRel Ax) (canonicalVal Ax) Γ φ ↔ φ ∈ Γ.val := by
  induction φ generalizing Γ with
  | var => simp
  | bot => simp [Γ.property.consistent.bot_notMem]
  | imp φ ψ ihφ ihψ => rw [sat_imp, ihφ, ihψ, Γ.property.imp_mem_iff, imp_iff_not_or]
  | box φ ih => simp only [sat_box, ih, box_mem_iff_forall_canonicalRel]

variable {n : ℕ}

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
        ((directedOn_of_forall_derives_mem hΔ).mono_comp
          fun _ _ hab => Proves.dia_iterate_imp_dia_iterate n hab)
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

/-- **Canonical completeness.** Over a class of frames containing the canonical frame of `Ax`,
every local consequence of `Γ` is derivable from `Γ`. -/
theorem derives_of_entails {Γ : Set (Formula α)} {C : (X : Type u) → (X → X → Prop) → Prop}
    (hC : C (CanonicalWorld Ax) (canonicalRel Ax)) (h : Entails C Γ φ) : Derives Ax Γ φ := by
  refine derives_iff_forall_isMaxConsistent.mpr fun Δ hΓ hΔ => ?_
  exact (sat_canonical_iff Ax ⟨Δ, hΔ⟩ φ).mp (entails_iff.mp h _ _ hC (canonicalVal Ax) ⟨Δ, hΔ⟩
    fun ψ hψ => (sat_canonical_iff Ax _ ψ).mpr (hΓ hψ))

/-- A formula is a theorem exactly when it belongs to every world of the canonical model. -/
theorem proves_iff_forall_canonicalWorld_mem :
    Proves Ax φ ↔ ∀ Γ : CanonicalWorld Ax, φ ∈ Γ.val := by
  rw [← derives_empty_iff, derives_iff_forall_isMaxConsistent]
  exact ⟨fun h Γ => h Γ.val (Set.empty_subset _) Γ.property, fun h Δ _ hΔ => h ⟨Δ, hΔ⟩⟩

/-- The canonical model has no worlds exactly when the extra axioms prove falsity. -/
theorem isEmpty_canonicalWorld_iff : IsEmpty (CanonicalWorld Ax) ↔ Proves Ax bot := by
  constructor
  · intro h
    rw [← derives_empty_iff, derives_iff_forall_isMaxConsistent]
    exact fun Δ _ hΔ => (h.false ⟨Δ, hΔ⟩).elim
  · intro h
    exact ⟨fun Γ => Γ.property.consistent.bot_notMem
      (Γ.property.derives_iff.mp h.derives)⟩

end TauCeti.Modal
