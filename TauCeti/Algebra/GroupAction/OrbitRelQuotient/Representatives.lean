/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Representatives of the orbits satisfying an invariant predicate

Let a group `G` act on `X`, and let `p` be a predicate on `X`. Suppose that a family `f : ι → X`
represents each point satisfying `p` exactly once: every such point is in the orbit of `f i` for
exactly one `i`. If in addition `p` holds on the orbit of each `f i`, then `ι` is in bijection with
the orbits on which `p` holds. An example is the classification of the conjugacy classes of
subgroups with a given property by standard representatives.

For the predicate that is always true and the inclusion of a subset, see also
`TauCeti.MulAction.transversalEquivOrbitRelQuotient`.

## Main declarations

* `TauCeti.MulAction.equivSubtypeOrbitRelQuotient`: the bijection from `ι` to the orbits on which
  `p` holds.
* `TauCeti.MulAction.equivSubtypeOrbitRelQuotient_symm_apply_eq_iff`: its inverse sends an orbit to
  the unique `i` with `f i` in the orbit.
-/

public section

namespace TauCeti

open MulAction

variable {G X ι : Type*} [Group G] [MulAction G X] {f : ι → X} {p : X → Prop}

/-- **Representatives of the orbits satisfying a predicate.** If `p` holds on the orbit of each
`f i`, and every point satisfying `p` is in the orbit of `f i` for exactly one `i`, then sending `i`
to the orbit of `f i` is a bijection onto the orbits on which `p` holds. -/
noncomputable def MulAction.equivSubtypeOrbitRelQuotient (hf : ∀ i, ∀ x ∈ orbit G (f i), p x)
    (h : ∀ x, p x → ∃! i, f i ∈ orbit G x) :
    ι ≃ {O : orbitRel.Quotient G X // ∀ x ∈ O.orbit, p x} :=
  Equiv.ofBijective
    (fun i ↦ ⟨Quotient.mk'' (f i), by simpa only [orbitRel.Quotient.orbit_mk] using hf i⟩)
    ⟨fun i j hij ↦ (h (f j) (hf j _ (mem_orbit_self _))).unique
      (orbitRel_apply.mp (Quotient.exact' (congrArg Subtype.val hij))) (mem_orbit_self _),
    fun ⟨O, hO⟩ ↦ by
      induction O using Quotient.inductionOn with | h x => ?_
      obtain ⟨i, hi, -⟩ := h x (hO x (orbitRel.Quotient.mem_orbit.mpr rfl))
      exact ⟨i, Subtype.ext (Quotient.sound' (orbitRel_apply.mpr hi))⟩⟩

/-- `equivSubtypeOrbitRelQuotient` sends `i` to the orbit of `f i`. -/
@[simp]
theorem MulAction.coe_equivSubtypeOrbitRelQuotient_apply (hf : ∀ i, ∀ x ∈ orbit G (f i), p x)
    (h : ∀ x, p x → ∃! i, f i ∈ orbit G x) (i : ι) :
    (equivSubtypeOrbitRelQuotient hf h i : orbitRel.Quotient G X) = Quotient.mk'' (f i) :=
  (rfl)

/-- The inverse of `equivSubtypeOrbitRelQuotient` sends an orbit to the unique `i` for which `f i`
is in the orbit. -/
theorem MulAction.equivSubtypeOrbitRelQuotient_symm_apply_eq_iff
    (hf : ∀ i, ∀ x ∈ orbit G (f i), p x) (h : ∀ x, p x → ∃! i, f i ∈ orbit G x)
    {O : {O : orbitRel.Quotient G X // ∀ x ∈ O.orbit, p x}} {i : ι} :
    (equivSubtypeOrbitRelQuotient hf h).symm O = i ↔ f i ∈ O.val.orbit := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, coe_equivSubtypeOrbitRelQuotient_apply, eq_comm,
    orbitRel.Quotient.mem_orbit]

/-- The inverse of `equivSubtypeOrbitRelQuotient` sends the orbit of `f i` back to `i`. -/
@[simp]
theorem MulAction.equivSubtypeOrbitRelQuotient_symm_apply_mk
    (hf : ∀ i, ∀ x ∈ orbit G (f i), p x) (h : ∀ x, p x → ∃! i, f i ∈ orbit G x) (i : ι)
    (hi : ∀ x ∈ orbitRel.Quotient.orbit (G := G) (Quotient.mk'' (f i)), p x) :
    (equivSubtypeOrbitRelQuotient hf h).symm ⟨Quotient.mk'' (f i), hi⟩ = i :=
  (equivSubtypeOrbitRelQuotient_symm_apply_eq_iff hf h).mpr (orbitRel.Quotient.mem_orbit.mpr rfl)

end TauCeti
