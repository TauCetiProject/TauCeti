/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BranchTuple.BraidOrbitMonoid
public import TauCeti.GroupTheory.BranchTuple.Hurwitz.Fiber

/-!
# Braid orbits of the marked Hurwitz fibre

`ConjClasses.hurwitzFiberOrbitEquiv` identifies the orbits of the marked fibre with the
words of the corresponding length in the braid-orbit monoid. This gives the indexing set
for the homogeneous basis of the component ring.
-/

public section

noncomputable section

namespace ConjClasses

open TauCeti TauCeti.BraidOrbitMonoid TauCeti.HurwitzFiber

variable {G : Type*} [Group G] {c : ConjClasses G} {n : ℕ}

/-- The braid orbits of the marked fibre are exactly the elements of the braid-orbit monoid
of the prescribed length. -/
def hurwitzFiberOrbitEquiv (c : ConjClasses G) (n : ℕ) :
    MulAction.orbitRel.Quotient (BraidGroup n) (HurwitzFiber c false n) ≃
      {x : BraidOrbitMonoid c.carrier // length x = n} :=
  let f : HurwitzFiber c false n → {x : BraidOrbitMonoid c.carrier // length x = n} :=
    fun s ↦ ⟨ofTuple (equivFunCarrier s), length_ofTuple _⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨r, t, rfl⟩ := exists_ofTuple_eq x
    rw [length_ofTuple] at hx
    subst r
    exact ⟨equivFunCarrier.symm t, by simp [f]⟩
  (Quotient.congrRight (by
    intro s t
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Setoid.ker_def, eq_comm,
      Subtype.ext_iff]
    simp only [f, ofTuple_eq_ofTuple_iff (fun g _ ha ↦ conj_mem_carrier ha g),
      coe_equivFunCarrier_apply, ← tuple_smul, tuple_injective.eq_iff])).trans
    (Setoid.quotientKerEquivOfSurjective f hf)

/-- The class of a fibre point corresponds to the word of its entries. -/
@[simp]
theorem coe_hurwitzFiberOrbitEquiv_mk (s : HurwitzFiber c false n) :
    (c.hurwitzFiberOrbitEquiv n (Quotient.mk _ s)).val = ofTuple (equivFunCarrier s) :=
  (rfl)

end ConjClasses
