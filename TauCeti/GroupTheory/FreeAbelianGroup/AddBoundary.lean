/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Exact augmentation of the free abelian group on an abelian group

For an abelian group `A`, the first two free terms of the Breen–Deligne resolution can be taken
to be `ℤ[A × A]` and `ℤ[A]`. The boundary is the sum of the maps induced by the two projections
minus the map induced by addition. The augmentation evaluates a formal sum in `A`.

* `FreeAddCommGroup.range_addBoundary` identifies the boundary image with the augmentation kernel.
* `FreeAddCommGroup.lift_id_surjective` gives exactness at `A`.
* `FreeAddCommGroup.addBoundary_naturality` and `FreeAddCommGroup.lift_id_naturality` give
  functoriality of these maps.

Thus the sequence `ℤ[A × A] → ℤ[A] → A → 0` is exact.

## References

* Peter Scholze (joint work with Dustin Clausen), *Lectures on Condensed Mathematics*,
  Lecture IV, pp. 23–24, Theorem 4.5. The boundary here is the negative of the map on p. 23.
-/

public section

namespace FreeAddCommGroup

variable {A : Type*} {B : Type*}

/-- The boundary of a pair of elements, given by the two projections and the addition map. -/
def addBoundary (A : Type*) [Add A] : FreeAddCommGroup (A × A) →+ FreeAddCommGroup A :=
  map Prod.fst + map Prod.snd - map (fun p ↦ p.1 + p.2)

/-- The boundary is the sum of the two projection maps minus the map induced by addition. -/
lemma addBoundary_def (A : Type*) [Add A] :
    addBoundary A = map Prod.fst + map Prod.snd - map (fun p ↦ p.1 + p.2) :=
  (rfl)

/-- The boundary on a generator records the additive relation. -/
@[simp]
lemma addBoundary_of [Add A] (a b : A) :
    addBoundary A (of (a, b)) = of a + of b - of (a + b) := by
  simp [addBoundary]

/-- The boundary commutes with the maps induced by an additive homomorphism. -/
lemma addBoundary_naturality [AddZeroClass A] [AddZeroClass B] (f : A →+ B) :
    (map f).comp (addBoundary A) = (addBoundary B).comp (map (Prod.map f f)) := by
  apply lift_ext
  rintro ⟨a, b⟩
  simp

variable {A : Type*} {B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Evaluation commutes with additive homomorphisms. -/
lemma lift_id_naturality (f : A →+ B) :
    (lift id).comp (map f) = f.comp (lift id) :=
  lift_ext _ _ fun a ↦ by simp

/-- Each element of the group is the image of its generator. -/
lemma lift_id_surjective (A : Type*) [AddCommGroup A] :
    Function.Surjective (lift (id : A → A)) :=
  fun a ↦ ⟨of a, lift_apply_of _ _⟩

/-- The additive relations generate the kernel of evaluation. -/
lemma range_addBoundary (A : Type*) [AddCommGroup A] :
    (addBoundary A).range = (lift (id : A → A)).ker := by
  apply le_antisymm
  · rw [AddMonoidHom.range_le_ker_iff]
    apply lift_ext
    rintro ⟨a, b⟩
    simp
  · let q := QuotientAddGroup.mk' (addBoundary A).range
    let s : A →+ (FreeAddCommGroup A ⧸ (addBoundary A).range) :=
      AddMonoidHom.mk' (fun a ↦ q (of a)) fun a b ↦ by
        have h : q (addBoundary A (of (a, b))) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩
        rw [addBoundary_of, map_sub, map_add, sub_eq_zero] at h
        exact h.symm
    have hs : QuotientAddGroup.mk' (addBoundary A).range = s.comp (lift id) := by
      apply lift_ext
      intro a
      rw [AddMonoidHom.comp_apply, lift_apply_of, id_eq]
      simp only [s, q, AddMonoidHom.mk'_apply]
    intro x hx
    apply (QuotientAddGroup.eq_zero_iff x).mp
    rw [← QuotientAddGroup.mk'_apply, hs, AddMonoidHom.comp_apply,
      AddMonoidHom.mem_ker.mp hx, map_zero]

end FreeAddCommGroup
