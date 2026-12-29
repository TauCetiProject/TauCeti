/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Skeletal

/-!
# Unique representatives of the isomorphism classes

If every object of a category is isomorphic to exactly one member of a family `X : ι → C`, then the
index set `ι` is in bijection with the isomorphism classes of objects of `C`.

## Main definitions

* `CategoryTheory.equivSkeletonOfExistsUnique`: the bijection `ι ≃ Skeleton C`, which sends `i` to
  the class of `X i`; its inverse sends the class of `Y` to the index of the representative of `Y`.
-/

public section

namespace CategoryTheory

variable {C : Type*} [Category* C] {ι : Type*} (X : ι → C)
  (hX : ∀ Y : C, ∃! i, Nonempty (X i ≅ Y))

/-- If every object of `C` is isomorphic to exactly one `X i`, then the indices `i` are in bijection
with the isomorphism classes of objects of `C`. -/
noncomputable def equivSkeletonOfExistsUnique : ι ≃ Skeleton C :=
  .ofBijective (fun i ↦ toSkeleton (X i))
    ⟨fun _ j h ↦ (hX (X j)).unique (toSkeleton_eq_toSkeleton_iff.1 h) ⟨Iso.refl _⟩, fun Y ↦
      let ⟨i, hi, _⟩ := hX ((fromSkeleton _).obj Y)
      ⟨i, (toSkeleton_eq_toSkeleton_iff.2 hi).trans (toSkeleton_fromSkeleton_obj Y)⟩⟩

@[simp]
theorem equivSkeletonOfExistsUnique_apply (i : ι) :
    equivSkeletonOfExistsUnique X hX i = toSkeleton (X i) :=
  (rfl)

/-- The class of `Y` corresponds to the index `i` with `X i ≅ Y`. -/
@[simp]
theorem equivSkeletonOfExistsUnique_symm_toSkeleton_eq_iff {Y : C} {i : ι} :
    (equivSkeletonOfExistsUnique X hX).symm (toSkeleton Y) = i ↔ Nonempty (X i ≅ Y) := by
  rw [Equiv.symm_apply_eq, equivSkeletonOfExistsUnique_apply, eq_comm, toSkeleton_eq_toSkeleton_iff]

end CategoryTheory
