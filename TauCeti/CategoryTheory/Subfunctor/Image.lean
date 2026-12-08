/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Ranges and preimages of subfunctors

A subfunctor equal to the range of a monomorphism is isomorphic to its source
(`CategoryTheory.Subfunctor.isoOfRangeEq`), and the range of the inclusion of two subfunctors is a
preimage (`CategoryTheory.Subfunctor.range_homOfLe`). Preimages commute with intersections
(`CategoryTheory.Subfunctor.preimage_inf`), the preimage of a subfunctor under its own inclusion is
everything (`CategoryTheory.Subfunctor.preimage_ι_self`), and inside `A` the intersection `A ⊓ B`
is the preimage of `B` (`CategoryTheory.Subfunctor.preimage_ι_inf`).
-/

public section

open CategoryTheory

universe u v w

namespace CategoryTheory.Subfunctor

section Range

variable {C : Type u} [Category.{v} C] {F F' : C ⥤ Type w}

/-- A subfunctor which is the range of a monomorphism is isomorphic to its source. -/
noncomputable def isoOfRangeEq (p : F' ⟶ F) [Mono p] {G : Subfunctor F} (h : range p = G) :
    F' ≅ G.toFunctor :=
  asIso (toRange p) ≪≫
    { hom := homOfLe h.le
      inv := homOfLe h.ge
      hom_inv_id := by rw [← cancel_mono (range p).ι]; simp [homOfLe_ι]
      inv_hom_id := by rw [← cancel_mono G.ι]; simp [homOfLe_ι] }

/-- The isomorphism `isoOfRangeEq` is compatible with the inclusion of the subfunctor. -/
@[reassoc (attr := simp)]
theorem isoOfRangeEq_hom_ι (p : F' ⟶ F) [Mono p] {G : Subfunctor F} (h : range p = G) :
    (isoOfRangeEq p h).hom ≫ G.ι = p := by
  simp [isoOfRangeEq, homOfLe_ι, toRange_ι]

/-- The range of the inclusion `A ⟶ B` of two subfunctors of `F` is the preimage of `A` in `B`. -/
@[simp]
theorem range_homOfLe {A B : Subfunctor F} (h : A ≤ B) : range (homOfLe h) = A.preimage B.ι := by
  ext d x
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩
  subst ha
  exact a.prop

/-- The preimage of an intersection is the intersection of the preimages. -/
@[simp]
theorem preimage_inf (A B : Subfunctor F) (p : F' ⟶ F) :
    (A ⊓ B).preimage p = A.preimage p ⊓ B.preimage p :=
  rfl

/-- The preimage of a subfunctor under its own inclusion is everything. -/
@[simp]
theorem preimage_ι_self (A : Subfunctor F) : A.preimage A.ι = ⊤ :=
  (preimage_eq_top_iff A A.ι).2 (range_ι A).le

/-- Inside `A`, the intersection `A ⊓ B` is the preimage of `B`. -/
theorem preimage_ι_inf (A B : Subfunctor F) : (A ⊓ B).preimage A.ι = B.preimage A.ι := by
  rw [preimage_inf, preimage_ι_self, top_inf_eq]

end Range

end CategoryTheory.Subfunctor
