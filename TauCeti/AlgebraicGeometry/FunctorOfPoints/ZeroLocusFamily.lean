/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.BaseChange
public import Mathlib.CategoryTheory.Subfunctor.Image

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Families of zero loci

Let `R` be a commutative ring and `Y` a functor on rings. A family `U` of subfunctors `U a ⊆ Y`,
indexed by the ideals `a` of `R`, is a *zero-locus family*
(`CategoryTheory.Functor.IsZeroLocusFamily`) if it behaves like the zero loci `V(a) ⊆ Spec R`: each
inclusion `U a ⊆ Y` is affine, the zero locus of a supremum of ideals is the intersection of the
zero loci, and the zero locus of the unit ideal has points only over the zero ring. The zero loci
`Y_{a=0}` of a functor `Y` over `R` (`CategoryTheory.Functor.zeroLocus`) form one.

## Main results

* `CategoryTheory.Functor.IsZeroLocusFamily`: the definition.
* `CategoryTheory.Functor.IsZeroLocusFamily.antitone`: larger ideals have smaller zero loci.
* `CategoryTheory.Functor.IsZeroLocusFamily.preimage`: preimages of a zero-locus family form one.
* `CategoryTheory.Functor.IsZeroLocusFamily.subsingleton_of_mem_span_of_mem_span_one_sub`: the zero
  loci of `(e)` and `(1 - e)` meet only over the zero ring.
* `CategoryTheory.Functor.isZeroLocusFamily_zeroLocus`: the zero loci of a functor over `R`.

## Attribution

Adapted from `New.Variety.IsZeroLocusFamily`, its lemmas and
`New.Variety.isZeroLocusFamily_zeroPoints` in `src/Lib/Cohomology/Etale/ProperFunctors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
inclusions are relatively affine in the sense of that library; here they are relatively
representable for `uliftCoyoneda`, as for `CategoryTheory.Functor.zeroLocus`.
-/

public section

open CategoryTheory Opposite

universe w u

namespace CategoryTheory.Functor

variable {R : CommRingCat.{u}} {Y : CommRingCat.{u} ⥤ Type (max w u)}

/-- A family of subfunctors `U a ⊆ Y`, for ideals `a` of `R`, that behaves like the zero loci
`V(a) ⊆ Spec R`. -/
structure IsZeroLocusFamily (U : Ideal R → Subfunctor Y) : Prop where
  /-- Each inclusion `U a ⊆ Y` is affine. -/
  relativelyRepresentable_ι (a : Ideal R) : uliftCoyoneda.{w}.relativelyRepresentable (U a).ι
  /-- The zero locus of a supremum of ideals is the intersection of their zero loci. -/
  mem_sSup_iff {A : CommRingCat.{u}} {x : Y.obj A} {c : Set (Ideal R)} :
    x ∈ (U (sSup c)).obj A ↔ ∀ a ∈ c, x ∈ (U a).obj A
  /-- The zero locus of the unit ideal has points only over the zero ring. -/
  subsingleton_of_mem_top {A : CommRingCat.{u}} {x : Y.obj A} (hx : x ∈ (U ⊤).obj A) :
    Subsingleton A

namespace IsZeroLocusFamily

variable {U : Ideal R → Subfunctor Y} (hU : IsZeroLocusFamily U) {A : CommRingCat.{u}}
  {x : Y.obj A}
include hU

/-- Every point lies in the zero locus of the zero ideal. -/
lemma mem_bot : x ∈ (U ⊥).obj A := by
  rw [← sSup_empty, hU.mem_sSup_iff]
  simp

/-- The zero locus of `a ⊔ b` is the intersection of the zero loci of `a` and `b`. -/
lemma mem_sup_iff {a b : Ideal R} : x ∈ (U (a ⊔ b)).obj A ↔ x ∈ (U a).obj A ∧ x ∈ (U b).obj A := by
  rw [← sSup_pair, hU.mem_sSup_iff]
  simp

/-- Larger ideals have smaller zero loci. -/
lemma antitone : Antitone U := by
  intro a b hab A x hx
  rw [← sup_eq_right.mpr hab] at hx
  exact (hU.mem_sup_iff.mp hx).left

/-- The preimages of a zero-locus family under a map `p : Z ⟶ Y` form a zero-locus family in
`Z`. -/
lemma preimage {Z : CommRingCat.{u} ⥤ Type (max w u)} (p : Z ⟶ Y) :
    IsZeroLocusFamily fun a ↦ (U a).preimage p where
  relativelyRepresentable_ι a := by
    -- `(U a).preimage p ⊆ Z` is the base change of `U a ⊆ Y` along `p`
    exact MorphismProperty.of_isPullback (P := uliftCoyoneda.{w}.relativelyRepresentable)
      (IsPullback.of_forall_isPullback_app fun B ↦ (Limits.Types.isPullback_iff _ _ _ _).2
        ⟨NatTrans.congr_app ((U a).fromPreimage_ι p) B, fun _ _ h ↦ Subtype.ext h.2,
          fun y z h ↦ ⟨⟨z, show p.app B z ∈ (U a).obj B from h ▸ y.property⟩,
          Subtype.ext h.symm, rfl⟩⟩)
      (hU.relativelyRepresentable_ι a)
  mem_sSup_iff := hU.mem_sSup_iff
  subsingleton_of_mem_top hx := hU.subsingleton_of_mem_top hx

/-- The zero loci of `(e)` and `(1 - e)` meet only over the zero ring. -/
lemma subsingleton_of_mem_span_of_mem_span_one_sub {e : R}
    (hx : x ∈ (U (Ideal.span {e})).obj A) (hx' : x ∈ (U (Ideal.span {1 - e})).obj A) :
    Subsingleton A := by
  have h_top : Ideal.span {e} ⊔ Ideal.span {1 - e} = (⊤ : Ideal R) :=
    (Ideal.sup_eq_top_iff_isCoprime e (1 - e)).2 ⟨1, 1, by simp⟩
  refine hU.subsingleton_of_mem_top (x := x) ?_
  rw [← h_top, hU.mem_sup_iff]
  exact ⟨hx, hx'⟩

end IsZeroLocusFamily

/-- The zero loci `Y_{a=0}` of a functor `Y` over `R` (`s : Y ⟶ Hom(R, -)`) form a zero-locus
family. -/
theorem isZeroLocusFamily_zeroLocus (s : Y ⟶ uliftCoyoneda.{w}.obj (op R)) :
    IsZeroLocusFamily fun a : Ideal R ↦ Y.zeroLocus s a where
  relativelyRepresentable_ι a := Y.relativelyRepresentable_zeroLocus_ι s a
  mem_sSup_iff {A x c} := by
    simp only [mem_zeroLocus_obj_iff, SetLike.mem_coe]
    -- the points killing `a` are those whose structure map has `a` in its kernel
    have (a : Ideal R) : (∀ r ∈ a, (s.app A x).down.hom r = 0) ↔
        a ≤ RingHom.ker (s.app A x).down.hom := Iff.rfl
    simp only [this, sSup_le_iff]
  subsingleton_of_mem_top {A x} hx := by
    have h_one : (s.app A x).down.hom 1 = 0 :=
      (Y.mem_zeroLocus_obj_iff s _ x).1 hx 1 Submodule.mem_top
    exact subsingleton_of_zero_eq_one (by simpa using h_one.symm)

end CategoryTheory.Functor
