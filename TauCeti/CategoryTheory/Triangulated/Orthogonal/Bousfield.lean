/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import TauCeti.CategoryTheory.Localization.Bousfield
public import TauCeti.CategoryTheory.ObjectProperty.Shift
import Mathlib.CategoryTheory.Triangulated.Adjunction
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjoint
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic

/-!
# Kernels of Bousfield localization functors

Let `L` with `η : 𝟭 C ⟶ L` be a Bousfield localization functor on a pretriangulated category `C`
(`CategoryTheory.Functor.IsBousfieldLocalization`), and suppose that the essential image of `L` is
stable under shifts. This holds if `L` commutes with shifts, by
`CategoryTheory.Functor.essImage_isStableUnderShift`. The kernel of `L` and its essential image, the
class of *local objects*, determine each other: the kernel is the left orthogonal of the essential
image by `CategoryTheory.Functor.IsBousfieldLocalization.leftOrthogonal_essImage`, and the essential
image is the right orthogonal of the kernel. So the pair `(L, η)` is determined by the kernel of
`L`, up to unique isomorphism.

Recovering the essential image and constructing the triangle for each object require only
stability under the shift by one. Under stability in both directions, the inclusion of the kernel
has a right adjoint. Conversely, let `P` be a class of objects stable
under shifts and isomorphisms, for instance a thick subcategory. If its inclusion has a right
adjoint, then `P` is the kernel of a triangulated Bousfield localization functor, the reflection
onto the right orthogonal of `P`. So *Bousfield subcategories* are the kernels of triangulated
Bousfield localization functors.

## Main results

* `CategoryTheory.Functor.IsBousfieldLocalization.rightOrthogonal_kernel`: the right orthogonal of
  the kernel is the essential image.
* `CategoryTheory.Functor.IsBousfieldLocalization.isLeftAdjoint_ι_kernel`: the inclusion of the
  kernel has a right adjoint.
* `CategoryTheory.Functor.IsBousfieldLocalization.exists_distTriang_unit_kernel`:
  a triangle `K ⟶ X ⟶ L X ⟶ K⟦1⟧` with second arrow `η.app X` and `K` in the kernel.
* `CategoryTheory.ObjectProperty.isLeftAdjoint_ι_iff_exists_isBousfieldLocalization_kernel_eq`:
  Bousfield subcategories are the kernels of triangulated Bousfield localization functors.
* `CategoryTheory.Functor.IsBousfieldLocalization.existsUnique_iso_of_kernel_eq`,
  `CategoryTheory.Functor.IsBousfieldLocalization.kernel_eq_iff_nonempty_iso`: a Bousfield
  localization functor is determined up to isomorphism by its kernel.

## Proof ingredients

The proof uses Tau Ceti's orthogonal decomposition results for object properties.
`CategoryTheory.ObjectProperty.rightOrthogonal_leftOrthogonal_eq_isoClosure` recovers the
essential image, and `CategoryTheory.ObjectProperty.leftOrthogonal_obj₁_of_isLocal` identifies
the first term of the unit triangle as an object of the kernel. For the inclusion of the kernel
we use `CategoryTheory.ObjectProperty.isLeftAdjoint_ι_leftOrthogonal`. In the converse direction,
`CategoryTheory.ObjectProperty.isRightAdjoint_ι_rightOrthogonal` gives the reflection and
`CategoryTheory.ObjectProperty.leftOrthogonal_rightOrthogonal_eq_isoClosure` computes its kernel.

## References

* H. Krause, *Localization theory for triangulated categories*, in *Triangulated categories*, LMS
  Lecture Note Series 375 (Cambridge University Press, 2010), arXiv:0806.1324v2,
  Propositions 4.9.1 and 4.10.1.
-/

public section

namespace CategoryTheory

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Functor.IsBousfieldLocalization

variable {L L' : C ⥤ C} {η : 𝟭 C ⟶ L} {η' : 𝟭 C ⟶ L'} (h : L.IsBousfieldLocalization η)
  (h' : L'.IsBousfieldLocalization η')
include h

/-- If the essential image of a Bousfield localization functor is stable under shifts, the inclusion
of its kernel has a right adjoint. -/
theorem isLeftAdjoint_ι_kernel [L.essImage.IsStableUnderShift ℤ] : L.kernel.ι.IsLeftAdjoint := by
  have := h.isRightAdjoint_ι_essImage
  rw [← h.leftOrthogonal_essImage]
  exact L.essImage.isLeftAdjoint_ι_leftOrthogonal

variable [L.essImage.IsStableUnderShiftBy (1 : ℤ)]

/-- Let `L` be a Bousfield localization functor whose essential image is stable under
the shift by one. The right orthogonal of its kernel is its essential image. Thus `X` is
isomorphic to an object `L Y` if and only if every morphism to `X` from an object killed by `L`
is zero. -/
theorem rightOrthogonal_kernel : L.kernel.rightOrthogonal = L.essImage := by
  have := h.isRightAdjoint_ι_essImage
  rw [← h.leftOrthogonal_essImage, L.essImage.rightOrthogonal_leftOrthogonal_eq_isoClosure,
    ObjectProperty.isoClosure_eq_self]

/-- Let `L` be a Bousfield localization functor whose essential image is stable under
the shift by one. Then every object `X` has a distinguished triangle `K ⟶ X ⟶ L X ⟶ K⟦1⟧` with `K`
in the kernel of `L` and second arrow `η.app X`. -/
theorem exists_distTriang_unit_kernel (X : C) :
    ∃ (K : C) (f : K ⟶ X) (δ : L.obj X ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk f (η.app X) δ ∈ distTriang C ∧ L.kernel K := by
  obtain ⟨K, f, δ, hT⟩ := distinguished_cocone_triangle₁ (η.app X)
  refine ⟨K, f, δ, hT, ?_⟩
  rw [← h.leftOrthogonal_essImage]
  exact L.essImage.leftOrthogonal_obj₁_of_isLocal hT (h.isLocal_app X)

include h' in
/-- Two Bousfield localization functors with the same kernel, whose essential images are stable
under the shift by one, are isomorphic by a unique isomorphism compatible with the natural
transformations from the identity functor. -/
theorem existsUnique_iso_of_kernel_eq [L'.essImage.IsStableUnderShiftBy (1 : ℤ)]
    (hL : L.kernel = L'.kernel) : ∃! e : L ≅ L', η ≫ e.hom = η' :=
  h.existsUnique_iso_of_essImage_eq h' (by
    rw [← h.rightOrthogonal_kernel, hL, h'.rightOrthogonal_kernel])

include h' in
/-- Two Bousfield localization functors whose essential images are stable under the shift by
one have the same kernel if and only if they are isomorphic. -/
theorem kernel_eq_iff_nonempty_iso [L'.essImage.IsStableUnderShiftBy (1 : ℤ)] :
    L.kernel = L'.kernel ↔ Nonempty (L ≅ L') :=
  ⟨fun hL ↦ ⟨(h.existsUnique_iso_of_kernel_eq h' hL).choose⟩, fun ⟨e⟩ ↦ by
    ext X
    exact (e.app X).isZero_iff⟩

end Functor.IsBousfieldLocalization

/-- **Bousfield subcategories are the kernels of triangulated Bousfield localization functors.**
Let `P` be a class of objects stable under shifts and isomorphisms, for instance a thick
subcategory. The inclusion of `P` has a right adjoint if and only if `P` is the kernel of a
triangulated functor `L` with a natural transformation `η : 𝟭 C ⟶ L`, compatible with shifts, such
that `Lη = ηL` is invertible. -/
theorem ObjectProperty.isLeftAdjoint_ι_iff_exists_isBousfieldLocalization_kernel_eq
    (P : ObjectProperty C)
    [P.IsStableUnderShift ℤ] [P.IsClosedUnderIsomorphisms] :
    P.ι.IsLeftAdjoint ↔ ∃ (L : C ⥤ C) (_ : L.CommShift ℤ) (η : 𝟭 C ⟶ L),
      L.IsTriangulated ∧ NatTrans.CommShift η ℤ ∧ L.IsBousfieldLocalization η ∧ L.kernel = P := by
  refine ⟨fun _ ↦ ?_, fun ⟨L, _, η, _, _, h, hP⟩ ↦ hP ▸ h.isLeftAdjoint_ι_kernel⟩
  have := P.isRightAdjoint_ι_rightOrthogonal
  let adj := Adjunction.ofIsRightAdjoint P.rightOrthogonal.ι
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  refine ⟨_, inferInstance, adj.unit, inferInstance, inferInstance, adj.isBousfieldLocalization, ?_⟩
  rw [← adj.isBousfieldLocalization.leftOrthogonal_essImage, adj.essImage_comp]
  rw [essImage_ι, isoClosure_eq_self]
  rw [leftOrthogonal_rightOrthogonal_eq_isoClosure, isoClosure_eq_self]

end CategoryTheory
