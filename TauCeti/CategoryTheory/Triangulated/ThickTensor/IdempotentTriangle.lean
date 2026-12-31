/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Ideal
public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjoint
import TauCeti.CategoryTheory.Monoidal.UnitRetract
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Decomposition
import TauCeti.CategoryTheory.Triangulated.Orthogonal.ExtensionProduct
import TauCeti.CategoryTheory.Triangulated.Triangle.Tensor

/-!
# Idempotent triangles

Let `C` be a pretriangulated category with a monoidal structure such that each functor `X ⊗ -` is a
triangle functor. An *idempotent triangle* is a distinguished triangle `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` on the
tensor unit with `E ⊗ F = 0`. Idempotent triangles are the tensor-triangular form of smashing
localizations.

Tensoring a distinguished triangle with an object `X` gives a distinguished triangle, so `X ◁ f` is
an isomorphism for its first morphism `f` exactly when `X` tensored with its third object is zero
(`CategoryTheory.Pretriangulated.Triangle.isIso_whiskerLeft_mor₁_iff`), and similarly for the
second morphism. For a triangle `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` in a braided category,
this gives Balmer and Favi's criterion: `E ⊗ F = 0` if and only if `E ◁ (E ⟶ 𝟙)` is an
isomorphism, if and only if `F ◁ (𝟙 ⟶ F)` is an isomorphism. In particular `E ⊗ E ≅ E` and
`F ⊗ F ≅ F` for an idempotent triangle. The splitting of the unit when `F` has a dual is in
`TauCeti/CategoryTheory/Triangulated/DualizableIdempotent.lean`.

An idempotent triangle splits `C` into the two kernels `S` of `F ⊗ -` and `L` of `E ⊗ -`. Every
morphism from an object of `S` to an object of `L` is zero, and tensoring the triangle with `X`
puts `X` in a distinguished triangle `X ⊗ E ⟶ X ⊗ 𝟙 ⟶ X ⊗ F ⟶ (X ⊗ E)⟦1⟧` with `X ⊗ E` in `S` and
`X ⊗ F` in `L`. Hence `L` is the right orthogonal of `S` and `S` is the left orthogonal of `L`.
Both are thick tensor ideals, and the inclusion of `S` has a right adjoint: `S` is a smashing
ideal. The idempotent triangle is determined by `S`, up to a unique isomorphism that is the
identity on the unit.

Conversely, let `P` be a class closed under isomorphisms such that `P` and its right orthogonal are
both closed under tensoring with arbitrary objects. If the unit has a distinguished triangle
`E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` with `E` in `P` and `F` right orthogonal to `P`, then this triangle is
idempotent, `P` is the kernel of `F ⊗ -` and its right orthogonal is the kernel of `E ⊗ -`. So
smashing ideals and idempotent triangles determine each other. None of this uses the octahedral
axiom, a closed structure, coproducts or compact generation.

The objects `E` and `F` of such a triangle are a *left idempotent* and a *right idempotent* of `P`.
They are determined by `P` up to isomorphism. Let `P` and `Q` be smashing ideals with left
idempotents `E` and `E'` and right idempotents `F` and `F'`. Then

* `P` is contained in `Q` if and only if `E ⊗ F' = 0`;
* `E ⊗ E'` is a left idempotent of the intersection of `P` and `Q`;
* `F ⊗ F'` is a right idempotent of the class of all extensions of objects of `Q` by objects of `P`,
  which is the smallest thick tensor ideal that contains `P` and `Q`.

A point `x` of the spectrum is *weakly visible* if `{x} = Y₁ \ Y₂` for Thomason subsets `Y₁` and
`Y₂`. The Balmer–Favi idempotent at a weakly visible point is `E₁ ⊗ F₂`, where `E₁` and `F₂` come
from the idempotent triangles of `Y₁` and `Y₂`. The point does not necessarily determine these two
triangles, but it determines `E₁ ⊗ F₂` up to isomorphism, by Lemma 7.4 and Corollary 7.5 of the
paper of Balmer and Favi below. The categorical part of their argument is a criterion for
`E₁ ⊗ F₂ ≅ E₁' ⊗ F₂'` in terms of vanishing tensor products. It holds for arbitrary distinguished
triangles on the unit.

## Main results

* `TauCeti.isZero_tensorObj_tfae`: the characterizations of idempotent triangles.
* `TauCeti.rightOrthogonal_kernel_tensorLeft` and `TauCeti.leftOrthogonal_kernel_tensorLeft`:
  the two kernels of an idempotent triangle are each other's orthogonals.
* `TauCeti.isLeftAdjoint_ι_kernel_tensorLeft`: the kernel of `F ⊗ -` is a Bousfield subcategory.
* `TauCeti.existsUnique_triangle_iso_of_kernel_tensorLeft_eq`: an idempotent triangle is
  determined by the kernel of `F ⊗ -`.
* `TauCeti.nonempty_tensorObj_iso_tensorObj_of_isZero`: `E₁ ⊗ F₂ ≅ E₁' ⊗ F₂'` if four
  tensor products vanish.
* `CategoryTheory.ObjectProperty.eq_kernel_tensorLeft_of_distTriang` and
  `CategoryTheory.ObjectProperty.rightOrthogonal_eq_kernel_tensorLeft_of_distTriang`: a smashing
  ideal and its right orthogonal are the kernels of its idempotent triangle.
* `CategoryTheory.ObjectProperty.IsLeftIdempotent` and
  `CategoryTheory.ObjectProperty.IsRightIdempotent`: the idempotents of a class of objects, unique
  by `CategoryTheory.ObjectProperty.IsLeftIdempotent.nonempty_iso` and
  `CategoryTheory.ObjectProperty.IsRightIdempotent.nonempty_iso`.
* `CategoryTheory.ObjectProperty.IsLeftIdempotent.isZero_tensorObj_iff`: the inclusion of smashing
  ideals in terms of their idempotents.
* `CategoryTheory.ObjectProperty.IsLeftIdempotent.tensorObj` and
  `CategoryTheory.ObjectProperty.IsRightIdempotent.tensorObj`: the idempotents of the intersection
  and of the join of two smashing ideals.

## References

* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*,
  Proc. Lond. Math. Soc. 102 (2011), Proposition 3.1, Definition 3.2, Theorem 3.5,
  Proposition 3.11, Lemma 7.4 and Corollary 7.5.
-/

public section

namespace TauCeti

open CategoryTheory Limits MonoidalCategory Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [BraidedCategory C] {E F : C} {ε : E ⟶ 𝟙_ C} {η : 𝟙_ C ⟶ F} {δ : F ⟶ E⟦(1 : ℤ)⟧}
  (hT : Triangle.mk ε η δ ∈ distTriang C)

include hT

/-- **Idempotent triangles.** For a distinguished triangle `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` on the tensor unit,
the following are equivalent: `E ⊗ F` is zero; `E ◁ (E ⟶ 𝟙)` is an isomorphism; `F ◁ (𝟙 ⟶ F)` is
an isomorphism. So an idempotent triangle has `E ⊗ E ≅ E` and `F ⊗ F ≅ F`. -/
theorem isZero_tensorObj_tfae [(tensorLeft E).CommShift ℤ] [(tensorLeft E).IsTriangulated]
    [(tensorLeft F).CommShift ℤ] [(tensorLeft F).IsTriangulated] :
    List.TFAE [IsZero (E ⊗ F), IsIso (E ◁ ε), IsIso (F ◁ η)] := by
  tfae_have 1 ↔ 2 := ((Triangle.mk ε η δ).isIso_whiskerLeft_mor₁_iff hT E).symm
  tfae_have 1 ↔ 3 := ((Triangle.mk ε η δ).isIso_whiskerLeft_mor₂_iff hT F).trans
    ⟨fun h ↦ h.of_iso (β_ _ _), fun h ↦ h.of_iso (β_ _ _)⟩ |>.symm
  tfae_finish

omit hT [BraidedCategory C] in
/-- Let `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` and `E' ⟶ 𝟙 ⟶ F' ⟶ E'⟦1⟧` be distinguished triangles. An object `X`
with `X ⊗ F = 0` and `X ⊗ E' = 0` absorbs `E ⊗ F'`, that is, `X ≅ X ⊗ (E ⊗ F')`. -/
theorem nonempty_iso_tensorObj_of_isZero (hT : Triangle.mk ε η δ ∈ distTriang C) {E' F' : C}
    {ε' : E' ⟶ 𝟙_ C} {η' : 𝟙_ C ⟶ F'} {δ' : F' ⟶ E'⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk ε' η' δ' ∈ distTriang C) {X : C}
    [(tensorLeft X).CommShift ℤ] [(tensorLeft X).IsTriangulated]
    (hF : IsZero (X ⊗ F))
    (hE' : IsZero (X ⊗ E')) : Nonempty (X ≅ X ⊗ (E ⊗ F')) := by
  have : IsIso (X ◁ ε) := ((Triangle.mk ε η δ).isIso_whiskerLeft_mor₁_iff hT X).2 hF
  have : IsIso (X ◁ η') := ((Triangle.mk ε' η' δ').isIso_whiskerLeft_mor₂_iff hT' X).2 hE'
  exact ⟨(ρ_ X).symm ≪≫ asIso (X ◁ η') ≪≫
    whiskerRightIso ((ρ_ X).symm ≪≫ (asIso (X ◁ ε)).symm) F' ≪≫ α_ X E F'⟩

omit hT in
/-- **A vanishing criterion for `E₁ ⊗ F₂ ≅ E₁' ⊗ F₂'`**, the categorical part of Balmer–Favi,
Lemma 7.4 and Corollary 7.5. Let
`Eᵢ ⟶ 𝟙 ⟶ Fᵢ ⟶ Eᵢ⟦1⟧` and `Eᵢ' ⟶ 𝟙 ⟶ Fᵢ' ⟶ Eᵢ'⟦1⟧`, for `i = 1, 2`, be distinguished triangles.
If `E₁ ⊗ F₂` is killed by `F₁'` and by `E₂'`, and `E₁' ⊗ F₂'` is killed by `F₁` and by `E₂`, then
`E₁ ⊗ F₂ ≅ E₁' ⊗ F₂'`.

The motivation, which is not part of the statement, is the Balmer–Favi idempotent at a weakly
visible point `x` of the spectrum. It is `E₁ ⊗ F₂` for the idempotent triangles of two Thomason
subsets `Y₁` and `Y₂` with `Y₁ \ Y₂ = {x}`. For a second pair `Y₁'` and `Y₂'`, the first two
conditions correspond to `Y₁ \ Y₂` being contained in `Y₁'` and disjoint from `Y₂'`, and the other
two to the same with the pairs exchanged. So together they correspond to `Y₁ \ Y₂ = Y₁' \ Y₂'`. -/
theorem nonempty_tensorObj_iso_tensorObj_of_isZero {E₁ F₁ E₂ F₂ E₁' F₁' E₂' F₂' : C}
    {ε₁ : E₁ ⟶ 𝟙_ C} {η₁ : 𝟙_ C ⟶ F₁} {δ₁ : F₁ ⟶ E₁⟦(1 : ℤ)⟧}
    {ε₂ : E₂ ⟶ 𝟙_ C} {η₂ : 𝟙_ C ⟶ F₂} {δ₂ : F₂ ⟶ E₂⟦(1 : ℤ)⟧}
    {ε₁' : E₁' ⟶ 𝟙_ C} {η₁' : 𝟙_ C ⟶ F₁'} {δ₁' : F₁' ⟶ E₁'⟦(1 : ℤ)⟧}
    {ε₂' : E₂' ⟶ 𝟙_ C} {η₂' : 𝟙_ C ⟶ F₂'} {δ₂' : F₂' ⟶ E₂'⟦(1 : ℤ)⟧}
    (hT₁ : Triangle.mk ε₁ η₁ δ₁ ∈ distTriang C) (hT₂ : Triangle.mk ε₂ η₂ δ₂ ∈ distTriang C)
    (hT₁' : Triangle.mk ε₁' η₁' δ₁' ∈ distTriang C) (hT₂' : Triangle.mk ε₂' η₂' δ₂' ∈ distTriang C)
    [(tensorLeft (E₁ ⊗ F₂)).CommShift ℤ] [(tensorLeft (E₁ ⊗ F₂)).IsTriangulated]
    [(tensorLeft (E₁' ⊗ F₂')).CommShift ℤ] [(tensorLeft (E₁' ⊗ F₂')).IsTriangulated]
    (hF₁' : IsZero ((E₁ ⊗ F₂) ⊗ F₁')) (hE₂' : IsZero ((E₁ ⊗ F₂) ⊗ E₂'))
    (hF₁ : IsZero ((E₁' ⊗ F₂') ⊗ F₁)) (hE₂ : IsZero ((E₁' ⊗ F₂') ⊗ E₂)) :
    Nonempty (E₁ ⊗ F₂ ≅ E₁' ⊗ F₂') := by
  obtain ⟨e⟩ := nonempty_iso_tensorObj_of_isZero hT₁' hT₂' hF₁' hE₂'
  obtain ⟨e'⟩ := nonempty_iso_tensorObj_of_isZero hT₁ hT₂ hF₁ hE₂
  exact ⟨e ≪≫ β_ _ _ ≪≫ e'.symm⟩

variable [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorLeft X).IsTriangulated]

/-- Every morphism from an object killed by `F ⊗ -` to an object killed by `E ⊗ -` is zero, for a
distinguished triangle `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧`. -/
lemma kernel_tensorLeft_le_rightOrthogonal :
    (tensorLeft E).kernel ≤ (tensorLeft F).kernel.rightOrthogonal := by
  intro B hB A f hA
  have : IsIso (ε ▷ A) := ((Triangle.mk ε η δ).isIso_whiskerRight_mor₁_iff hT A).2 hA
  -- By naturality, `ε ▷ A ≫ λ ≫ f` factors through `E ⊗ B`, which is zero.
  have h : (ε ▷ A ≫ (λ_ A).hom) ≫ f = (ε ▷ A ≫ (λ_ A).hom) ≫ 0 := by
    rw [comp_zero, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
      IsZero.eq_zero_of_tgt hB (E ◁ f), zero_comp]
  exact (cancel_epi _).1 h

variable (hEF : IsZero (E ⊗ F))
include hEF

/-- For an idempotent triangle `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧`, every object `X` sits in a distinguished
triangle `Y ⟶ X ⟶ Z ⟶ Y⟦1⟧` with `Y` killed by `F ⊗ -` and `Z` killed by `E ⊗ -`, namely
`X ⊗ E ⟶ X ⟶ X ⊗ F ⟶ (X ⊗ E)⟦1⟧`. -/
theorem extensionProduct_kernel_tensorLeft_eq_top :
    (tensorLeft F).kernel.extensionProduct (tensorLeft E).kernel = ⊤ := by
  have hE : (tensorLeft F).kernel E := hEF.of_iso (β_ _ _)
  refine top_unique fun X _ ↦ ObjectProperty.prop_of_iso _ (ρ_ X)
    ⟨_, _, _, _, _, (tensorLeft X).map_distinguished _ hT, ?_, ?_⟩
  · exact ObjectProperty.prop_tensor_of_tensorLE_top X hE
  · exact ObjectProperty.prop_tensor_of_tensorLE_top (P := (tensorLeft E).kernel) X hEF

/-- For an idempotent triangle `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧`, the right orthogonal of the kernel of
`F ⊗ -` is the kernel of `E ⊗ -`. -/
theorem rightOrthogonal_kernel_tensorLeft :
    (tensorLeft F).kernel.rightOrthogonal = (tensorLeft E).kernel := by
  refine le_antisymm (fun Y hY ↦ ?_) (kernel_tensorLeft_le_rightOrthogonal hT)
  have hE : (tensorLeft F).kernel E := hEF.of_iso (β_ _ _)
  have hT' := (tensorLeft Y).map_distinguished _ hT
  -- The morphism `Y ⊗ E ⟶ Y ⊗ 𝟙` vanishes, so `Y ⊗ 𝟙` is a retract of `Y ⊗ F`.
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT' (𝟙 _)
    ((ObjectProperty.prop_of_iso _ (ρ_ Y).symm hY) _
      (ObjectProperty.prop_tensor_of_tensorLE_top Y hE))
  exact ObjectProperty.prop_of_iso _ (ρ_ Y) (ObjectProperty.prop_of_retract _ ⟨_, r, hr.symm⟩
    (ObjectProperty.prop_tensor_of_tensorLE_top (P := (tensorLeft E).kernel) Y hEF))

/-- For an idempotent triangle `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧`, the left orthogonal of the kernel of `E ⊗ -`
is the kernel of `F ⊗ -`. -/
theorem leftOrthogonal_kernel_tensorLeft :
    (tensorLeft E).kernel.leftOrthogonal = (tensorLeft F).kernel := by
  rw [← rightOrthogonal_kernel_tensorLeft hT hEF]
  refine ObjectProperty.leftOrthogonal_rightOrthogonal_of_extensionProduct_eq_top ?_
  rw [rightOrthogonal_kernel_tensorLeft hT hEF, extensionProduct_kernel_tensorLeft_eq_top hT hEF]

/-- For an idempotent triangle `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧`, the inclusion of the kernel of `F ⊗ -` has a
right adjoint: the kernel is a Bousfield subcategory. -/
theorem isLeftAdjoint_ι_kernel_tensorLeft : (tensorLeft F).kernel.ι.IsLeftAdjoint :=
  ObjectProperty.isLeftAdjoint_ι_of_extensionProduct_eq_top <| by
    rw [rightOrthogonal_kernel_tensorLeft hT hEF, extensionProduct_kernel_tensorLeft_eq_top hT hEF]

/-- For an idempotent triangle `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧`, the inclusion of the kernel of `E ⊗ -` has a
left adjoint. -/
theorem isRightAdjoint_ι_kernel_tensorLeft : (tensorLeft E).kernel.ι.IsRightAdjoint := by
  rw [ObjectProperty.isRightAdjoint_ι_iff_extensionProduct_eq_top,
    leftOrthogonal_kernel_tensorLeft hT hEF, extensionProduct_kernel_tensorLeft_eq_top hT hEF]

/-- **An idempotent triangle is determined by its ideal.** Two idempotent triangles
`E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` and `E' ⟶ 𝟙 ⟶ F' ⟶ E'⟦1⟧` for which `F ⊗ -` and `F' ⊗ -` have the same kernel
are isomorphic, by a unique isomorphism that is the identity on the unit. -/
theorem existsUnique_triangle_iso_of_kernel_tensorLeft_eq {E' F' : C}
    {ε' : E' ⟶ 𝟙_ C} {η' : 𝟙_ C ⟶ F'} {δ' : F' ⟶ E'⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk ε' η' δ' ∈ distTriang C) (hEF' : IsZero (E' ⊗ F'))
    (h : (tensorLeft F).kernel = (tensorLeft F').kernel) :
    ∃! φ : Triangle.mk ε η δ ≅ Triangle.mk ε' η' δ', φ.hom.hom₂ = 𝟙 (𝟙_ C) := by
  refine ObjectProperty.existsUnique_triangle_iso_of_le_rightOrthogonal
    (kernel_tensorLeft_le_rightOrthogonal hT) hT hT' (hEF.of_iso (β_ _ _)) hEF ?_ ?_ (Iso.refl _)
  · rw [h]
    exact hEF'.of_iso (β_ _ _)
  · rw [← rightOrthogonal_kernel_tensorLeft hT hEF, h, rightOrthogonal_kernel_tensorLeft hT' hEF']
    exact hEF'

omit hEF in
/-- The first half of the join of two smashing ideals. For an idempotent triangle
`E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` and an object `F'`, an object is killed by `F ⊗ F'` exactly when it is an
extension of an object killed by `F'` by an object killed by `F`. -/
theorem kernel_tensorLeft_tensorObj (hEF : IsZero (E ⊗ F)) (F' : C) :
    (tensorLeft (F ⊗ F')).kernel =
      (tensorLeft F).kernel.extensionProduct (tensorLeft F').kernel := by
  refine le_antisymm (fun X hX ↦ ?_)
    (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ (fun X hX ↦ ?_) fun X hX ↦ ?_)
  · -- Tensoring the triangle with `X` presents `X` as an extension of `X ⊗ F` by `X ⊗ E`.
    refine ObjectProperty.prop_of_iso _ (ρ_ X)
      ⟨_, _, _, _, _, (tensorLeft X).map_distinguished _ hT, ?_, ?_⟩
    · exact ObjectProperty.prop_tensor_of_tensorLE_top (P := (tensorLeft F).kernel) X
        (hEF.of_iso (β_ _ _))
    · exact IsZero.of_iso hX (whiskerLeftIso F' (β_ X F) ≪≫ (α_ F' F X).symm ≪≫
        whiskerRightIso (β_ F' F) X)
  · exact IsZero.of_iso ((tensorLeft F').map_isZero hX)
      (whiskerRightIso (β_ F F') X ≪≫ α_ F' F X)
  · exact IsZero.of_iso ((tensorLeft F).map_isZero hX) (α_ F F' X)

end TauCeti

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

section Kernel

variable [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorLeft X).IsTriangulated]
  [BraidedCategory C] {P : ObjectProperty C} [TensorLE (⊤ : ObjectProperty C) P P]
  {E F : C} {ε : E ⟶ 𝟙_ C} {η : 𝟙_ C ⟶ F} {δ : F ⟶ E⟦(1 : ℤ)⟧}
  (hT : Triangle.mk ε η δ ∈ distTriang C) (hE : P E)

include hT hE

/-- Let `P` absorb tensor factors. If the unit has a distinguished triangle `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` with
`E` in `P`, and `F ⊗ -` kills `P`, then the kernel of `F ⊗ -` is the closure of `P` under
isomorphisms. -/
theorem isoClosure_eq_kernel_tensorLeft_of_le (h : P ≤ (tensorLeft F).kernel) :
    P.isoClosure = (tensorLeft F).kernel := by
  refine ((isoClosure_le_iff _ _).2 h).antisymm fun X hX ↦ ?_
  -- `X` is isomorphic to `X ⊗ E`, which lies in `P`.
  have : IsIso (ε ▷ X) := ((Triangle.mk ε η δ).isIso_whiskerRight_mor₁_iff hT X).2 hX
  exact ⟨X ⊗ E, prop_tensor_of_tensorLE_top X hE, ⟨(β_ X E ≪≫ asIso (ε ▷ X) ≪≫ λ_ X).symm⟩⟩

variable [TensorLE (⊤ : ObjectProperty C) P.rightOrthogonal P.rightOrthogonal]
  (hF : P.rightOrthogonal F)

include hF

/-- Let `P` be closed under isomorphisms, and let `P` and its right orthogonal absorb tensor
factors. If the unit has a distinguished triangle `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` with `E` in `P` and `F` right
orthogonal to `P`, then `P` is the kernel of `F ⊗ -`. The triangle is then idempotent, by
`CategoryTheory.ObjectProperty.isZero_tensorObj_of_rightOrthogonal`. -/
theorem eq_kernel_tensorLeft_of_distTriang [P.IsClosedUnderIsomorphisms] :
    P = (tensorLeft F).kernel :=
  P.isoClosure_eq_self.symm.trans <| isoClosure_eq_kernel_tensorLeft_of_le hT hE fun X hX ↦
    (isZero_tensorObj_of_rightOrthogonal hX hF).of_iso (β_ F X)

/-- Let `P` and its right orthogonal absorb tensor factors. If the unit has a distinguished triangle
`E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` with `E` in `P` and `F` right orthogonal to `P`, then the right orthogonal of
`P` is the kernel of `E ⊗ -`. -/
theorem rightOrthogonal_eq_kernel_tensorLeft_of_distTriang :
    P.rightOrthogonal = (tensorLeft E).kernel := by
  ext X
  constructor
  · exact fun hX ↦ isZero_tensorObj_of_rightOrthogonal hE hX
  · -- `X` is isomorphic to `F ⊗ X`, which lies in the right orthogonal of `P`.
    intro hX
    have : IsIso (η ▷ X) := ((Triangle.mk ε η δ).isIso_whiskerRight_mor₂_iff hT X).2 hX
    exact P.rightOrthogonal.prop_of_iso ((asIso (η ▷ X)).symm ≪≫ λ_ X) (prop_tensor_right hF X)

end Kernel

/-! ### The idempotents of a smashing ideal -/

section Idempotents

variable (P : ObjectProperty C)

/-- An object `E` is a left idempotent of `P` if it is the first object of a localization triangle
`E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` of the unit, with `E` in `P` and `F` right orthogonal to `P`. If `P` is a
smashing ideal, then the triangle is idempotent. -/
def IsLeftIdempotent : ObjectProperty C := fun E ↦
  ∃ (F : C) (ε : E ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ F) (δ : F ⟶ E⟦(1 : ℤ)⟧),
    Triangle.mk ε η δ ∈ distTriang C ∧ P E ∧ P.rightOrthogonal F

/-- An object `F` is a right idempotent of `P` if it is the third object of a localization triangle
`E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` of the unit, with `E` in `P` and `F` right orthogonal to `P`. If `P` is a
smashing ideal, then the triangle is idempotent. -/
def IsRightIdempotent : ObjectProperty C := fun F ↦
  ∃ (E : C) (ε : E ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ F) (δ : F ⟶ E⟦(1 : ℤ)⟧),
    Triangle.mk ε η δ ∈ distTriang C ∧ P E ∧ P.rightOrthogonal F

lemma isLeftIdempotent_iff (E : C) :
    P.IsLeftIdempotent E ↔ ∃ (F : C) (ε : E ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ F) (δ : F ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk ε η δ ∈ distTriang C ∧ P E ∧ P.rightOrthogonal F := Iff.rfl

lemma isRightIdempotent_iff (F : C) :
    P.IsRightIdempotent F ↔ ∃ (E : C) (ε : E ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ F) (δ : F ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk ε η δ ∈ distTriang C ∧ P E ∧ P.rightOrthogonal F := Iff.rfl

variable {P} {E E' F F' : C}

/-- A left idempotent of `P` belongs to `P`. -/
lemma IsLeftIdempotent.prop (hE : P.IsLeftIdempotent E) : P E := by
  obtain ⟨_, _, _, _, _, h, _⟩ := hE
  exact h

/-- A right idempotent of `P` is right orthogonal to `P`. -/
lemma IsRightIdempotent.rightOrthogonal (hF : P.IsRightIdempotent F) : P.rightOrthogonal F := by
  obtain ⟨_, _, _, _, _, _, h⟩ := hF
  exact h

variable (P) in
/-- A class of objects has a left idempotent exactly when it has a right idempotent. -/
lemma exists_isLeftIdempotent_iff_exists_isRightIdempotent :
    (∃ E, P.IsLeftIdempotent E) ↔ ∃ F, P.IsRightIdempotent F :=
  ⟨fun ⟨E, F, h⟩ ↦ ⟨F, E, h⟩, fun ⟨F, E, h⟩ ↦ ⟨E, F, h⟩⟩

instance [P.IsClosedUnderIsomorphisms] : P.IsLeftIdempotent.IsClosedUnderIsomorphisms where
  of_iso := fun e ⟨F, ε, η, δ, hT, hE, hF⟩ ↦
    ⟨F, e.inv ≫ ε, η, δ ≫ e.hom⟦1⟧', isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ e.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
        (by simp [← Functor.map_comp])), P.prop_of_iso e hE, hF⟩

instance : P.IsRightIdempotent.IsClosedUnderIsomorphisms where
  of_iso := fun e ⟨E, ε, η, δ, hT, hE, hF⟩ ↦
    ⟨E, ε, η ≫ e.hom, e.inv ≫ δ, isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp) (by simp)),
      hE, P.rightOrthogonal.prop_of_iso e hF⟩

/-- The unit is a left idempotent of the class of all objects. -/
lemma isLeftIdempotent_top : (⊤ : ObjectProperty C).IsLeftIdempotent (𝟙_ C) := by
  open ZeroObject in
  exact ⟨0, 𝟙 _, 0, 0, contractible_distinguished _, trivial, prop_zero _⟩

/-- Zero is a right idempotent of the class of all objects. -/
lemma isRightIdempotent_top (hF : IsZero F) : (⊤ : ObjectProperty C).IsRightIdempotent F := by
  open ZeroObject in
  exact prop_of_iso _ ((isZero_zero C).iso hF)
    ⟨𝟙_ C, 𝟙 _, 0, 0, contractible_distinguished _, trivial, prop_zero _⟩

/-- Zero is a left idempotent of the class of zero objects. -/
lemma isLeftIdempotent_isZero (hE : IsZero E) : IsLeftIdempotent (IsZero (C := C)) E := by
  open ZeroObject in
  exact prop_of_iso _ ((isZero_zero C).iso hE)
    ⟨𝟙_ C, 0, 𝟙 _, 0, contractible_distinguished₁ _, isZero_zero C, fun _ f hX ↦ hX.eq_of_src f 0⟩

/-- The unit is a right idempotent of the class of zero objects. -/
lemma isRightIdempotent_isZero : IsRightIdempotent (IsZero (C := C)) (𝟙_ C) := by
  open ZeroObject in
  exact ⟨0, 0, 𝟙 _, 0, contractible_distinguished₁ _, isZero_zero C, fun _ f hX ↦ hX.eq_of_src f 0⟩

section Unique

variable [P.IsStableUnderShiftBy (1 : ℤ)]

/-- Two left idempotents of the same class are isomorphic. -/
theorem IsLeftIdempotent.nonempty_iso (hE : P.IsLeftIdempotent E) (hE' : P.IsLeftIdempotent E') :
    Nonempty (E ≅ E') := by
  obtain ⟨F, ε, η, δ, hT, hE, hF⟩ := hE
  obtain ⟨F', ε', η', δ', hT', hE', hF'⟩ := hE'
  obtain ⟨φ, -⟩ := (existsUnique_triangle_iso_of_le_rightOrthogonal le_rfl hT hT' hE hF hE' hF'
    (Iso.refl _)).exists
  exact ⟨Triangle.π₁.mapIso φ⟩

/-- Two right idempotents of the same class are isomorphic. -/
theorem IsRightIdempotent.nonempty_iso (hF : P.IsRightIdempotent F)
    (hF' : P.IsRightIdempotent F') : Nonempty (F ≅ F') := by
  obtain ⟨E, ε, η, δ, hT, hE, hF⟩ := hF
  obtain ⟨E', ε', η', δ', hT', hE', hF'⟩ := hF'
  obtain ⟨φ, -⟩ := (existsUnique_triangle_iso_of_le_rightOrthogonal le_rfl hT hT' hE hF hE' hF'
    (Iso.refl _)).exists
  exact ⟨Triangle.π₃.mapIso φ⟩

end Unique

variable [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorLeft X).IsTriangulated]
  [BraidedCategory C] [TensorLE (⊤ : ObjectProperty C) P P]
  [TensorLE (⊤ : ObjectProperty C) P.rightOrthogonal P.rightOrthogonal]

/-- If `P` and its right orthogonal absorb tensor factors, then the closure of `P` under
isomorphisms is the kernel of the tensor product with a right idempotent of `P`. -/
theorem IsRightIdempotent.isoClosure_eq_kernel_tensorLeft (hF : P.IsRightIdempotent F) :
    P.isoClosure = (tensorLeft F).kernel := by
  obtain ⟨_, _, _, _, hT, hE, hF⟩ := hF
  exact isoClosure_eq_kernel_tensorLeft_of_le hT hE fun X hX ↦
    (isZero_tensorObj_of_rightOrthogonal hX hF).of_iso (β_ F X)

/-- A smashing ideal is the kernel of the tensor product with its right idempotent. -/
theorem IsRightIdempotent.eq_kernel_tensorLeft [P.IsClosedUnderIsomorphisms]
    (hF : P.IsRightIdempotent F) : P = (tensorLeft F).kernel :=
  P.isoClosure_eq_self.symm.trans hF.isoClosure_eq_kernel_tensorLeft

/-- The right orthogonal of a smashing ideal is the kernel of the tensor product with its left
idempotent. -/
theorem IsLeftIdempotent.rightOrthogonal_eq_kernel_tensorLeft (hE : P.IsLeftIdempotent E) :
    P.rightOrthogonal = (tensorLeft E).kernel := by
  obtain ⟨_, _, _, _, hT, hE, hF⟩ := hE
  exact rightOrthogonal_eq_kernel_tensorLeft_of_distTriang hT hE hF

/-- Tensoring an object of a smashing ideal with the left idempotent does not change it. In
particular `E ⊗ E ≅ E` for a left idempotent `E`. -/
theorem IsLeftIdempotent.nonempty_tensorObj_iso (hE : P.IsLeftIdempotent E) {X : C} (hX : P X) :
    Nonempty (E ⊗ X ≅ X) := by
  obtain ⟨F, ε, η, δ, hT, _, hF⟩ := hE
  have : IsIso (ε ▷ X) := ((Triangle.mk ε η δ).isIso_whiskerRight_mor₁_iff hT X).2
    ((isZero_tensorObj_of_rightOrthogonal hX hF).of_iso (β_ F X))
  exact ⟨asIso (ε ▷ X) ≪≫ λ_ X⟩

/-- Tensoring an object of the right orthogonal of a smashing ideal with the right idempotent does
not change it. In particular `F ⊗ F ≅ F` for a right idempotent `F`. -/
theorem IsRightIdempotent.nonempty_tensorObj_iso (hF : P.IsRightIdempotent F) {X : C}
    (hX : P.rightOrthogonal X) : Nonempty (F ⊗ X ≅ X) := by
  obtain ⟨E, ε, η, δ, hT, hE, _⟩ := hF
  have : IsIso (η ▷ X) := ((Triangle.mk ε η δ).isIso_whiskerRight_mor₂_iff hT X).2
    (isZero_tensorObj_of_rightOrthogonal hE hX)
  exact ⟨(asIso (η ▷ X)).symm ≪≫ λ_ X⟩

variable {Q : ObjectProperty C} [TensorLE (⊤ : ObjectProperty C) Q Q]
  [TensorLE (⊤ : ObjectProperty C) Q.rightOrthogonal Q.rightOrthogonal]

/-- **Comparison of smashing ideals.** For smashing ideals `P` and `Q`, the left idempotent of `P`
is killed by the right idempotent of `Q` exactly when `P` is contained in `Q`. -/
theorem IsLeftIdempotent.isZero_tensorObj_iff [Q.IsClosedUnderIsomorphisms]
    (hE : P.IsLeftIdempotent E) (hF : Q.IsRightIdempotent F) : IsZero (E ⊗ F) ↔ P ≤ Q := by
  refine ⟨fun h X hX ↦ ?_, fun h ↦ isZero_tensorObj_of_rightOrthogonal (h E hE.prop)
    hF.rightOrthogonal⟩
  have hQ : Q E := by
    rw [hF.eq_kernel_tensorLeft]
    exact h.of_iso (β_ F E)
  obtain ⟨e⟩ := hE.nonempty_tensorObj_iso hX
  exact Q.prop_of_iso e (prop_tensor_right hQ X)

/-- For left idempotents `E` and `E'` of smashing ideals `P` and `Q`, the intersection of `P` and
`Q` is, up to isomorphism, the kernel of the tensor product with the third object of a distinguished
triangle on `E ⊗ E' ⟶ 𝟙`. -/
private lemma IsLeftIdempotent.exists_isoClosure_inf_eq_kernel_tensorLeft
    [P.IsClosedUnderIsomorphisms] (hE : P.IsLeftIdempotent E) (hE' : Q.IsLeftIdempotent E') :
    ∃ (G : C) (e : E ⊗ E' ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ G) (h : G ⟶ (E ⊗ E')⟦(1 : ℤ)⟧),
      Triangle.mk e g h ∈ distTriang C ∧ (P ⊓ Q) (E ⊗ E') ∧
        (P ⊓ Q).isoClosure = (tensorLeft G).kernel := by
  have hEE' : (P ⊓ Q) (E ⊗ E') :=
    ⟨prop_tensor_right hE.prop E', prop_tensor_of_tensorLE_top E hE'.prop⟩
  obtain ⟨F, ε, η, δ, hT, _, hF⟩ := hE
  obtain ⟨F', ε', η', δ', hT', _, hF'⟩ := hE'
  obtain ⟨G, g, h, hG⟩ := distinguished_cocone_triangle ((ε ⊗ₘ ε') ≫ (λ_ (𝟙_ C)).hom)
  refine ⟨G, _, g, h, hG, hEE', isoClosure_eq_kernel_tensorLeft_of_le hG hEE' fun X hX ↦ ?_⟩
  -- Both `X ◁ ε` and `X ◁ ε'` are isomorphisms for `X` in `P ⊓ Q`.
  have : IsIso (X ◁ ε) := ((Triangle.mk ε η δ).isIso_whiskerLeft_mor₁_iff hT X).2
    (isZero_tensorObj_of_rightOrthogonal hX.1 hF)
  have : IsIso (X ◁ ε') := ((Triangle.mk ε' η' δ').isIso_whiskerLeft_mor₁_iff hT' X).2
    (isZero_tensorObj_of_rightOrthogonal hX.2 hF')
  exact (((Triangle.mk _ g h).isIso_whiskerLeft_mor₁_iff hG X).1
    (TauCeti.isIso_whiskerLeft_tensorHom_comp_leftUnitor_hom X ε ε')).of_iso (β_ G X)

/-- **Intersections of smashing ideals.** The tensor product of left idempotents of two smashing
ideals is a left idempotent of their intersection. -/
theorem IsLeftIdempotent.tensorObj [P.IsClosedUnderIsomorphisms] (hE : P.IsLeftIdempotent E)
    (hE' : Q.IsLeftIdempotent E') : (P ⊓ Q).IsLeftIdempotent (E ⊗ E') := by
  obtain ⟨G, e, g, h, hG, hEE', hPQ⟩ := hE.exists_isoClosure_inf_eq_kernel_tensorLeft hE'
  refine ⟨G, e, g, h, hG, hEE', antitone_rightOrthogonal (le_isoClosure _) _ ?_⟩
  replace hEE' := le_isoClosure _ _ hEE'
  rw [hPQ] at hEE' ⊢
  exact TauCeti.kernel_tensorLeft_le_rightOrthogonal hG G (hEE'.of_iso (β_ _ _))

/-- The right orthogonal of the intersection of two smashing ideals is the kernel of the tensor
product with `E ⊗ E'`, where `E` and `E'` are left idempotents of the two ideals. So it absorbs
tensor factors, and the intersection is again a smashing ideal. -/
theorem IsLeftIdempotent.rightOrthogonal_inf_eq_kernel_tensorLeft [P.IsClosedUnderIsomorphisms]
    (hE : P.IsLeftIdempotent E) (hE' : Q.IsLeftIdempotent E') :
    (P ⊓ Q).rightOrthogonal = (tensorLeft (E ⊗ E')).kernel := by
  obtain ⟨G, e, g, h, hG, hEE', hPQ⟩ := hE.exists_isoClosure_inf_eq_kernel_tensorLeft hE'
  replace hEE' := le_isoClosure _ _ hEE'
  rw [hPQ] at hEE'
  rw [← TauCeti.rightOrthogonal_kernel_tensorLeft hG (hEE'.of_iso (β_ _ _)), ← hPQ]
  -- A class and its closure under isomorphisms have the same right orthogonal.
  exact le_antisymm ((le_leftOrthogonal_iff_le_rightOrthogonal _ _).1
    ((isoClosure_le_iff _ _).2 (le_leftOrthogonal_rightOrthogonal _)))
    (antitone_rightOrthogonal (le_isoClosure _))

/-- **Joins of smashing ideals.** Let `F` and `F'` be right idempotents of two smashing ideals `P`
and `Q`. The extensions of objects of `Q` by objects of `P` are the kernel of the tensor product
with `F ⊗ F'`. So they form the smallest thick tensor ideal that contains `P` and `Q`. -/
theorem IsRightIdempotent.extensionProduct_eq_kernel_tensorLeft
    (hF : P.IsRightIdempotent F) (hF' : Q.IsRightIdempotent F') :
    P.extensionProduct Q = (tensorLeft (F ⊗ F')).kernel := by
  rw [← extensionProduct_isoClosure_left, ← extensionProduct_isoClosure_right,
    hF.isoClosure_eq_kernel_tensorLeft, hF'.isoClosure_eq_kernel_tensorLeft]
  obtain ⟨_, _, _, _, hT, hE, hF⟩ := hF
  exact (TauCeti.kernel_tensorLeft_tensorObj hT (isZero_tensorObj_of_rightOrthogonal hE hF) F').symm

/-- **Joins of smashing ideals.** The tensor product of right idempotents of two smashing ideals `P`
and `Q` is a right idempotent of the ideal of all extensions of objects of `Q` by objects of `P`,
the smallest thick tensor ideal that contains `P` and `Q`. -/
theorem IsRightIdempotent.tensorObj (hF : P.IsRightIdempotent F) (hF' : Q.IsRightIdempotent F') :
    (P.extensionProduct Q).IsRightIdempotent (F ⊗ F') := by
  have hker := hF.extensionProduct_eq_kernel_tensorLeft hF'
  have hP : P.rightOrthogonal (F ⊗ F') := prop_tensor_right hF.rightOrthogonal F'
  have hQ : Q.rightOrthogonal (F ⊗ F') := prop_tensor_of_tensorLE_top F hF'.rightOrthogonal
  obtain ⟨E, ε, η, δ, hT, hE, hF⟩ := hF
  obtain ⟨E', ε', η', δ', hT', hE', hF'⟩ := hF'
  -- `P` and `Q` contain the zero objects `F ⊗ E` and `F' ⊗ E'`.
  have : P.ContainsZero := ⟨F ⊗ E,
    (isZero_tensorObj_of_rightOrthogonal hE hF).of_iso (β_ F E),
    prop_tensor_of_tensorLE_top F hE⟩
  have : Q.ContainsZero := ⟨F' ⊗ E',
    (isZero_tensorObj_of_rightOrthogonal hE' hF').of_iso (β_ F' E'),
    prop_tensor_of_tensorLE_top F' hE'⟩
  obtain ⟨D, d, h, hD⟩ := distinguished_cocone_triangle₁ ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η'))
  refine ⟨D, d, _, h, hD, ?_, by rw [rightOrthogonal_extensionProduct]; exact ⟨hP, hQ⟩⟩
  -- `F ⊗ F'` is right orthogonal to `P` and `Q`, so both units become isomorphisms on it.
  have : IsIso ((F ⊗ F') ◁ η) := ((Triangle.mk ε η δ).isIso_whiskerLeft_mor₂_iff hT _).2
    ((isZero_tensorObj_of_rightOrthogonal hE hP).of_iso (β_ _ _))
  have : IsIso ((F ⊗ F') ◁ η') := ((Triangle.mk ε' η' δ').isIso_whiskerLeft_mor₂_iff hT' _).2
    ((isZero_tensorObj_of_rightOrthogonal hE' hQ).of_iso (β_ _ _))
  rw [hker]
  exact ((Triangle.mk d _ h).isIso_whiskerLeft_mor₂_iff hD _).1
    (TauCeti.isIso_whiskerLeft_leftUnitor_inv_comp_tensorHom _ η η')

end Idempotents

end CategoryTheory.ObjectProperty
