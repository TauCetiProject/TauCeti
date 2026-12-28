/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Ideal
public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjoint
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Decomposition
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

Balmer and Favi attach to a point of the spectrum an object `E₁ ⊗ F₂`, where `E₁` and `F₂` come from
two idempotent triangles that are not determined by the point (Lemma 7.4 and Corollary 7.5 of the
paper below show that `E₁ ⊗ F₂` is). The categorical part of their argument is a criterion for
`E₁ ⊗ F₂ ≅ E₁' ⊗ F₂'` in terms of vanishing tensor products. It holds for arbitrary distinguished
triangles on the unit.

Conversely, let `P` be a class closed under isomorphisms such that `P` and its right orthogonal are
both closed under tensoring with arbitrary objects. If the unit has a distinguished triangle
`E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` with `E` in `P` and `F` right orthogonal to `P`, then this triangle is
idempotent, `P` is the kernel of `F ⊗ -` and its right orthogonal is the kernel of `E ⊗ -`. So
smashing ideals and idempotent triangles determine each other. None of this uses the octahedral
axiom, a closed structure, coproducts or compact generation.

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

## References

* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*,
  Proc. Lond. Math. Soc. 102 (2011), Proposition 3.1, Definition 3.2 and Theorem 3.5.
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

omit hT hEF [BraidedCategory C] in
/-- Let `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` and `E' ⟶ 𝟙 ⟶ F' ⟶ E'⟦1⟧` be distinguished triangles. An object `X`
with `X ⊗ F = 0` and `X ⊗ E' = 0` absorbs `E ⊗ F'`, that is, `X ≅ X ⊗ (E ⊗ F')`. -/
theorem nonempty_iso_tensorObj_of_isZero (hT : Triangle.mk ε η δ ∈ distTriang C) {E' F' : C}
    {ε' : E' ⟶ 𝟙_ C} {η' : 𝟙_ C ⟶ F'} {δ' : F' ⟶ E'⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk ε' η' δ' ∈ distTriang C) {X : C} (hF : IsZero (X ⊗ F))
    (hE' : IsZero (X ⊗ E')) : Nonempty (X ≅ X ⊗ (E ⊗ F')) := by
  have : IsIso (X ◁ ε) := ((Triangle.mk ε η δ).isIso_whiskerLeft_mor₁_iff hT X).2 hF
  have : IsIso (X ◁ η') := ((Triangle.mk ε' η' δ').isIso_whiskerLeft_mor₂_iff hT' X).2 hE'
  exact ⟨(ρ_ X).symm ≪≫ asIso (X ◁ η') ≪≫
    whiskerRightIso ((ρ_ X).symm ≪≫ (asIso (X ◁ ε)).symm) F' ≪≫ α_ X E F'⟩

omit hT hEF in
/-- **A vanishing criterion for `E₁ ⊗ F₂ ≅ E₁' ⊗ F₂'`**, the categorical part of Balmer–Favi,
Lemma 7.4 and Corollary 7.5. Let
`Eᵢ ⟶ 𝟙 ⟶ Fᵢ ⟶ Eᵢ⟦1⟧` and `Eᵢ' ⟶ 𝟙 ⟶ Fᵢ' ⟶ Eᵢ'⟦1⟧`, for `i = 1, 2`, be distinguished triangles.
If `E₁ ⊗ F₂` is killed by `F₁'` and by `E₂'`, and `E₁' ⊗ F₂'` is killed by `F₁` and by `E₂`, then
`E₁ ⊗ F₂ ≅ E₁' ⊗ F₂'`.

The motivation, which is not part of the statement, is the Balmer–Favi idempotent at a point `P` of
the spectrum. It is `E₁ ⊗ F₂` for the idempotent triangles of two Thomason subsets `Y₁` and `Y₂`
with `Y₁ \ Y₂ = {P}`. For a second pair `Y₁'` and `Y₂'`, the first two conditions correspond to
`Y₁ \ Y₂` being contained in `Y₁'` and disjoint from `Y₂'`, and the other two to the same with the
pairs exchanged. So together they correspond to `Y₁ \ Y₂ = Y₁' \ Y₂'`. -/
theorem nonempty_tensorObj_iso_tensorObj_of_isZero {E₁ F₁ E₂ F₂ E₁' F₁' E₂' F₂' : C}
    {ε₁ : E₁ ⟶ 𝟙_ C} {η₁ : 𝟙_ C ⟶ F₁} {δ₁ : F₁ ⟶ E₁⟦(1 : ℤ)⟧}
    {ε₂ : E₂ ⟶ 𝟙_ C} {η₂ : 𝟙_ C ⟶ F₂} {δ₂ : F₂ ⟶ E₂⟦(1 : ℤ)⟧}
    {ε₁' : E₁' ⟶ 𝟙_ C} {η₁' : 𝟙_ C ⟶ F₁'} {δ₁' : F₁' ⟶ E₁'⟦(1 : ℤ)⟧}
    {ε₂' : E₂' ⟶ 𝟙_ C} {η₂' : 𝟙_ C ⟶ F₂'} {δ₂' : F₂' ⟶ E₂'⟦(1 : ℤ)⟧}
    (hT₁ : Triangle.mk ε₁ η₁ δ₁ ∈ distTriang C) (hT₂ : Triangle.mk ε₂ η₂ δ₂ ∈ distTriang C)
    (hT₁' : Triangle.mk ε₁' η₁' δ₁' ∈ distTriang C) (hT₂' : Triangle.mk ε₂' η₂' δ₂' ∈ distTriang C)
    (hF₁' : IsZero ((E₁ ⊗ F₂) ⊗ F₁')) (hE₂' : IsZero ((E₁ ⊗ F₂) ⊗ E₂'))
    (hF₁ : IsZero ((E₁' ⊗ F₂') ⊗ F₁)) (hE₂ : IsZero ((E₁' ⊗ F₂') ⊗ E₂)) :
    Nonempty (E₁ ⊗ F₂ ≅ E₁' ⊗ F₂') := by
  obtain ⟨e⟩ := nonempty_iso_tensorObj_of_isZero hT₁' hT₂' hF₁' hE₂'
  obtain ⟨e'⟩ := nonempty_iso_tensorObj_of_isZero hT₁ hT₂ hF₁ hE₂
  exact ⟨e ≪≫ β_ _ _ ≪≫ e'.symm⟩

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

end TauCeti

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorLeft X).IsTriangulated]
  [BraidedCategory C] {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
  [TensorLE (⊤ : ObjectProperty C) P P]
  [TensorLE (⊤ : ObjectProperty C) P.rightOrthogonal P.rightOrthogonal]
  {E F : C} {ε : E ⟶ 𝟙_ C} {η : 𝟙_ C ⟶ F} {δ : F ⟶ E⟦(1 : ℤ)⟧}
  (hT : Triangle.mk ε η δ ∈ distTriang C) (hE : P E) (hF : P.rightOrthogonal F)

include hT hE hF

/-- Let `P` be closed under isomorphisms, and let `P` and its right orthogonal absorb tensor
factors. If the unit has a distinguished triangle `E ⟶ 𝟙 ⟶ F ⟶ E⟦1⟧` with `E` in `P` and `F` right
orthogonal to `P`, then `P` is the kernel of `F ⊗ -`. The triangle is then idempotent, by
`CategoryTheory.ObjectProperty.isZero_tensorObj_of_rightOrthogonal`. -/
theorem eq_kernel_tensorLeft_of_distTriang : P = (tensorLeft F).kernel := by
  ext X
  constructor
  · exact fun hX ↦ (isZero_tensorObj_of_rightOrthogonal hX hF).of_iso (β_ F X)
  · -- `X` is isomorphic to `E ⊗ X`, which lies in `P`.
    intro hX
    have : IsIso (ε ▷ X) := ((Triangle.mk ε η δ).isIso_whiskerRight_mor₁_iff hT X).2 hX
    exact P.prop_of_iso (asIso (ε ▷ X) ≪≫ λ_ X) (prop_tensor_right hE X)

omit [P.IsClosedUnderIsomorphisms] in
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

end CategoryTheory.ObjectProperty
