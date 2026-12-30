/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Restrict
public import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Comp
import TauCeti.AlgebraicGeometry.Modules.Tensor.HomExt

/-!
# Tensor products and base change for higher direct images

For a morphism of schemes `f : X ⟶ Y`, maps from a tensor product of modules on `Y` to
`R^q f_* K` are determined by their values on pure tensors after base change to the members
of any basis of opens of `Y`. In particular, one can test on affine opens.

For two commutative squares, `CommSq.higherDirectImageBaseChangeTranspose_horiz_comp_sectionMulLE`
compares multiplication by a section after the first base change with multiplication after
the composite base change, when the section is defined on an open containing the image of
the first source.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

/-- Morphisms from a tensor product to `R^q f_* K` agree if their values on pure tensors over
each member of a basis have the same base change to that open. -/
lemma tensor_higherDirectImage_hom_ext_of_restrict_of_isBasis
    {X Y : Scheme.{u}} (f : X ⟶ Y) {K : X.Modules} {q : ℕ} {A C : Y.Modules}
    {ι : Type*} {B : ι → Y.Opens} (hB : Opens.IsBasis (Set.range B))
    {a b : A ⊗ C ⟶ (f.higherDirectImage q).obj K}
    (h : ∀ (i : ι) (s : Γ(A, B i)) (x : Γ(C, B i)),
      ((higherDirectImageBaseChangeTranspose
        (isPullback_morphismRestrict f (B i)).flip.w q).app K).app (B i)
          (a.app (B i) (tmulRight A x s)) =
        ((higherDirectImageBaseChangeTranspose
          (isPullback_morphismRestrict f (B i)).flip.w q).app K).app (B i)
            (b.app (B i) (tmulRight A x s))) :
    a = b :=
  tensor_hom_ext_of_isBasis hB fun i s x ↦
    (bijective_higherDirectImageBaseChangeTranspose_app_app_morphismRestrict f (B i) q K le_rfl).1
      (h i s x)

-- Adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
/-- Morphisms from `A ⊗ B` to `R^q f_* K` agree if, over each affine open `V` of `Y`, their
values on pure tensors have the same base change to `V`. -/
lemma tensor_higherDirectImage_hom_ext_of_restrict_of_isAffineOpen
    {X Y : Scheme.{u}} (f : X ⟶ Y) {K : X.Modules} {q : ℕ} {A B : Y.Modules}
    {a b : A ⊗ B ⟶ (f.higherDirectImage q).obj K}
    (h : ∀ (V : Y.Opens) (_ : IsAffineOpen V) (s : Γ(A, V)) (x : Γ(B, V)),
      ((higherDirectImageBaseChangeTranspose
        (isPullback_morphismRestrict f V).flip.w q).app K).app V
          (a.app V (tmulRight A x s)) =
        ((higherDirectImageBaseChangeTranspose
          (isPullback_morphismRestrict f V).flip.w q).app K).app V (b.app V (tmulRight A x s))) :
    a = b :=
  f.tensor_higherDirectImage_hom_ext_of_restrict_of_isBasis Y.isBasis_range_affineOpens
    fun U ↦ h U.val U.property

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.CommSq

open AlgebraicGeometry Scheme.Modules Scheme.Hom

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- Let `s` be a section of `M` on an open `U` of `X` containing the image of `g' : X' ⟶ X`.
For two commutative squares, apply transposed base change to `Y'`, multiplication by `s` via `φ`,
then transposed base change to `Y''`. After transport by `(pullbackComp k' g').hom.app K`,
the result agrees with transposed base change along the composite followed by multiplication
by `s`. This holds on sections of `R^q f_* N` over any open `V` of `Y`. -/
lemma higherDirectImageBaseChangeTranspose_horiz_comp_sectionMulLE
    {X'' Y'' : Scheme.{u}} {f'' : X'' ⟶ Y''} {k : Y'' ⟶ Y'}
    {k' : X'' ⟶ X'} (w₁ : CommSq g' f' f g) (w₂ : CommSq k' f'' f' k) (q : ℕ) {M N K : X.Modules}
    (φ : M ⊗ N ⟶ K) {U : X.Opens} (hU : ⊤ ≤ g' ⁻¹ᵁ U) (s : Γ(M, U))
    {V : Y.Opens} (x : Γ((f.higherDirectImage q).obj N, V)) :
    ((f''.higherDirectImage q).map ((pullbackComp k' g').hom.app K)).app (k ⁻¹ᵁ g ⁻¹ᵁ V)
        (((higherDirectImageBaseChangeTranspose w₂.w q).app ((pullback g').obj K)).app (g ⁻¹ᵁ V)
          (((f'.higherDirectImage q).map (g'.sectionMulLE φ hU s)).app (g ⁻¹ᵁ V)
            (((higherDirectImageBaseChangeTranspose w₁.w q).app N).app V x))) =
      ((f''.higherDirectImage q).map ((k' ≫ g').sectionMulLE (U := U) φ
        (k'.preimage_top.ge.trans (k'.preimage_mono hU)) s)).app ((k ≫ g) ⁻¹ᵁ V)
        (((higherDirectImageBaseChangeTranspose (w₂.horiz_comp w₁).w q).app N).app V x) := by
  have hs : (f''.higherDirectImage q).map
        ((pullback k').map (g'.sectionMulLE φ hU s)) ≫
        (f''.higherDirectImage q).map ((pullbackComp k' g').hom.app K) =
      (f''.higherDirectImage q).map ((pullbackComp k' g').hom.app N) ≫
        (f''.higherDirectImage q).map ((k' ≫ g').sectionMulLE (U := U) φ
          (k'.preimage_top.ge.trans (k'.preimage_mono hU)) s) := by
    rw [← Functor.map_comp, ← Functor.map_comp, pullback_map_sectionMulLE]
  rw [w₁.higherDirectImageBaseChangeTranspose_horiz_comp_app_app_apply w₂ q N]
  exact (congrArg _ (w₂.higherDirectImageBaseChangeTranspose_app_app_map q
    (g'.sectionMulLE φ hU s) _)).trans
    (Scheme.Modules.Hom.app_app_eq_of_comp_eq hs _)

end CategoryTheory.CommSq
