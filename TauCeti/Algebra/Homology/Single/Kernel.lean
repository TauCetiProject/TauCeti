/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Exactness of coaugmented cochain complexes

For a nonnegative cochain complex `K` coaugmented from `X` by `ι : X[0] ⟶ K`, a quasi-isomorphism in
degree `0` makes `X ⟶ K⁰ ⟶ K¹` exact with `X ⟶ K⁰` a monomorphism, and conversely
(`CochainComplex.quasiIsoAt_zero_iff_exact_and_mono_f_zero`). A quasi-isomorphism in degree `n + 1`
makes `K` exact there. No injectivity of the terms of `K` is needed. This is the cochain counterpart
of `TauCeti/Algebra/Homology/Single/Cokernel.lean`. The coaugmentations are natural in morphisms of
coaugmented complexes (`CochainComplex.fromSingle₀Equiv_comp_f_zero`), and a functor preserving zero
morphisms sends the coaugmentation into the degree-zero cycles of the image complex
(`CategoryTheory.Functor.map_fromSingle₀Equiv_val_comp_d`).

The argument uses Mathlib's `ShortComplex.quasiIso_iff_of_zeros`.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe v v' u u'

namespace CochainComplex

section

variable {C : Type u} [Category.{v} C] [Abelian C] {K : CochainComplex C ℕ} {X : C}
  (ι : (single₀ C).obj X ⟶ K)

/-- A morphism `ι : X[0] ⟶ K` is a quasi-isomorphism in degree `0` exactly when `X ⟶ K⁰ ⟶ K¹` is
exact and `X ⟶ K⁰` is a monomorphism. -/
lemma quasiIsoAt_zero_iff_exact_and_mono_f_zero :
    QuasiIsoAt ι 0 ↔ (ShortComplex.mk (ι.f 0) (K.d 0 1)
      (HomologicalComplex.single_f_d ι 1)).Exact ∧ Mono (ι.f 0) :=
  (quasiIsoAt₀_iff ι).trans <| ShortComplex.quasiIso_iff_of_zeros
    ((shortComplexFunctor' C (ComplexShape.up ℕ) 0 0 1).map ι)
    (single_obj_d (ComplexShape.up ℕ) 0 X 0 0) (single_obj_d (ComplexShape.up ℕ) 0 X 0 1)
    (K.shape _ _ (by simp))

/-- A quasi-isomorphism `ι : X[0] ⟶ K` in degree `0` makes `X ⟶ K⁰ ⟶ K¹` exact. -/
lemma exact_f_zero_of_quasiIsoAt [QuasiIsoAt ι 0] :
    (ShortComplex.mk (ι.f 0) (K.d 0 1) (HomologicalComplex.single_f_d ι 1)).Exact :=
  ((quasiIsoAt_zero_iff_exact_and_mono_f_zero ι).1 inferInstance).1

/-- A quasi-isomorphism `ι : X[0] ⟶ K` in degree `0` embeds `X` into `K⁰`. -/
instance mono_f_zero_of_quasiIsoAt [QuasiIsoAt ι 0] : Mono (ι.f 0) :=
  ((quasiIsoAt_zero_iff_exact_and_mono_f_zero ι).1 inferInstance).2

/-- A morphism `ι : X[0] ⟶ K` which is a quasi-isomorphism in a positive degree makes `K` exact
there. -/
lemma exactAt_succ_of_quasiIsoAt (n : ℕ) [QuasiIsoAt ι (n + 1)] : K.ExactAt (n + 1) := by
  rw [← quasiIsoAt_iff_exactAt ι (n + 1) (exactAt_succ_single_obj _ _)]
  infer_instance

/-- A morphism `ι : X[0] ⟶ K` which is a quasi-isomorphism in degree `n + 1` makes
`Kⁿ ⟶ Kⁿ⁺¹ ⟶ Kⁿ⁺²` exact. -/
lemma exact_succ_of_quasiIsoAt (n : ℕ) [QuasiIsoAt ι (n + 1)] :
    (ShortComplex.mk _ _ (K.d_comp_d n (n + 1) (n + 2))).Exact :=
  (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp)
    (by simp only [CochainComplex.next]; rfl)).1 (exactAt_succ_of_quasiIsoAt ι n)

end

section Naturality

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {K L : CochainComplex C ℕ} {X Y : C} {ι : (single₀ C).obj X ⟶ K} {ι' : (single₀ C).obj Y ⟶ L}
  {f : X ⟶ Y} {φ : K ⟶ L}

/-- Naturality of coaugmentations: if a morphism of complexes `φ : K ⟶ L` lies over
`f : X ⟶ Y`, in the sense that `ι ≫ φ = f[0] ≫ ι'`, then the coaugmentations
`X ⟶ K⁰` and `Y ⟶ L⁰` commute with `f` and `φ⁰`. -/
lemma fromSingle₀Equiv_comp_f_zero (hφ : ι ≫ φ = (single₀ C).map f ≫ ι') :
    (fromSingle₀Equiv K X ι).val ≫ φ.f 0 = f ≫ (fromSingle₀Equiv L Y ι').val := by
  simpa using congrArg (fun g ↦ HomologicalComplex.Hom.f g 0) hφ

end Naturality

end CochainComplex

namespace CategoryTheory.Functor

open CochainComplex

/-- The image under `F` of the coaugmentation `X ⟶ K⁰` of `ι : X[0] ⟶ K` lands in the
degree-zero cycles of `F(K)`. This is the side condition for the `liftCycles` maps describing the
degree-zero normalization of computations by resolutions. -/
lemma map_fromSingle₀Equiv_val_comp_d {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] (F : C ⥤ D)
    [F.PreservesZeroMorphisms] {X : C} {K : CochainComplex C ℕ} (ι : (single₀ C).obj X ⟶ K) :
    F.map (fromSingle₀Equiv K X ι).val ≫ ((F.mapHomologicalComplex _).obj K).d 0 1 = 0 := by
  dsimp
  rw [← F.map_comp, (fromSingle₀Equiv K X ι).property, F.map_zero]

end CategoryTheory.Functor
