/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Functor.Basic

/-! # Extraction under linear monoidal embeddings

`map_left` and `map_right` transport the left and right fusion channels through
the monoidal tensorator. The theorem `map_fSymbols` preserves the complete
extracted F-symbol datum, including F and Finv, for a fixed chosen basis `φ` and
its transported basis `φ.map F` on the image family. It assumes both
`hS : IsSplitSimpleFamily R S` and
`hFS : IsSplitSimpleFamily R (fun a ↦ F.obj (S a))`. Under these hypotheses, the transported
basis extracts the same F-symbols as `φ`: `(φ.map F).fSymbols hFS = φ.fSymbols hS`.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FusionBasis
universe u v w u' v' z
variable {ι : Type u} {R : Type v} [CommSemiring R] {N : FusionRules ι}
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [MonoidalCategory D]
  {S : ι → C} (φ : FusionBasis R S N) (F : C ⥤ D)
  [F.Additive] [F.Linear R] [F.Full] [F.Faithful] [F.Monoidal]

/-- The actual left tensorator carries each original left fusion channel to its image. -/
theorem map_left (a b c d : ι) (x : N.Left a b c d) :
    (φ.map F).left a b c d x =
      Functor.LaxMonoidal.μ F (S a) (S b) ▷ F.obj (S c) ≫
        Functor.LaxMonoidal.μ F (S a ⊗ S b) (S c) ≫ F.map (φ.left a b c d x) := by
  rcases x with ⟨e, i, j⟩
  rw [left_mk, left_mk, map_basis, map_basis]
  simp only [comp_whiskerRight, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp]

/-- The actual right tensorator carries each original right fusion channel to its image. -/
theorem map_right (a b c d : ι) (y : N.Right a b c d) :
    (φ.map F).right a b c d y =
      F.obj (S a) ◁ Functor.LaxMonoidal.μ F (S b) (S c) ≫
        Functor.LaxMonoidal.μ F (S a) (S b ⊗ S c) ≫ F.map (φ.right a b c d y) := by
  rcases y with ⟨f, k, l⟩
  rw [right_mk, right_mk, map_basis, map_basis]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp]

variable [Fintype ι] [DecidableEq ι] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
  [MonoidalLinear R C] [MonoidalLinear R D]

/-- Extraction preserves the full F-symbol datum under normalized monoidal basis transport. -/
theorem map_fSymbols (hS : IsSplitSimpleFamily R S)
    (hFS : IsSplitSimpleFamily R (fun a ↦ F.obj (S a))) :
    (φ.map F).fSymbols hFS = φ.fSymbols hS := by
  symm
  apply (φ.map F).eq_fSymbols_of_left_eq hFS
  intro a b c d x
  rw [map_left, φ.left_eq_fSymbols hS, F.map_comp]
  simp only [F.map_sum, F.map_smul]
  rw [reassoc_of% (Functor.LaxMonoidal.associativity F (S a) (S b) (S c))]
  simp only [Preadditive.comp_sum, Linear.comp_smul, map_right]

end TauCeti.FusionBasis
