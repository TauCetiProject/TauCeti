/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Splittings after tensoring with a fixed object

If a map from the tensor unit splits after tensoring on the right with `X`, so does each
tensor power of the map after tensoring just once with `X`. Consequently a tensor-nilpotent
map can admit such a splitting only on a zero object, provided tensoring preserves zero maps.
This applies to the unit of a weak ring acting on the ring itself.
-/

public section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R X : C}

/-- If `f ▷ X` splits, then adjoining any number of copies of `f` to the left of `X`
still gives a split monomorphism. -/
theorem isSplitMono_tensorPowMap_whiskerRight {f : 𝟙_ C ⟶ R} (h : IsSplitMono (f ▷ X))
    (n : ℕ) : IsSplitMono (tensorPowMap f n ▷ X) := by
  induction n with
  | zero =>
    rw [tensorPowMap_zero, id_whiskerRight]
    infer_instance
  | succ n ih =>
    let e := whiskerRightIso (tensorPowUnitIso (C := C) n) X ≪≫ λ_ X
    have hs : IsSplitMono (f ▷ (tensorPow (𝟙_ C) n ⊗ X)) := by
      have he : f ▷ (tensorPow (𝟙_ C) n ⊗ X) =
          (𝟙_ C) ◁ e.hom ≫ f ▷ X ≫ R ◁ e.inv := by
        simp only [whisker_exchange_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
          whiskerLeft_id, Category.comp_id]
      rw [he]
      infer_instance
    -- The map of tensorLeft R is definitionally left whiskering by R.
    have ht : IsSplitMono (R ◁ (tensorPowMap f n ▷ X)) :=
      inferInstanceAs (IsSplitMono ((tensorLeft R).map (tensorPowMap f n ▷ X)))
    have step : tensorPowMap f (n + 1) ▷ X =
        (α_ (𝟙_ C) (tensorPow (𝟙_ C) n) X).hom ≫ f ▷ (tensorPow (𝟙_ C) n ⊗ X) ≫
          R ◁ (tensorPowMap f n ▷ X) ≫ (α_ R (tensorPow R n) X).inv := by
      simp [tensorPowMap_succ, tensorHom_def]
    rw [step]
    infer_instance

/-- A tensor-nilpotent map from the unit cannot split after tensoring with a nonzero
object if tensoring on the right by that object preserves zero maps. -/
theorem isZero_of_tensorPowMap_eq_zero [HasZeroMorphisms C]
    [(tensorRight X).PreservesZeroMorphisms] {f : 𝟙_ C ⟶ R} (h : IsSplitMono (f ▷ X))
    {n : ℕ} (hn : tensorPowMap f n = 0) : IsZero X := by
  have := isSplitMono_tensorPowMap_whiskerRight h n
  let e := whiskerRightIso (tensorPowUnitIso (C := C) n) X ≪≫ λ_ X
  apply IsZero.of_iso _ e.symm
  apply IsZero.of_mono_eq_zero (tensorPowMap f n ▷ X)
  rw [hn]
  -- The map of tensorRight X is definitionally right whiskering by X.
  exact (tensorRight X).map_zero _ _

end TauCeti
