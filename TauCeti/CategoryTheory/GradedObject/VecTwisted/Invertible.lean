/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Biproducts
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Homogeneous
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Simple
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
import TauCeti.Data.ZMod.Two

/-!
# Invertible objects of a twisted graded category

For a group `G`, the invertible objects of `VecTwisted k G c` are exactly the graded lines
`δ_g`. Their tensor inverses are the lines `δ_{g⁻¹}`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace TauCeti.VecTwisted

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {k G : Type u} [Field k] [Group G] [DecidableEq G]
  {c : GradedObject.TwistingCocycle (Additive G) k}

/-- The tensor unit of a twisted graded category over a field is simple. -/
instance simple_tensorUnit : Simple (𝟙_ (VecTwisted k G c)) :=
  Simple.of_iso tensorUnitIsoDelta

/-- The line in degree `g⁻¹` is a right tensor inverse to the line in degree `g`. -/
def deltaTensorInvIso (g : G) : delta (c := c) g ⊗ delta g⁻¹ ≅ 𝟙_ (VecTwisted k G c) :=
  deltaTensorIso g g⁻¹ ≪≫ eqToIso (congrArg delta (mul_inv_cancel g)) ≪≫ tensorUnitIsoDelta.symm

/-- The line in degree `g⁻¹` is a left tensor inverse to the line in degree `g`. -/
def invDeltaTensorIso (g : G) : delta (c := c) g⁻¹ ⊗ delta g ≅ 𝟙_ (VecTwisted k G c) :=
  deltaTensorIso g⁻¹ g ≪≫ eqToIso (congrArg delta (inv_mul_cancel g)) ≪≫ tensorUnitIsoDelta.symm

/-- Every graded line in a group degree is invertible. -/
instance isInvertible_delta (g : G) : IsInvertible (delta (c := c) g) :=
  IsInvertible.of_tensorIso (deltaTensorInvIso g) (invDeltaTensorIso g)

/-- An object of a twisted graded category over a field is invertible exactly when it is a
graded line, in a unique degree. -/
theorem isInvertible_iff_existsUnique_nonempty_iso_delta (X : VecTwisted k G c) :
    IsInvertible X ↔ ∃! g, Nonempty (X ≅ delta g) := by
  constructor
  · intro hX
    let _ : IsInvertible X := hX
    let _ : Simple X := IsInvertible.simple X
    exact existsUnique_nonempty_iso_delta X
  · rintro ⟨g, ⟨e⟩, _⟩
    exact IsInvertible.of_iso e.symm

/-- The chosen right dual of a graded line is the inverse-degree line, and hence invertible. -/
theorem isInvertible_rightDual_delta (g : G) : IsInvertible (delta (c := c) g)ᘁ := by
  exact IsInvertible.of_iso (rightDualDeltaIso g).symm

/-- A biproduct of two graded lines is not invertible. -/
theorem not_isInvertible_biprod_delta (g h : G) :
    ¬ IsInvertible (delta (c := c) g ⊞ delta h) := by
  intro hgh
  let _ : IsInvertible (delta (c := c) g ⊞ delta h) := hgh
  let _ : Simple (delta (c := c) g ⊞ delta h) := IsInvertible.simple _
  obtain hg | hh := (indecomposable_of_simple (delta (c := c) g ⊞ delta h)).2
    (delta g) (delta h) (Iso.refl _)
  · exact Simple.not_isZero (delta (c := c) g) hg
  · exact Simple.not_isZero (delta (c := c) h) hh

section CyclicTwo

local notation "σ" => Multiplicative.ofAdd (1 : ZMod 2)

variable {k₀ : Type} [Field k₀]
  {c₂ : GradedObject.TwistingCocycle (Additive (Multiplicative (ZMod 2))) k₀}

/-- For the cyclic group of order two, the nontrivial graded line is its own tensor inverse. -/
def cyclicTwoDeltaSelfTensorIso :
    delta (c := c₂) σ ⊗ delta σ ≅ 𝟙_ (VecTwisted k₀ (Multiplicative (ZMod 2)) c₂) :=
  deltaTensorIso σ σ ≪≫ eqToIso (congrArg delta ofAdd_one_mul_ofAdd_one) ≪≫
    tensorUnitIsoDelta.symm

end CyclicTwo

end TauCeti.VecTwisted
