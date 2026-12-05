/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Composition
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor

/-!
# Towers of blowups

A *tower of blowups* of a scheme `X` is a finite sequence

`Y = Xₙ ⟶ Xₙ₋₁ ⟶ ⋯ ⟶ X₁ ⟶ X₀ = X`

in which each `Xᵢ₊₁ ⟶ Xᵢ` is the blowup of `Xᵢ` along an ideal sheaf on `Xᵢ`. The centre of
each blowup lives on the scheme produced by the preceding stages, so a later centre may lie on an
earlier exceptional divisor. Such towers are the shape of the classical factorization of
birational morphisms of smooth projective surfaces into blowups at closed points, and of the
common resolution of two birational surfaces.

This file defines towers inductively, as an ordered list of centres built from the base, with
the composite projection to the base and the concatenation of towers. Over a locally Noetherian
base the projection is proper. Over a quasi-compact locally Noetherian base the whole tower is,
over `X`, a single blowup: its top is isomorphic over `X` to the blowup of `X` along one ideal
sheaf (`TauCeti.AlgebraicGeometry.BlowupTower.exists_iso_blowup`).

## Main definitions

* `TauCeti.AlgebraicGeometry.BlowupTower X n Y`: a tower of `n` blowups from `Y` down to `X`.
* `TauCeti.AlgebraicGeometry.BlowupTower.toBase`: the composite projection `Y ⟶ X`.
* `TauCeti.AlgebraicGeometry.BlowupTower.append`: perform the blowups of a second tower, built on
  the top of the first, after those of the first.

## Main results

* `TauCeti.AlgebraicGeometry.BlowupTower.toBase_append`: the projection of a concatenation is the
  composite of the projections.
* `TauCeti.AlgebraicGeometry.BlowupTower.isProper_toBase`: over a locally Noetherian base the
  projection is proper.
* `TauCeti.AlgebraicGeometry.BlowupTower.exists_iso_blowup`: over a quasi-compact locally
  Noetherian base a tower is a single blowup.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Theorem 5.5 (factorization of birational
  morphisms of surfaces into point blowups).
* The Stacks Project, [Tag 0C5R](https://stacks.math.columbia.edu/tag/0C5R) and
  [Tag 0C5S](https://stacks.math.columbia.edu/tag/0C5S).
* The inductive definition of towers, their projection and concatenation are adapted from
  [QPainleve's blowup towers](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Tower/Basic.lean)
  (Apache-2.0).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

/-- A tower of `n` blowups from the scheme `Y` down to the base `X`. Each stage blows up an
ideal sheaf on the scheme produced by the preceding stages; the first blowup is the one of `X`
itself. -/
inductive BlowupTower (X : Scheme.{u}) : ℕ → Scheme.{u} → Type (u + 1)
  /-- The empty tower on the base. -/
  | nil : BlowupTower X 0 X
  /-- Blow up the top of a tower along an ideal sheaf on it. -/
  | snoc {n : ℕ} {Y : Scheme.{u}} (T : BlowupTower X n Y) (I : Y.IdealSheafData) :
      BlowupTower X (n + 1) I.blowup

namespace BlowupTower

variable {X Y Z : Scheme.{u}} {m n : ℕ}

/-- The composite projection from the top of a tower to its base. -/
def toBase : {n : ℕ} → {Y : Scheme.{u}} → BlowupTower X n Y → (Y ⟶ X)
  | _, _, .nil => 𝟙 X
  | _, _, .snoc T I => I.blowupToBase ≫ T.toBase

@[simp]
theorem toBase_nil : (nil (X := X)).toBase = 𝟙 X := (rfl)

@[simp]
theorem toBase_snoc (T : BlowupTower X n Y) (I : Y.IdealSheafData) :
    (T.snoc I).toBase = I.blowupToBase ≫ T.toBase := (rfl)

/-- Concatenate two towers: perform the blowups of the second tower, which is built on the top of
the first, after those of the first. -/
def append (T : BlowupTower X m Y) :
    {n : ℕ} → {Z : Scheme.{u}} → BlowupTower Y n Z → BlowupTower X (m + n) Z
  | _, _, .nil => T
  | _, _, .snoc U I => (T.append U).snoc I

@[simp]
theorem append_nil (T : BlowupTower X m Y) : T.append nil = T := (rfl)

@[simp]
theorem append_snoc (T : BlowupTower X m Y) (U : BlowupTower Y n Z) (I : Z.IdealSheafData) :
    T.append (U.snoc I) = (T.append U).snoc I := (rfl)

/-- The projection of a concatenation is the composite of the two projections. -/
@[simp]
theorem toBase_append (T : BlowupTower X m Y) (U : BlowupTower Y n Z) :
    (T.append U).toBase = U.toBase ≫ T.toBase := by
  induction U with
  | nil => simp
  | snoc U I ih => simp [ih]

/-- **The projection of a tower over a locally Noetherian base is proper.** -/
theorem isProper_toBase [IsLocallyNoetherian X] (T : BlowupTower X n Y) : IsProper T.toBase := by
  induction T with
  | nil => simpa only [toBase_nil] using (inferInstance : IsProper (𝟙 X))
  | snoc T I ih =>
    have := LocallyOfFiniteType.isLocallyNoetherian T.toBase
    rw [toBase_snoc]
    infer_instance

/-- The top of a tower over a locally Noetherian base is locally Noetherian. -/
theorem isLocallyNoetherian [IsLocallyNoetherian X] (T : BlowupTower X n Y) :
    IsLocallyNoetherian Y :=
  have := T.isProper_toBase
  LocallyOfFiniteType.isLocallyNoetherian T.toBase

/-- **A tower of blowups is a single blowup.** Over a quasi-compact locally Noetherian base `X`,
the top of a tower is isomorphic over `X` to the blowup of `X` along a single ideal sheaf. -/
theorem exists_iso_blowup [CompactSpace X] [IsLocallyNoetherian X] (T : BlowupTower X n Y) :
    ∃ (K : X.IdealSheafData) (e : Y ≅ K.blowup), e.hom ≫ K.blowupToBase = T.toBase := by
  induction T with
  | nil =>
    -- Blowing up the unit ideal does nothing.
    have := (Scheme.IdealSheafData.isEffectiveCartier_top X).isIso_blowupToBase
    exact ⟨⊤, (asIso (⊤ : X.IdealSheafData).blowupToBase).symm, by simp⟩
  | @snoc n Y T I ih =>
    obtain ⟨K, e, he⟩ := ih
    -- Transport the last centre to the single blowup, then compose the two blowups.
    have hI : I = (I.comap e.inv).comap e.hom := by
      rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id]
    obtain ⟨K', e', -, -, he'⟩ := K.exists_blowup_comp (I.comap e.inv)
    refine ⟨K', Scheme.IdealSheafData.blowupIso e hI ≪≫ e', ?_⟩
    rw [Iso.trans_hom, Category.assoc, he',
      Scheme.IdealSheafData.blowupIso_hom_blowupToBase_assoc, he, toBase_snoc]

end BlowupTower

end TauCeti.AlgebraicGeometry
