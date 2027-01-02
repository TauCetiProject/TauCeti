/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Composition
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.CategoryTheory.Comma.Over.OverClass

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
* `TauCeti.AlgebraicGeometry.BlowupTower.rebase`: transport a tower along a base isomorphism to
  concatenate towers whose intermediate schemes are isomorphic.

## Main results

* `TauCeti.AlgebraicGeometry.BlowupTower.toBase_append`: the projection of a concatenation is the
  composite of the projections.
* `TauCeti.AlgebraicGeometry.BlowupTower.isProper_toBase`: over a locally Noetherian base the
  projection is proper.
* `TauCeti.AlgebraicGeometry.BlowupTower.isEffectiveCartier_comap_toBase`: the total transform of
  an effective Cartier divisor along a tower is an effective Cartier divisor.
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

/-- The ideal of the iterated strict transform of a closed subscheme along a blowup tower. -/
noncomputable def strictTransformIdeal :
    {n : ℕ} → {Y : Scheme.{u}} → BlowupTower X n Y → X.IdealSheafData → Y.IdealSheafData
  | _, _, .nil, H => H
  | _, _, .snoc T P, H => (P.blowupMap (T.strictTransformIdeal H).subschemeι).ker

/-- At the bottom of a blowup tower the strict-transform ideal is the original ideal. -/
@[simp] theorem strictTransformIdeal_nil (H : X.IdealSheafData) :
    (nil (X := X)).strictTransformIdeal H = H := (rfl)

/-- At the next stage the strict-transform ideal is the kernel of the induced blowup map. -/
@[simp] theorem strictTransformIdeal_snoc (T : BlowupTower X n Y) (P : Y.IdealSheafData)
    (H : X.IdealSheafData) :
    (T.snoc P).strictTransformIdeal H = (P.blowupMap (T.strictTransformIdeal H).subschemeι).ker :=
  (rfl)

/-- The composite projection from the top of a tower to its base. -/
def toBase : {n : ℕ} → {Y : Scheme.{u}} → BlowupTower X n Y → (Y ⟶ X)
  | _, _, .nil => 𝟙 X
  | _, _, .snoc T I => I.blowupToBase ≫ T.toBase

@[simp]
theorem toBase_nil : (nil (X := X)).toBase = 𝟙 X := (rfl)

@[simp]
theorem toBase_snoc (T : BlowupTower X n Y) (I : Y.IdealSheafData) :
    (T.snoc I).toBase = I.blowupToBase ≫ T.toBase := (rfl)

/-- If a tower and its extension respect the base, the final blowup does too. -/
theorem isOver_blowupToBase_snoc {S : Scheme.{u}} [X.Over S] [Y.Over S]
    (T : BlowupTower X n Y) (I : Y.IdealSheafData) [I.blowup.Over S] [T.toBase.IsOver S]
    (h : (T.snoc I).toBase.IsOver S) : I.blowupToBase.IsOver S :=
  ⟨by rw [← h.comp_over, toBase_snoc, Category.assoc, HomIsOver.comp_over (f := T.toBase)]⟩

/-- Induction on towers over a fixed base. In the step, the intermediate scheme has the
structure map induced by the preceding tower, and the blowup projection respects the base. -/
@[elab_as_elim]
theorem induction_on_over {S : Scheme.{u}} [hX : X.Over S]
    {motive : ∀ {n : ℕ} {Y : Scheme.{u}} (T : BlowupTower X n Y)
      [Y.Over S] [T.toBase.IsOver S], Prop}
    (T : BlowupTower X n Y) [hY : Y.Over S] [h : T.toBase.IsOver S]
    (nil : haveI : (BlowupTower.nil (X := X)).toBase.IsOver S := ⟨by simp⟩
           motive BlowupTower.nil)
    (snoc : ∀ {m : ℕ} {Z : Scheme.{u}} (U : BlowupTower X m Z) (I : Z.IdealSheafData)
      [I.blowup.Over S] [(U.snoc I).toBase.IsOver S],
      let _ : Z.Over S := ⟨U.toBase ≫ X ↘ S⟩
      have _ : U.toBase.IsOver S := ⟨rfl⟩
      I.blowupToBase.IsOver S → motive U → motive (U.snoc I)) :
    motive T := by
  revert hY h
  induction T with
  | nil =>
    intro hY h
    have hOver : hX = hY := OverClass.ext (by simpa [toBase_nil] using h.comp_over)
    subst hOver
    exact nil
  | snoc U I ih =>
    intro _ h
    let : _ := (⟨U.toBase ≫ X ↘ S⟩ : Scheme.Over _ S)
    have : U.toBase.IsOver S := ⟨rfl⟩
    exact snoc U I (U.isOver_blowupToBase_snoc I h) ih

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

private theorem cast_snoc {n' : ℕ} (h : n = n') (T : BlowupTower X n Y) (I : Y.IdealSheafData) :
    (congrArg (· + 1) h ▸ T.snoc I : BlowupTower X (n' + 1) I.blowup) =
      (h ▸ T : BlowupTower X n' Y).snoc I := by
  cases h
  rfl

/-- Prepending the empty tower preserves the tower, after identifying the lengths. -/
@[simp]
theorem nil_append (T : BlowupTower X n Y) :
    (Nat.zero_add n ▸ (nil (X := X)).append T : BlowupTower X n Y) = T := by
  induction T with
  | nil => rfl
  | snoc T I ih => rw [append_snoc, cast_snoc (Nat.zero_add _), ih]

/-- Concatenation is associative after identifying the lengths. -/
theorem append_assoc {W : Scheme.{u}} {p : ℕ} (T : BlowupTower X m Y) (U : BlowupTower Y n Z)
    (V : BlowupTower Z p W) :
    (Nat.add_assoc m n p ▸ (T.append U).append V : BlowupTower X (m + (n + p)) W) =
      T.append (U.append V) := by
  induction V with
  | nil => rfl
  | @snoc p W V I ih => rw [append_snoc, cast_snoc (Nat.add_assoc m n p), ih, append_snoc,
      append_snoc]

/-- The strict transform along a concatenation is the strict transform along the first tower
followed by the strict transform along the second. -/
@[simp]
theorem strictTransformIdeal_append (T : BlowupTower X m Y) (U : BlowupTower Y n Z)
    (H : X.IdealSheafData) :
    (T.append U).strictTransformIdeal H = U.strictTransformIdeal (T.strictTransformIdeal H) := by
  induction U with
  | nil => rw [append_nil, strictTransformIdeal_nil]
  | snoc U I ih => rw [append_snoc, strictTransformIdeal_snoc, strictTransformIdeal_snoc, ih]

/-- The projection of a concatenation is the composite of the two projections. -/
@[simp]
theorem toBase_append (T : BlowupTower X m Y) (U : BlowupTower Y n Z) :
    (T.append U).toBase = U.toBase ≫ T.toBase := by
  induction U with
  | nil => simp
  | snoc U I ih => simp [ih]

/-- **Total transforms of effective Cartier divisors along a tower.** The inverse image of an
effective Cartier divisor under the projection of a tower of blowups is an effective Cartier
divisor. -/
theorem isEffectiveCartier_comap_toBase (T : BlowupTower X n Y) {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) : (D.comap T.toBase).IsEffectiveCartier := by
  induction T with
  | nil => simpa only [toBase_nil, Scheme.IdealSheafData.comap_id] using hD
  | snoc T I ih =>
    rw [toBase_snoc, Scheme.IdealSheafData.comap_comp]
    exact ih.comap_blowupToBase I

section Rebase

variable {X' : Scheme.{u}} (e : X' ≅ X)

/-- Transport a tower along an isomorphism to its base, pulling back its centres in order.
The result includes the induced isomorphism from the new top to the original top. -/
def rebase : {n : ℕ} → {Y : Scheme.{u}} → BlowupTower X n Y →
    Σ Y' : Scheme.{u}, BlowupTower X' n Y' × (Y' ≅ Y)
  | _, _, .nil => ⟨X', .nil, e⟩
  | _, _, .snoc T I =>
    let new := rebase T
    ⟨_, new.2.1.snoc (I.comap new.2.2.hom), Scheme.IdealSheafData.blowupIso new.2.2 rfl⟩

/-- Transporting the empty tower gives the empty tower and the original base isomorphism. -/
@[simp]
theorem rebase_nil : (nil (X := X)).rebase e = ⟨X', .nil, e⟩ := (rfl)

/-- Transporting one more blowup pulls back its centre along the isomorphism of current tops. -/
@[simp]
theorem rebase_snoc (T : BlowupTower X n Y) (I : Y.IdealSheafData) :
    (T.snoc I).rebase e =
      ⟨_, (T.rebase e).2.1.snoc (I.comap (T.rebase e).2.2.hom),
        Scheme.IdealSheafData.blowupIso (T.rebase e).2.2 rfl⟩ := (rfl)

/-- The isomorphism on the tops of the towers commutes with the projections over `e`. -/
@[reassoc]
theorem rebase_toBase (T : BlowupTower X n Y) :
    (T.rebase e).2.2.hom ≫ T.toBase = (T.rebase e).2.1.toBase ≫ e.hom := by
  induction T with
  | nil =>
    dsimp only [rebase]
    simp
  | snoc T I ih =>
    dsimp only [rebase]
    simp only [toBase_snoc, Category.assoc,
      Scheme.IdealSheafData.blowupIso_hom_blowupToBase_assoc, ih]

end Rebase

/-- **The projection of a tower over a locally Noetherian base is proper.** -/
instance isProper_toBase [IsLocallyNoetherian X] (T : BlowupTower X n Y) : IsProper T.toBase := by
  induction T with
  | nil => simpa only [toBase_nil] using (inferInstance : IsProper (𝟙 X))
  | snoc T I ih =>
    have := LocallyOfFiniteType.isLocallyNoetherian T.toBase
    rw [toBase_snoc]
    infer_instance

/-- The top of a tower over a locally Noetherian base is locally Noetherian. -/
theorem isLocallyNoetherian [IsLocallyNoetherian X] (T : BlowupTower X n Y) :
    IsLocallyNoetherian Y :=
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
