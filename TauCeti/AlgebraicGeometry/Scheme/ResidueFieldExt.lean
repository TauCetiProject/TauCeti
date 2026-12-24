/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Morphisms from a reduced scheme are determined on residue fields

Two morphisms from a reduced scheme to an arbitrary scheme agree if their restrictions to the
residue field at each point agree. Equality on points puts both morphisms in the same affine
target charts, where the separatedness criterion applies.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Morphisms from a reduced scheme to an arbitrary scheme are determined by their composites
with the spectra of all its residue fields. -/
theorem ext_of_residueField {X Y : Scheme.{u}} [IsReduced X] {f g : X ⟶ Y}
    (h : ∀ x : X, X.fromSpecResidueField x ≫ f = X.fromSpecResidueField x ≫ g) : f = g := by
  have hfg (x : X) : f x = g x := by
    have hx := congrArg (fun m : Spec (X.residueField x) ⟶ Y ↦ m default) (h x)
    simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using hx
  apply Scheme.Cover.hom_ext (Y.affineCover.pullback₁ f)
  intro i
  let j := Y.affineCover.f i
  have : IsOpenImmersion j := Y.affineCover.map_prop i
  let p := pullback.fst f j
  let q := pullback.snd f j
  change p ≫ f = p ≫ g
  have hp : p ≫ f = q ≫ j := pullback.condition
  let g' := IsOpenImmersion.lift j (p ≫ g) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨q a, (congrArg (fun m : pullback f j ⟶ Y ↦ m a) hp.symm).trans (hfg (p a))⟩)
  have hg : g' ≫ j = p ≫ g := IsOpenImmersion.lift_fac j (p ≫ g) _
  rw [hp, ← hg]
  apply congrArg (· ≫ j)
  have : IsReduced (pullback f j) := isReduced_of_isOpenImmersion p
  have : IsAffine (Y.affineCover.X i) := Scheme.isAffine_affineCover Y i
  apply ext_of_fromSpecResidueField_eq q g' (terminal.from _) Set.univ dense_univ _
    (terminal.hom_ext _ _)
  intro z _
  apply (cancel_mono j).mp
  rw [Category.assoc, Category.assoc, ← hp, hg, ← Category.assoc, ← Category.assoc,
    ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField p, Category.assoc, Category.assoc,
    h (p z)]

end AlgebraicGeometry.Scheme.Hom
