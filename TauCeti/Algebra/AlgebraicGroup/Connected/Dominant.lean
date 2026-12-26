/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective

/-!
# Dominant homomorphisms and the identity component

A dominant homomorphism from an affine group of finite type over a field to an integral affine group
is already dominant on the identity component. Coordinate rings reverse arrows, so a homomorphism is
dominant when its coordinate map is injective.

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.injective_comp_mkQuotient_identityComponent`: the restriction
  of a dominant homomorphism to the identity component is dominant.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k]

/-- A dominant homomorphism from an affine group to an integral group stays dominant on the identity
component, whose coordinate algebra is a localization, hence flat. -/
theorem injective_comp_mkQuotient_identityComponent
    {F : FiniteTypeCommHopfAlgCat.{u, u} k} {D : _root_.CommHopfAlgCat.{u} k} [IsDomain D]
    (p : D ⟶ F.obj) (hp : Function.Injective p.hom) :
    Function.Injective (p ≫ CommHopfAlgCat.mkQuotient F.obj
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := F))).hom := by
  let C := identityComponent F
  have hloc := isLocalization_away_identityComponent F
  have hflat : (algebraMap F C).Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat C (.powers (PrimeSpectrum.connectedComponentIdempotent (R := F)
      (Bialgebra.augmentationPoint k F))))
  let _ := (p.hom : D →+* F).toAlgebra
  let _ := ((algebraMap F C).comp (p.hom : D →+* F)).toAlgebra
  have : Module.Flat D C := by
    rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact .comp (p.faithfullyFlat_of_injective hp).flat hflat
  have : Nontrivial C :=
    (connectedSpace_identityComponent F).toNonempty.elim fun x ↦
      x.nontrivial
  have h : Module.IsTorsionFree D C := inferInstance
  -- The coordinate map of the restriction is the algebra map `D → C`.
  have hmap (d : D) : (p ≫ CommHopfAlgCat.mkQuotient F.obj
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := F))).hom d = algebraMap D C d := by
    rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, CommHopfAlgCat.mkQuotient_apply,
      Ideal.Quotient.mkₐ_eq_mk, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      Ideal.Quotient.algebraMap_eq, RingHom.coe_coe]
  rw [funext hmap]
  exact h.to_faithfulSMul.algebraMap_injective

end TauCeti.FiniteTypeCommHopfAlgCat
