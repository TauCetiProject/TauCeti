/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Over
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-!
# Scalar towers of rings of sections

A morphism of schemes `f : X ⟶ Y` makes `Γ(X, U)` an algebra over `Γ(Y, V)` whenever
`U ≤ f ⁻¹ᵁ V`, through `f.appLE V U`. This file records that for two composable morphisms these
algebra structures form a scalar tower.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isScalarTower_appLE`: for `f : X ⟶ Y` and `g : Y ⟶ Z`, the
  algebra structures given by `g.appLE`, `f.appLE` and `(f ≫ g).appLE` form a scalar tower.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- **Sections along composable morphisms form a scalar tower.** For `f : X ⟶ Y` and `g : Y ⟶ Z`
and opens `U ≤ f⁻¹ V` and `V ≤ g⁻¹ W`, the algebra structure of `Γ(X, U)` over `Γ(Z, W)` given by
`f ≫ g` is compatible with the algebra structures given by `f` and `g`. -/
theorem isScalarTower_appLE {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {W : Z.Opens}
    {V : Y.Opens} {U : X.Opens} (hVW : V ≤ g ⁻¹ᵁ W) (hUV : U ≤ f ⁻¹ᵁ V) :
    letI := (g.appLE W V hVW).hom.toAlgebra
    letI := (f.appLE V U hUV).hom.toAlgebra
    letI := ((f ≫ g).appLE W U (hUV.trans (f.preimage_mono hVW))).hom.toAlgebra
    IsScalarTower Γ(Z, W) Γ(Y, V) Γ(X, U) := by
  let := (g.appLE W V hVW).hom.toAlgebra
  let := (f.appLE V U hUV).hom.toAlgebra
  let := ((f ≫ g).appLE W U (hUV.trans (f.preimage_mono hVW))).hom.toAlgebra
  refine .of_algebraMap_eq fun r ↦ ?_
  rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
    ← CommRingCat.comp_apply, appLE_comp_appLE]

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

open Opposite

/-- Restriction to a basic open is compatible with the base algebra structures on sections. -/
theorem isScalarTower_basicOpen {k : Type u} [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {U : X.Opens} (a : Γ(X, U)) :
    let V := X.basicOpen a
    letI := X.algebraOfOver k U
    letI := X.algebraOfOver k V
    letI := (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom.toAlgebra
    IsScalarTower k Γ(X, U) Γ(X, V) := by
  let V := X.basicOpen a
  let ρ := X.presheaf.map (homOfLE (X.basicOpen_le a)).op
  let : Algebra k Γ(X, U) := X.algebraOfOver k U
  let : Algebra k Γ(X, V) := X.algebraOfOver k V
  let : Algebra Γ(X, U) Γ(X, V) := ρ.hom.toAlgebra
  refine .of_algebraMap_eq fun r ↦ ?_
  have h := (X.baseRingToStructurePresheaf k).naturality (homOfLE (X.basicOpen_le a)).op
  -- Express the algebra maps by the components of the structure presheaf morphism.
  change ((X.baseRingToStructurePresheaf k).app (op V)) r =
    ρ (((X.baseRingToStructurePresheaf k).app (op U)) r)
  simpa [Functor.const_obj_map, ρ, V] using congrArg (fun f ↦ f r) h

end AlgebraicGeometry.Scheme
