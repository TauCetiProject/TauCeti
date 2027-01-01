/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.SurfaceGroup.LowGenus
public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass

/-!
# The automorphism group of the torus group is `GL₂(ℤ)`

The torus group `S⁺(1, 0)` is free abelian of rank two, with basis the handle generators `a`, `b`
(`TauCeti.SurfaceGroup.Orientable.torusEquiv`). Every group automorphism of `Fin 2 → ℤ` is
`ℤ`-linear, and `GL (Fin 2) ℤ` is the group of linear automorphisms of `Fin 2 → ℤ`
(`Matrix.GeneralLinearGroup.toLin` and `LinearMap.GeneralLinearGroup.generalLinearEquiv`). Combining
these identifications with the basis `torusEquiv` gives the classification

`TauCeti.SurfaceGroup.Orientable.torusAutGL : MulAut (Orientable 1 0) ≃* GL (Fin 2) ℤ`.

This is the `(g, n) = (1, 0)` case of the low-genus Dehn–Nielsen–Baer picture.

## Main results

* `TauCeti.SurfaceGroup.Orientable.torusAutGL`:
  `MulAut (Orientable 1 0) ≃* Matrix.GeneralLinearGroup (Fin 2) ℤ`.
-/

public section

noncomputable section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- The lattice `ℤ²` of the torus group under `torusEquiv`. -/
private abbrev TorusLattice : Type := Fin 2 → ℤ

/-- The group of group automorphisms of the multiplicative group `Multiplicative M` is
multiplicatively equivalent to the additive automorphism group of `M`. -/
private noncomputable def addAutLinearEquiv :
    Multiplicative (AddAut TorusLattice) ≃* (TorusLattice ≃ₗ[ℤ] TorusLattice) where
  toFun e :=
    let e' : AddAut TorusLattice := Multiplicative.toAdd e
    e'.toLinearEquiv (by intro c x; exact e'.toAddMonoidHom.map_zsmul c x)
  invFun e := Multiplicative.ofAdd e.toAddEquiv
  left_inv e := by
    apply Multiplicative.toAdd.injective
    ext x
    rfl
  right_inv e := by
    ext x
    rfl
  map_mul' e f := by
    ext x
    rfl

/-- `GL₂(ℤ)` is the group of linear automorphisms of `ℤ² = Fin 2 → ℤ`. -/
private noncomputable def glLinearEquiv :
    Matrix.GeneralLinearGroup (Fin 2) ℤ ≃* (TorusLattice ≃ₗ[ℤ] TorusLattice) :=
  Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ TorusLattice)

/-- Conjugation transports automorphisms along a multiplicative equivalence. -/
private noncomputable def mulAutCongr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    MulAut A ≃* MulAut B where
  toFun f := e.symm.trans (f.trans e)
  invFun f := e.trans (f.trans e.symm)
  left_inv f := by
    ext x
    simp
  right_inv f := by
    ext x
    simp
  map_mul' f g := by
    ext x
    simp [MulAut.mul_apply]

/-- **The torus automorphism group is `GL₂(ℤ)`**: conjugating by the basis
`torusEquiv : S⁺(1, 0) ≃* Multiplicative (Fin 2 → ℤ)` identifies group automorphisms with
`ℤ`-linear automorphisms, which are exactly `GL₂(ℤ)`. -/
noncomputable def torusAutGL :
    MulAut (Orientable 1 0) ≃* Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  (mulAutCongr torusEquiv).trans
    ((MulAutMultiplicative TorusLattice).trans
      (addAutLinearEquiv.trans glLinearEquiv.symm))

end Orientable

end SurfaceGroup

end TauCeti
