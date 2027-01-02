/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.Geometry.Hodge.WeightOne.Lattice.Morphism
public import TauCeti.Geometry.Hodge.WeightOne.RiemannForm.Basic

/-!
# The groupoid of principally polarized lattices with complex structure

A *principally polarized lattice* is a finite free `ℤ`-module `Λ` with a complex structure `J` on
`ℝ ⊗[ℤ] Λ` and a Riemann form `E : Λ × Λ → ℤ` for `J` which is perfect, that is, which identifies
`Λ` with its dual. An isomorphism of principally polarized lattices is an isometry of lattices whose
real extension is complex linear. The complex torus `(ℝ ⊗[ℤ] Λ) / Λ` with the polarization `E` is a
principally polarized abelian variety, and over `ℂ` every principally polarized abelian variety
arises in this way from its first homology.

## Main definitions

* `TauCeti.PrincipallyPolarizedLattice`: principally polarized lattices.
* `TauCeti.PrincipallyPolarizedLattice.Hom`: their isomorphisms, the morphisms of a groupoid.
* `TauCeti.PrincipallyPolarizedLattice.isoMk`: the isomorphism given by a complex linear isometry.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §2.1, §4.1 and §8.1.
* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §4.3.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace TauCeti

/-- A *principally polarized lattice*: a finite free `ℤ`-module with a complex structure on its
realification and a perfect Riemann form. -/
structure PrincipallyPolarizedLattice where
  /-- The underlying lattice. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [free : Module.Free ℤ carrier]
  [finite : Module.Finite ℤ carrier]
  /-- The complex structure on the realification of the lattice. -/
  complexStructure : AlmostComplexStructure (Hodge.Realification carrier)
  /-- The polarization. -/
  form : LinearMap.BilinForm ℤ carrier
  /-- The polarization is a Riemann form. -/
  isRiemannForm : complexStructure.IsRiemannForm form
  /-- The polarization is principal. -/
  [isPerfPair : form.IsPerfPair]

namespace PrincipallyPolarizedLattice

attribute [instance] addCommGroup free finite isPerfPair

instance : CoeSort PrincipallyPolarizedLattice.{u} (Type u) := ⟨carrier⟩

/-- An *isomorphism* of principally polarized lattices: an isometry whose real extension is complex
linear. -/
@[ext]
structure Hom (V W : PrincipallyPolarizedLattice.{u}) where
  /-- The underlying linear equivalence. -/
  toLinearEquiv : V ≃ₗ[ℤ] W
  /-- An isomorphism preserves the polarizations. -/
  form_map (x y : V) : W.form (toLinearEquiv x) (toLinearEquiv y) = V.form x y
  /-- An isomorphism is complex linear. -/
  isComplexLinearMap : IsComplexLinearMap V.complexStructure W.complexStructure
    (toLinearEquiv.toLinearMap.baseChange ℝ)

attribute [simp] Hom.form_map

/-- Principally polarized lattices and their isomorphisms form a groupoid. -/
@[simps! comp_toLinearEquiv id_toLinearEquiv]
instance : Groupoid PrincipallyPolarizedLattice.{u} where
  Hom := Hom
  id V := ⟨.refl ℤ V, fun _ _ ↦ rfl, by simp⟩
  comp f g := ⟨f.toLinearEquiv.trans g.toLinearEquiv, fun x y ↦ by simp, by
    rw [LinearEquiv.coe_trans]
    exact AlmostComplexStructure.isComplexLinearMap_baseChange_comp g.isComplexLinearMap
      f.isComplexLinearMap⟩
  inv f := ⟨f.toLinearEquiv.symm, fun x y ↦ by simp [← f.form_map],
    AlmostComplexStructure.isComplexLinearMap_baseChange_symm f.isComplexLinearMap⟩

/-- An isomorphism is determined by its underlying linear equivalence. -/
@[ext]
theorem hom_ext {V W : PrincipallyPolarizedLattice.{u}} {f g : V ⟶ W}
    (h : f.toLinearEquiv = g.toLinearEquiv) : f = g :=
  Hom.ext h

/-- The inverse direction of an isomorphism is given by the inverse linear equivalence. -/
@[simp]
theorem iso_inv_toLinearEquiv {V W : PrincipallyPolarizedLattice.{u}} (e : V ≅ W) :
    e.inv.toLinearEquiv = e.hom.toLinearEquiv.symm := by
  ext y
  rw [LinearEquiv.eq_symm_apply, ← LinearEquiv.trans_apply, ← comp_toLinearEquiv,
    e.inv_hom_id, id_toLinearEquiv, LinearEquiv.refl_apply]

/-- The inverse of an isomorphism is given by the inverse linear equivalence. -/
@[simp]
theorem inv_toLinearEquiv {V W : PrincipallyPolarizedLattice.{u}} (f : V ⟶ W) :
    (inv f).toLinearEquiv = f.toLinearEquiv.symm := by
  rw [← asIso_inv, iso_inv_toLinearEquiv, asIso_hom]

/-- The isomorphism of principally polarized lattices given by an isometry whose real extension is
complex linear. -/
def isoMk {V W : PrincipallyPolarizedLattice.{u}} (e : V ≃ₗ[ℤ] W)
    (h : ∀ x y, W.form (e x) (e y) = V.form x y)
    (hJ : IsComplexLinearMap V.complexStructure W.complexStructure (e.toLinearMap.baseChange ℝ)) :
    V ≅ W :=
  (Groupoid.isoEquivHom V W).symm ⟨e, h, hJ⟩

@[simp]
theorem isoMk_hom_toLinearEquiv {V W : PrincipallyPolarizedLattice.{u}} (e : V ≃ₗ[ℤ] W)
    (h : ∀ x y, W.form (e x) (e y) = V.form x y)
    (hJ : IsComplexLinearMap V.complexStructure W.complexStructure (e.toLinearMap.baseChange ℝ)) :
    (isoMk e h hJ).hom.toLinearEquiv = e :=
  (rfl)

end PrincipallyPolarizedLattice

end TauCeti
