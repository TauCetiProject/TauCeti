/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Torsor.Defs
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.EquivariantHom

/-!
# Equivariant morphisms of Hopf torsors

A morphism of fpqc torsors over a change of base is equivariant along a homomorphism of
affine group schemes. This is `CategoryTheory.Over.EquivariantHom` for the map of spectra of
a morphism of Hopf algebras, and composition follows the composite of Hopf algebra maps.
For a fixed group and base, the category of torsors already has its own morphisms.
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Opposite

namespace TauCeti.GroupScheme.HopfTorsor

variable {R : Type u} [CommRing R] {A B C : Type u} [CommRing A] [HopfAlgebra R A] [CommRing B]
  [HopfAlgebra R B] [CommRing C] [HopfAlgebra R C] {S X Y : Scheme.{u}} {s : S ⟶ Spec (.of R)}
  {x : X ⟶ Spec (.of R)} {y : Y ⟶ Spec (.of R)}

/-- A morphism `Q ⟶ P` of torsors over `f : X ⟶ S`, equivariant along the homomorphism
`Spec B ⟶ Spec A` given by `π : A ⟶ B`. Here `f` is a morphism over `Spec R`. -/
abbrev Hom (Q : HopfTorsor B x) (P : HopfTorsor A s) (π : A →ₐc[R] B) (f : X ⟶ S) : Type u :=
  Over.EquivariantHom x s Q.obj.X P.obj.X ((hopfSpec (.of R)).map (CommHopfAlgCat.ofHom π).op) f

namespace Hom

variable {P : HopfTorsor A s} {Q : HopfTorsor B x} {O : HopfTorsor C y} {π : A →ₐc[R] B}
  {ρ : B →ₐc[R] C} {f : X ⟶ S} {g : Y ⟶ X}

/-- The composite of morphisms of torsors equivariant along `Spec ρ` and `Spec π` is equivariant
along the spectrum of `ρ.comp π`. -/
def comp (ψ : Hom O Q ρ g) (φ : Hom Q P π f) : Hom O P (ρ.comp π) (g ≫ f) where
  base := (Over.EquivariantHom.comp ψ φ).base
  hom := (Over.EquivariantHom.comp ψ φ).hom
  isEquivariantAlong := by
    have h : (hopfSpec (.of R)).map (CommHopfAlgCat.ofHom (ρ.comp π)).op =
        (hopfSpec (.of R)).map (CommHopfAlgCat.ofHom ρ).op ≫
          (hopfSpec (.of R)).map (CommHopfAlgCat.ofHom π).op := by
      rw [CommHopfAlgCat.ofHom_comp, op_comp, Functor.map_comp]
    rw [h]
    exact (Over.EquivariantHom.comp ψ φ).isEquivariantAlong

/-- Composition acts by composition on total spaces. -/
@[simp]
theorem comp_map (ψ : Hom O Q ρ g) (φ : Hom Q P π f) : (ψ.comp φ).map = ψ.map ≫ φ.map := by
  rw [comp]
  -- The composite has the same field `hom` as the general one.
  exact Over.EquivariantHom.comp_map ψ φ

end Hom

end TauCeti.GroupScheme.HopfTorsor
