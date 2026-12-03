/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Equivalence
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map

/-!
# Differentials of affine group schemes

The coordinate Hopf algebra gives `AffineGroupSchemeCat.LieAt` as derivations at the
counit and `AffineGroupSchemeCat.differential` by precomposition.
-/

public section

open CategoryTheory Opposite

namespace TauCeti

universe u v
variable {R : Type u} [CommRing R]

local notation "S" => CommRingCat.of R
local notation "E" => commHopfAlgCatOpEquivAffineGroupSchemeCat S
local notation "Coord" => CategoryTheory.Equivalence.inverse E

namespace AffineGroupSchemeCat

/-- The Lie algebra of an affine group scheme, realized as derivations at the counit
of its coordinate Hopf algebra with coefficients in the base algebra `B`. -/
abbrev LieAt (G : AffineGroupSchemeCat S) (B : Type v) [CommRing B] [Algebra R B] :=
  Derivation R ((Coord).obj G).unop (Bialgebra.CounitAlgebra R ((Coord).obj G).unop B)

/-- The differential at the identity of a homomorphism of affine group schemes. -/
noncomputable def differential {G H : AffineGroupSchemeCat S} (f : G ⟶ H)
    (B : Type v) [CommRing B] [Algebra R B] : G.LieAt B →ₗ⁅B⁆ H.LieAt B :=
  derivationCompLieHom ((Coord).map f).unop.hom

/-- `differential` acts by precomposition with the coordinate Hopf algebra map. -/
@[simp] theorem differential_apply {G H : AffineGroupSchemeCat S} (f : G ⟶ H)
    {B : Type v} [CommRing B] [Algebra R B] (d : G.LieAt B) :
    differential f B d = derivationCompLieHom ((Coord).map f).unop.hom d := by rfl

/-- The differential of the identity is the identity Lie homomorphism. -/
@[simp] theorem differential_id (G : AffineGroupSchemeCat S)
    (B : Type v) [CommRing B] [Algebra R B] :
    differential (𝟙 G) B = LieHom.id := by
  ext d : 1
  rw [differential_apply, CategoryTheory.Functor.map_id, unop_id]
  exact congrArg (fun h : G.LieAt B →ₗ⁅B⁆ G.LieAt B ↦ h d) derivationCompLieHom_id

/-- Differentiation preserves composition. -/
@[simp] theorem differential_comp {G H K : AffineGroupSchemeCat S} (f : G ⟶ H) (g : H ⟶ K)
    (B : Type v) [CommRing B] [Algebra R B] :
    differential (f ≫ g) B = (differential g B).comp (differential f B) := by
  ext d : 1
  simp only [differential_apply, LieHom.comp_apply, Functor.map_comp, unop_comp,
    CommHopfAlgCat.hom_comp, derivationCompLieHom_comp]

end AffineGroupSchemeCat

end TauCeti
