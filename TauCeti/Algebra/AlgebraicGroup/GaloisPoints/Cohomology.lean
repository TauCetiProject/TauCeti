/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

/-!
# Cohomology of Galois points

`BialgEquiv.subsingleton_nonabelianH1_galoisPoints` transports triviality of continuous
nonabelian first cohomology along an equivalence of Hopf algebras over a commutative semiring.
-/

public section

open TauCeti

variable {k L : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [TopologicalSpace (L ≃ₐ[k] L)]

/-- If the Galois points of `B` have trivial first cohomology, then so do those of any
bialgebra-equivalent Hopf algebra `A`. -/
theorem BialgEquiv.subsingleton_nonabelianH1_galoisPoints {A B : Type*} [Semiring A]
    [_root_.HopfAlgebra k A] [Semiring B] [_root_.HopfAlgebra k B] (e : A ≃ₐc[k] B)
    [Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k B L))] :
    Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k A L)) :=
  (NonabelianH1.map_leftInverse (ψ := .id _) (ψ' := .id _)
    (φ := GaloisPoints.map L e.symm.toBialgHom)
    (φ' := GaloisPoints.map L e.toBialgHom)
    (fun σ x ↦ GaloisPoints.map_smul _ σ x)
    (fun σ x ↦ GaloisPoints.map_smul _ σ x)
    (fun _ ↦ rfl) fun x ↦ by ext; simp).injective.subsingleton
