/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.CoeffTwist

/-!
# Bases and characteristic polynomials of twisted representations

Let `σ` be a ring automorphism of a commutative ring `A` and `V` an `A`-module. A basis `b` of `V`
is also a basis of the `σ`-twist `V^σ` (`TauCeti.CoeffTwist.basis`), and in it the coordinates of
a vector are the `σ`-images of its coordinates in `b`. So the matrix of the twist of an
endomorphism is the matrix of the endomorphism with `σ` applied to every entry, and for a
representation `ρ` the characteristic polynomial of `ρ^σ(g)` is that of `ρ(g)` with `σ` applied to
its coefficients (`Representation.charpoly_coeffTwist_apply`). Over a field, the twist keeps
semisimplicity (`Representation.isSemisimpleRepresentation_coeffTwist_iff`).

## Main definitions

* `TauCeti.CoeffTwist.basis σ b`: the basis `b` of `V`, as a basis of `V^σ`.

## Main results

* `TauCeti.CoeffTwist.basis_repr_of`: the coordinates of a vector in `CoeffTwist.basis σ b` are the
  `σ`-images of its coordinates in `b`.
* `Representation.toMatrix_coeffTwist_apply`: the matrix of `ρ^σ(g)` is that of `ρ(g)` with `σ`
  applied to every entry.
* `Representation.charpoly_coeffTwist_apply`: the characteristic polynomial of `ρ^σ(g)` is that of
  `ρ(g)` with `σ` applied to its coefficients.
* `Representation.isSemisimpleRepresentation_coeffTwist_iff`: over a field, `ρ^σ` is semisimple
  exactly when `ρ` is.
-/

public section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

open Module Polynomial

namespace TauCeti

namespace CoeffTwist

variable {A V ι : Type*} [CommRing A] [AddCommGroup V] [Module A V] (σ : A ≃+* A)

/-- A basis `b` of `V` is a basis of the `σ`-twist of `V`: the coordinates of a vector of the
twist are the `σ`-images of its coordinates in `b`. -/
noncomputable def basis (b : Basis ι A V) : Basis ι A (CoeffTwist σ V) :=
  Basis.ofRepr
    { toFun x := (b.repr ((of σ V).symm x)).mapRange σ (map_zero σ)
      invFun c := of σ V (b.repr.symm (c.mapRange σ.symm (map_zero σ.symm)))
      map_add' x y := by
        ext i
        simp
      map_smul' a x := by
        induction x using CoeffTwist.induction
        ext i
        simp
      left_inv x := by
        induction x using CoeffTwist.induction
        have h (c : ι →₀ A) :
            (c.mapRange σ (map_zero σ)).mapRange σ.symm (map_zero σ.symm) = c := by
          ext
          simp
        simp [h]
      right_inv c := by
        ext i
        simp }

variable {σ}

/-- The coordinates of a vector in `CoeffTwist.basis σ b` are the `σ`-images of its coordinates in
`b`. -/
@[simp]
theorem basis_repr_of (b : Basis ι A V) (v : V) (i : ι) :
    (basis σ b).repr (of σ V v) i = σ (b.repr v i) := by
  simp [basis]

/-- The vectors of `CoeffTwist.basis σ b` are those of `b`. -/
@[simp]
theorem basis_apply (b : Basis ι A V) (i : ι) : basis σ b i = of σ V (b i) := by
  classical
  rw [Basis.apply_eq_iff]
  ext j
  simp only [basis_repr_of, Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

/-- The twist of a finite module is finite. -/
instance instModuleFinite [Module.Finite A V] : Module.Finite A (CoeffTwist σ V) :=
  Module.Finite.of_surjective (ofSemilinearEquiv σ V).toLinearMap
    (ofSemilinearEquiv σ V).surjective

/-- The twist of a free module is free. -/
instance instModuleFree [Module.Free A V] : Module.Free A (CoeffTwist σ V) :=
  Module.Free.of_basis (basis σ (Module.Free.chooseBasis A V))

end CoeffTwist

end TauCeti

namespace Representation

open TauCeti

variable {A G V ι : Type*} [CommRing A] [Monoid G] [AddCommGroup V] [Module A V]
  {σ : A ≃+* A} {ρ : Representation A G V}

/-- **The matrix of a twisted operator.** In the basis `CoeffTwist.basis σ b`, the matrix of
`ρ^σ(g)` is the matrix of `ρ(g)` in `b` with `σ` applied to every entry. -/
theorem toMatrix_coeffTwist_apply [Fintype ι] [DecidableEq ι] (b : Basis ι A V) (g : G) :
    LinearMap.toMatrix (CoeffTwist.basis σ b) (CoeffTwist.basis σ b) (ρ.coeffTwist σ g) =
      (LinearMap.toMatrix b b (ρ g)).map (σ : A →+* A) := by
  ext i j
  simp [LinearMap.toMatrix_apply]

/-- **The characteristic polynomial of a twisted operator**: that of `ρ(g)` with `σ` applied to its
coefficients. -/
theorem charpoly_coeffTwist_apply [Module.Free A V] [Module.Finite A V] (g : G) :
    (ρ.coeffTwist σ g).charpoly = (ρ g).charpoly.map (σ : A →+* A) := by
  classical
  let b := Module.Free.chooseBasis A V
  rw [← LinearMap.charpoly_toMatrix (ρ.coeffTwist σ g) (CoeffTwist.basis σ b),
    toMatrix_coeffTwist_apply, Matrix.charpoly_map, LinearMap.charpoly_toMatrix]

/-- **Twisting preserves semisimplicity**, in both directions, over a field. -/
theorem isSemisimpleRepresentation_coeffTwist_iff {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] {σ : k ≃+* k} {ρ : Representation k G V} :
    IsSemisimpleRepresentation (ρ.coeffTwist σ) ↔ IsSemisimpleRepresentation ρ :=
  (subrepresentationCoeffTwistOrderIso σ ρ).complementedLattice_iff.symm

end Representation
