/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.RestrictScalars
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import Mathlib.Algebra.Ring.Hom.InjSurj
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis
import TauCeti.Algebra.Coalgebra.Comodule.StableLattice

/-!
# Weight bases of stable lattices

Let `R` be a principal ideal domain with fraction field `F`, let `G = Spec C` be a flat affine group
scheme over `R`, and let `D(X) → G` be a homomorphism from a diagonalizable group, given by
`π : C → R[X]`. A finite-dimensional representation `V` of the generic fibre of `G` has a full
`R`-lattice that is a representation of `G`. This file proves that the lattice has an `R`-basis of
weight vectors for `D(X)`. It is also an `F`-basis of `V`, by
`Module.Basis.extendOfIsFullLattice`, and consists of weight vectors of `V` of the same weights, by
`TauCeti.DiagonalizableGroup.weightSpace_restrictScalars`.

So the matrices of the points of `G` in `V` can be computed in a basis which is adapted both to the
integral structure and to the weights.

## Main results

* `TauCeti.DiagonalizableGroup.exists_isFullLattice_basis_mem_weightSpace`: the existence of stable
  lattices with a basis of weight vectors.

## References

* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §1.5 and §3.4, for stable lattices in representations of split reductive groups
  and their weights.
-/

public section

open scoped TensorProduct
open Module

namespace TauCeti.DiagonalizableGroup

variable {R F C X : Type*} {V : Type*} [CommRing R] [IsPrincipalIdealRing R]
  [Field F] [Algebra R F] [IsFractionRing R F] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Flat R C] [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower R F V]
  [Comodule F (F ⊗[R] C) V] [Module.Finite F V]

variable (V) in
/-- **Stable lattices with a basis of weight vectors.** Let `C` be a flat coalgebra over a principal
ideal domain `R` with fraction field `F`, and let `π : C → R[X]` be a morphism of coalgebras. Every
finite-dimensional comodule `V` over `F ⊗[R] C` has a full `R`-lattice that is a `C`-comodule and
has an `R`-basis of weight vectors. For instance, `C` is the coordinate ring of a flat affine group
scheme `G` over `R`, `V` is a representation of its generic fibre, and `π` is given by a
homomorphism `D(X) → G`. -/
theorem exists_isFullLattice_basis_mem_weightSpace (π : C →ₗc[R] MonoidAlgebra R X) :
    letI := Comodule.restrictScalars (R := R) (A := F) (C := C) (M := V)
    ∃ (L : Subcomodule R C V) (_ : L.toSubmodule.IsFullLattice F) (n : ℕ)
      (b : Basis (Fin n) R L) (wt : Fin n → X), ∀ i, b i ∈ weightSpace L π (wt i) := by
  let := Comodule.restrictScalars (R := R) (A := F) (C := C) (M := V)
  have : IsDomain R := (IsFractionRing.injective R F).isDomain _
  obtain ⟨L, -, hL⟩ := Subcomodule.exists_le_isFullLattice (O := R) (C := C) (V := V) F
    Submodule.fg_bot
  have : Module.Finite R L :=
    (Module.Finite.equiv_iff L.toSubmoduleEquiv).mpr (Module.Finite.iff_fg.mpr hL.fg)
  have : Module.IsTorsionFree R V := .trans_faithfulSMul R F V
  have : Module.IsTorsionFree R L :=
    L.toSubmoduleEquiv.injective.moduleIsTorsionFree _ (map_smul L.toSubmoduleEquiv)
  obtain ⟨ι, _, b, wt, hb⟩ := exists_basis_mem_weightSpace L π
  exact ⟨L, hL, _, b.reindex (Fintype.equivFin ι), wt ∘ (Fintype.equivFin ι).symm,
    fun i ↦ by simpa using hb _⟩

end TauCeti.DiagonalizableGroup
