/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.BaseChange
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
`Module.Basis.extendOfIsFullLattice`, and consists of weight vectors of `V` of the same weights.

So the matrices of the points of `G` in `V` can be computed in a basis which is adapted both to the
integral structure and to the weights.

## Main results

* `TauCeti.DiagonalizableGroup.coe_mem_weightSpace_of_mem_weightSpace`: weight vectors of a stable
  lattice are weight vectors of the representation of the generic fibre.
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

section RestrictScalars

variable {R A C X V : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid C]
  [Module R C] [Coalgebra R C] [Module.Flat R C] [AddCommMonoid V] [Module A V] [Module R V]
  [IsScalarTower R A V] [Comodule A (A ⊗[R] C) V] (π : C →ₗc[R] MonoidAlgebra R X)
  (πA : A ⊗[R] C →ₗc[A] MonoidAlgebra A X)

/-- **Weight vectors of a subcomodule over `R` are weight vectors over `A`.** Let `V` be a comodule
over the base change `A ⊗[R] C`, and `L` a subcomodule of its restriction to `R`. Let
`πA : A ⊗[R] C → A[X]` agree with `π : C → R[X]` on `1 ⊗ c` after mapping coefficients along
`R → A`. Then a vector of `L` of weight `x` for `π` has weight `x` in `V` for `πA`. -/
theorem coe_mem_weightSpace_of_mem_weightSpace
    (hπ : ∀ c x, (πA (1 ⊗ₜ c)).coeff x = algebraMap R A ((π c).coeff x))
    (L : letI := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := V); Subcomodule R C V)
    {v : L} {x : X}
    (hv : letI := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := V)
      v ∈ weightSpace L π x) :
    (v : V) ∈ weightSpace V πA x := by
  let := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := V)
  let := Comodule.baseChange (R := R) (H := C) (M := L) A
  have h : (1 ⊗ₜ[R] v : A ⊗[R] L) ∈ weightSpace (A ⊗[R] L) πA x := by
    rw [weightSpace_baseChange L π πA hπ]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hv
  simpa using map_mem_weightSpace πA
    (Comodule.Hom.liftBaseChangeEquiv (A := A) L.subtype) h

end RestrictScalars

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
