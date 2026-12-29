/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import TauCeti.Algebra.Coalgebra.Comodule.RestrictScalars
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.Noetherian
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.RingTheory.Finiteness.Tower
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Stable lattices in comodules over a scalar extension

Let `C` be a flat coalgebra over a noetherian commutative ring `R`, and let `A` be a commutative
`R`-algebra. A comodule `M` over `A ⊗[R] C` is a comodule over `C` by restriction of scalars
(`TauCeti.Comodule.restrictScalars`). If `M` is finitely generated over `A`, it is spanned over `A`
by a `C`-subcomodule `L` that is finitely generated over `R`, and `L` can be chosen to contain any
given finitely generated `R`-submodule. If `A` is a localization of `R`, then `a ⊗ v ↦ a • v` is an
isomorphism of comodules `A ⊗[R] L ≃ M` for every spanning subcomodule `L`.

For a noetherian domain `O` with fraction field `K` and the coordinate ring `C` of a flat affine
group scheme `G` over `O`, these results say that every finite-dimensional representation `V` of the
generic fiber `G_K` has a `G`-stable `O`-lattice, and that `V` is recovered from the representation
of `G` on this lattice.

## Main results

* `TauCeti.Subcomodule.exists_finite_le_span_eq_top`: the existence of finitely generated spanning
  subcomodules. `TauCeti.Subcomodule.exists_finite_le_span_eq_top_of_exists_mem` is the version for
  a comodule in which every element lies in a finitely generated `C`-subcomodule.
* `TauCeti.Subcomodule.exists_le_isFullLattice`: the existence of stable full lattices over a
  noetherian domain.
* `TauCeti.Subcomodule.bijective_liftBaseChangeEquiv_subtype`: over a localization of `R`, the
  comodule is the scalar extension of each spanning subcomodule.

## References

* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §1.5, Proposition 2 and its Corollary, for the local finiteness of comodules over
  a noetherian ring.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.10.4, for stable lattices.
-/

public section

open scoped TensorProduct

namespace TauCeti.Subcomodule

section Existence

variable {A M : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M] [Module.Finite A M]

/-- **Finitely generated spanning subcomodules**, for a locally finite comodule. Let `M` be a
comodule over `A ⊗[R] C` that is finitely generated over `A`, such that every element of `M` lies in
a `C`-subcomodule that is finitely generated over `R`. Then every finitely generated `R`-submodule
`P` of `M` is contained in a `C`-subcomodule of `M` that is finitely generated over `R` and spans
`M` over `A`. The assumption on elements holds if `C` is projective over `R`
(`TauCeti.Subcomodule.exists_finite_subcomodule_mem`), and if `C` is flat and `R` is a noetherian
ring (`TauCeti.Subcomodule.exists_finite_subcomodule_mem_of_flat`). -/
theorem exists_finite_le_span_eq_top_of_exists_mem {R C : Type*} [CommSemiring R] [Algebra R A]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module R M] [IsScalarTower R A M]
    [Comodule A (A ⊗[R] C) M]
    (hM : letI := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M)
      ∀ m : M, ∃ N : Subcomodule R C M, Module.Finite R N.toSubmodule ∧ m ∈ N)
    {P : Submodule R M} (hP : P.FG) :
    letI := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M)
    ∃ L : Subcomodule R C M, Module.Finite R L.toSubmodule ∧ P ≤ L.toSubmodule ∧
      Submodule.span A (L : Set M) = ⊤ := by
  let := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M)
  obtain ⟨Q, hQ, hspan⟩ := Module.Finite.exists_fg_span_eq_top R (A := A) (M := M)
  obtain ⟨L, hL, hPQL⟩ := exists_finite_subcomodule_of_fg_of_exists_mem hM (P ⊔ Q) (hP.sup hQ)
  have hQL : (Q : Set M) ⊆ L := SetLike.coe_subset_coe.mpr (le_sup_right.trans hPQL)
  exact ⟨L, hL, le_sup_left.trans hPQL, top_unique (hspan.ge.trans (Submodule.span_mono hQL))⟩

/-- **Finitely generated spanning subcomodules.** Let `C` be a flat coalgebra over a noetherian ring
`R`, and `M` a comodule over `A ⊗[R] C` that is finitely generated over `A`. Every finitely
generated `R`-submodule `P` of `M` is contained in a `C`-subcomodule of `M` that is finitely
generated over `R` and spans `M` over `A`. -/
theorem exists_finite_le_span_eq_top {R C : Type*} [CommRing R] [IsNoetherianRing R] [Algebra R A]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C] [Module R M]
    [IsScalarTower R A M] [Comodule A (A ⊗[R] C) M] {P : Submodule R M} (hP : P.FG) :
    letI := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M)
    ∃ L : Subcomodule R C M, Module.Finite R L.toSubmodule ∧ P ≤ L.toSubmodule ∧
      Submodule.span A (L : Set M) = ⊤ :=
  let := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M)
  exists_finite_le_span_eq_top_of_exists_mem exists_finite_subcomodule_mem_of_flat hP

end Existence

section FullLattice

variable {O C V : Type*} (K : Type*) [CommRing O] [IsNoetherianRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] [AddCommMonoid C] [Module O C] [Coalgebra O C] [Module.Flat O C]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] [Comodule K (K ⊗[O] C) V]

/-- **Existence of stable lattices.** Let `C` be a flat coalgebra over a noetherian domain `O` with
fraction field `K`, and `V` a finite-dimensional comodule over `K ⊗[O] C`. Every finitely generated
`O`-submodule `P` of `V` is contained in a full `O`-lattice of `V` that is a `C`-subcomodule. -/
theorem exists_le_isFullLattice [Module.Finite K V] {P : Submodule O V} (hP : P.FG) :
    letI := Comodule.restrictScalars (R := O) (A := K) (C := C) (M := V)
    ∃ L : Subcomodule O C V, P ≤ L.toSubmodule ∧ L.toSubmodule.IsFullLattice K := by
  let := Comodule.restrictScalars (R := O) (A := K) (C := C) (M := V)
  obtain ⟨L, hL, hPL, hspan⟩ := exists_finite_le_span_eq_top (A := K) (C := C) hP
  have := Submodule.IsLattice.of_fg K (Module.Finite.iff_fg.mp hL)
  exact ⟨L, hPL, ⟨hspan⟩⟩

end FullLattice

section BaseChange

variable {R A C M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M] [Comodule A (A ⊗[R] C) M]

/-- **A comodule is the scalar extension of each spanning subcomodule.** Let `C` be a flat coalgebra
over `R`, let `A` be the localization of `R` at `S`, and `M` a comodule over `A ⊗[R] C`. If a
`C`-subcomodule `L` spans `M` over `A`, the morphism of comodules `A ⊗[R] L → M` given by
`a ⊗ v ↦ a • v` is bijective. -/
theorem bijective_liftBaseChangeEquiv_subtype (S : Submonoid R) [IsLocalization S A] :
    letI := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M)
    ∀ {L : Subcomodule R C M}, Submodule.span A (L : Set M) = ⊤ →
      letI := Comodule.baseChange (R := R) (H := C) (M := L) A
      Function.Bijective (Comodule.Hom.liftBaseChangeEquiv (A := A) L.subtype) := by
  let := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M)
  intro L hL
  let := Comodule.baseChange (R := R) (H := C) (M := L) A
  rw [← Comodule.Hom.coe_toLinearMap, Comodule.Hom.liftBaseChangeEquiv_toLinearMap,
    subtype_toLinearMap]
  -- `L` and `L.toSubmodule` have by definition the same elements and the same inclusion into `M`.
  exact IsBaseChange.iff_liftBaseChange_bijective.mp
    (L.toSubmodule.isBaseChange_subtype_of_span_eq_top S hL)

end BaseChange

end TauCeti.Subcomodule
