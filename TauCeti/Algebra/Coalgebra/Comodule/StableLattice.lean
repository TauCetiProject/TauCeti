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
# Stable lattices in comodules

Let `C` be a flat coalgebra over a noetherian commutative ring `R`, and let `M` be a `C`-comodule
that is also a finitely generated module over a ring `A`. Then `M` is spanned over `A` by a
`C`-subcomodule `L` that is finitely generated over `R`, and `L` can be chosen to contain any given
finitely generated `R`-submodule. The coaction need not be `A`-linear.

The main example is a comodule `M` over `A ⊗[R] C`, for a commutative `R`-algebra `A`, which is a
comodule over `C` by restriction of scalars (`TauCeti.Comodule.restrictScalars`). For a spanning
subcomodule `L`, the map `a ⊗ v ↦ a • v` is a surjection of comodules `A ⊗[R] L → M`, so `M` is a
quotient of the scalar extension of a comodule that is finitely generated over `R`. This also holds
for a projective coalgebra `C` over any commutative semiring `R`. If `A` is a localization of `R`,
the map is an isomorphism.

For a noetherian domain `O` with fraction field `K` and the coordinate ring `C` of a flat affine
group scheme `G` over `O`, these results say that every finite-dimensional representation `V` of the
generic fiber `G_K` has a `G`-stable `O`-lattice, and that `V` is recovered from the representation
of `G` on this lattice.

## Main results

* `TauCeti.Subcomodule.exists_finite_le_span_eq_top`: the existence of finitely generated spanning
  subcomodules. `TauCeti.Subcomodule.exists_finite_le_span_eq_top_of_exists_mem` is the version for
  a comodule in which every element lies in a finitely generated `C`-subcomodule.
* `TauCeti.Subcomodule.exists_le_isFullLattice`: the existence of stable full lattices over a
  noetherian domain. `TauCeti.Subcomodule.exists_le_isFullLattice_of_exists_mem` is the version for
  a comodule over any domain in which every element lies in a finitely generated `C`-subcomodule.
* `TauCeti.Comodule.exists_finite_subcomodule_surjective_baseChange`: a finite comodule over
  `A ⊗[R] C` is a quotient of the scalar extension of a finite comodule over `C`, for `C` projective
  over `R`. The version with the suffix `_of_exists_mem` is for a flat `C` and a comodule in which
  each element lies in a subcomodule that is finitely generated over `R`.
* `TauCeti.Subcomodule.bijective_liftBaseChangeEquiv_subtype`: over a localization of `R`, the
  comodule is the scalar extension of each spanning subcomodule.

## References

* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §1.5, Proposition 2 and its Corollary, for the local finiteness of comodules over
  a noetherian ring.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2, for the change of base ring and the
  local finiteness of representations, and I.10.4, for stable lattices.
-/

public section

open scoped TensorProduct

namespace TauCeti.Subcomodule

section Existence

variable {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M] [Module.Finite A M]

/-- **Finitely generated spanning subcomodules**, for a locally finite comodule. Let `M` be a
`C`-comodule that is also a finitely generated module over a semiring `A`, such that every element
of `M` lies in a subcomodule that is finitely generated over `R`. Then every finitely generated
`R`-submodule `P` of `M` is contained in a subcomodule of `M` that is finitely generated over `R`
and spans `M` over `A`. The assumption on elements holds if `C` is projective over `R`
(`TauCeti.Subcomodule.exists_finite_subcomodule_mem`), and if `C` is flat and `R` is a noetherian
ring (`TauCeti.Subcomodule.exists_finite_subcomodule_mem_of_flat`). For a comodule over
`A ⊗[R] C`, use the structure `TauCeti.Comodule.restrictScalars`. -/
theorem exists_finite_le_span_eq_top_of_exists_mem {R C : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module R M] [Comodule R C M]
    (hM : ∀ m : M, ∃ N : Subcomodule R C M, Module.Finite R N.toSubmodule ∧ m ∈ N)
    {P : Submodule R M} (hP : P.FG) :
    ∃ L : Subcomodule R C M, Module.Finite R L.toSubmodule ∧ P ≤ L.toSubmodule ∧
      Submodule.span A (L : Set M) = ⊤ := by
  obtain ⟨Q, hQ, hspan⟩ := Module.Finite.exists_fg_span_eq_top R (A := A) (M := M)
  obtain ⟨L, hL, hPQL⟩ := exists_finite_subcomodule_of_fg_of_exists_mem hM (P ⊔ Q) (hP.sup hQ)
  have hQL : (Q : Set M) ⊆ L := SetLike.coe_subset_coe.mpr (le_sup_right.trans hPQL)
  exact ⟨L, hL, le_sup_left.trans hPQL, top_unique (hspan.ge.trans (Submodule.span_mono hQL))⟩

/-- **Finitely generated spanning subcomodules.** Let `C` be a flat coalgebra over a noetherian ring
`R`, and `M` a `C`-comodule that is also a finitely generated module over a semiring `A`. Every
finitely generated `R`-submodule `P` of `M` is contained in a subcomodule of `M` that is finitely
generated over `R` and spans `M` over `A`. -/
theorem exists_finite_le_span_eq_top {R C : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C] [Module R M]
    [Comodule R C M] {P : Submodule R M} (hP : P.FG) :
    ∃ L : Subcomodule R C M, Module.Finite R L.toSubmodule ∧ P ≤ L.toSubmodule ∧
      Submodule.span A (L : Set M) = ⊤ :=
  exists_finite_le_span_eq_top_of_exists_mem exists_finite_subcomodule_mem_of_flat hP

end Existence

section FullLattice

variable {O C V : Type*} (K : Type*) [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  [AddCommMonoid C] [Module O C] [Coalgebra O C]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] [Comodule O C V]
  [Module.Finite K V] {P : Submodule O V}

/-- **Existence of stable lattices**, for a locally finite comodule. Let `C` be a coalgebra over a
domain `O` with fraction field `K`, and `V` a finite-dimensional `K`-vector space with a
`C`-comodule structure over `O`, such that every element of `V` lies in a subcomodule that is
finitely generated over `O`. Then every finitely generated `O`-submodule `P` of `V` is contained in
a full `O`-lattice of `V` that is a subcomodule. The assumption on elements holds if `C` is
projective over `O` (`TauCeti.Subcomodule.exists_finite_subcomodule_mem`). -/
theorem exists_le_isFullLattice_of_exists_mem
    (hV : ∀ v : V, ∃ N : Subcomodule O C V, Module.Finite O N.toSubmodule ∧ v ∈ N) (hP : P.FG) :
    ∃ L : Subcomodule O C V, P ≤ L.toSubmodule ∧ L.toSubmodule.IsFullLattice K := by
  obtain ⟨L, hL, hPL, hspan⟩ := exists_finite_le_span_eq_top_of_exists_mem (A := K) hV hP
  have := Submodule.IsLattice.of_fg K (Module.Finite.iff_fg.mp hL)
  exact ⟨L, hPL, ⟨hspan⟩⟩

/-- **Existence of stable lattices.** Let `C` be a flat coalgebra over a noetherian domain `O` with
fraction field `K`, and `V` a finite-dimensional `K`-vector space with a `C`-comodule structure over
`O`. Every finitely generated `O`-submodule `P` of `V` is contained in a full `O`-lattice of `V`
that is a subcomodule. For a comodule over `K ⊗[O] C`, use the structure
`TauCeti.Comodule.restrictScalars`. -/
theorem exists_le_isFullLattice [IsNoetherianRing O] [Module.Flat O C] (hP : P.FG) :
    ∃ L : Subcomodule O C V, P ≤ L.toSubmodule ∧ L.toSubmodule.IsFullLattice K :=
  exists_le_isFullLattice_of_exists_mem K exists_finite_subcomodule_mem_of_flat hP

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

namespace TauCeti.Comodule

variable {R A C M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M] [Comodule A (A ⊗[R] C) M]

/-- **Finite comodules are quotients of scalar extensions.** Let `C` be flat over `R`. Let `M` be a
comodule over `A ⊗[R] C` that is finitely generated over `A`, such that every element of `M` lies in
a subcomodule of the restriction of `M` to `R` that is finitely generated over `R`. Then this
restriction has a subcomodule `V`, finitely generated over `R`, for which `a ⊗ v ↦ a • v` is a
surjection of `A ⊗[R] C`-comodules from the scalar extension of `V` onto `M`. -/
theorem exists_finite_subcomodule_surjective_baseChange_of_exists_mem [Module.Flat R C]
    [Module.Finite A M]
    (hM : letI := restrictScalars (R := R) (A := A) (C := C) (M := M)
      ∀ m : M, ∃ V : Subcomodule R C M, Module.Finite R V.toSubmodule ∧ m ∈ V) :
    letI := restrictScalars (R := R) (A := A) (C := C) (M := M)
    ∃ V : Subcomodule R C M, Module.Finite R V.toSubmodule ∧
      letI := baseChange (R := R) (H := C) (M := V) A
      ∃ p : Hom A (A ⊗[R] C) (A ⊗[R] V) M, Function.Surjective p ∧
        ∀ (a : A) (v : V), p (a ⊗ₜ v) = a • (v : M) := by
  let := restrictScalars (R := R) (A := A) (C := C) (M := M)
  obtain ⟨V, hV, -, hspan⟩ :=
    Subcomodule.exists_finite_le_span_eq_top_of_exists_mem (A := A) hM Submodule.fg_bot
  let := baseChange (R := R) (H := C) (M := V) A
  refine ⟨V, hV, Hom.liftBaseChangeEquiv V.subtype, ?_, fun a v ↦ by simp⟩
  rw [← Hom.coe_toLinearMap, ← LinearMap.range_eq_top, Hom.liftBaseChangeEquiv_toLinearMap,
    LinearMap.range_liftBaseChange, Subcomodule.range_subtype_toLinearMap]
  exact hspan

variable (R M) in
/-- Let `C` be projective over `R`, and let `M` be a comodule over `A ⊗[R] C` that is finitely
generated over `A`. Then the restriction of `M` to `R` has a subcomodule `V`, finitely generated
over `R`, for which `a ⊗ v ↦ a • v` is a surjection of `A ⊗[R] C`-comodules from the scalar
extension of `V` onto `M`. -/
theorem exists_finite_subcomodule_surjective_baseChange [Module.Projective R C]
    [Module.Finite A M] :
    letI := restrictScalars (R := R) (A := A) (C := C) (M := M)
    ∃ V : Subcomodule R C M, Module.Finite R V.toSubmodule ∧
      letI := baseChange (R := R) (H := C) (M := V) A
      ∃ p : Hom A (A ⊗[R] C) (A ⊗[R] V) M, Function.Surjective p ∧
        ∀ (a : A) (v : V), p (a ⊗ₜ v) = a • (v : M) :=
  letI := restrictScalars (R := R) (A := A) (C := C) (M := M)
  exists_finite_subcomodule_surjective_baseChange_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem

end TauCeti.Comodule
