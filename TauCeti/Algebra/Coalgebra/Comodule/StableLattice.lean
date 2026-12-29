/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import TauCeti.Algebra.Coalgebra.Comodule.RestrictScalars
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.Noetherian
import TauCeti.Algebra.Module.LocalizedModule.Submodule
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

The last section compares subcomodules with points. If `y` is an `L`-valued point of the scalar
extension that takes values in a subalgebra `B` of `L` on `C`, the action of `y` on `L ⊗[A] M`
preserves the `B`-span of every `C`-subcomodule of `M`.

## Main results

* `TauCeti.Subcomodule.exists_finite_le_span_eq_top`: the existence of finitely generated spanning
  subcomodules.
* `TauCeti.Subcomodule.exists_le_isFullLattice`: the existence of stable full lattices over a
  noetherian domain.
* `TauCeti.Subcomodule.bijective_liftBaseChangeEquiv_subtype`: over a localization of `R`, the
  comodule is the scalar extension of each spanning subcomodule.
* `TauCeti.Subcomodule.mapsTo_endOfPoint_span_image`: points with values in `B` preserve the
  `B`-span of a subcomodule.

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

variable {R A C M : Type*} [CommRing R] [IsNoetherianRing R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M] [Comodule A (A ⊗[R] C) M]

/-- **Finitely generated spanning subcomodules.** Let `C` be a flat coalgebra over a noetherian ring
`R`, and `M` a comodule over `A ⊗[R] C` that is finitely generated over `A`. Every finitely
generated `R`-submodule `P` of `M` is contained in a `C`-subcomodule of `M` that is finitely
generated over `R` and spans `M` over `A`. -/
theorem exists_finite_le_span_eq_top [Module.Finite A M] {P : Submodule R M} (hP : P.FG) :
    letI := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M)
    ∃ L : Subcomodule R C M, Module.Finite R L.toSubmodule ∧ P ≤ L.toSubmodule ∧
      Submodule.span A (L : Set M) = ⊤ := by
  let := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  obtain ⟨L, hL, hPL⟩ := exists_finite_subcomodule_of_fg_of_flat (C := C)
    (P ⊔ Submodule.span R (s : Set M)) (hP.sup (Submodule.fg_span s.finite_toSet))
  refine ⟨L, hL, le_sup_left.trans hPL, top_unique ?_⟩
  rw [← hs]
  exact Submodule.span_mono (Submodule.span_le.mp (le_sup_right.trans hPL))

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

variable {R A C M : Type*} [CommRing R] [CommRing A] [Algebra R A]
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

section Points

variable {R A C M L : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [Semiring C] [Algebra R C] [Coalgebra R C]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M] [Comodule A (A ⊗[R] C) M]
  [CommSemiring L] [Algebra A L] [Algebra R L]

/-- Let `M` be a comodule over `A ⊗[R] C`, and `y` a point of `A ⊗[R] C` with values in a
commutative `A`-algebra `L`, whose values on `C` lie in an `R`-subalgebra `B` of `L`. If `N` is a
`C`-subcomodule of `M`, the action of `y` on `L ⊗[A] M` preserves the `B`-span of the elements
`1 ⊗ n` with `n ∈ N`. -/
theorem mapsTo_endOfPoint_span_image (B : Subalgebra R L) {y : A ⊗[R] C →ₐ[A] L}
    (hy : ∀ c : C, y (1 ⊗ₜ[R] c) ∈ B) :
    letI := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M)
    ∀ N : Subcomodule R C M, Set.MapsTo (Comodule.endOfPoint M y)
      (Submodule.span B (TensorProduct.mk A L M 1 '' N))
      (Submodule.span B (TensorProduct.mk A L M 1 '' N)) := by
  let := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M)
  intro N
  suffices h : Submodule.span B (TensorProduct.mk A L M 1 '' N) ≤
      (Submodule.span B (TensorProduct.mk A L M 1 '' N)).comap
        ((Comodule.endOfPoint M y).restrictScalars B) from h
  rw [Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨t, ht⟩ := N.coact_mem hm
  rw [Comodule.restrictScalars_coact, Comodule.restrictScalarsCoact_apply,
    ← LinearEquiv.symm_apply_eq] at ht
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply,
    TensorProduct.mk_apply, Comodule.endOfPoint_tmul, one_smul, ← ht]
  clear ht
  induction t with
  | add s t hs ht => simpa only [map_add] using add_mem hs ht
  | tmul n c =>
    have hn : (1 : L) ⊗ₜ[A] (n : M) ∈ Submodule.span B (TensorProduct.mk A L M 1 '' N) :=
      Submodule.subset_span ⟨n, n.property, rfl⟩
    simpa [Subalgebra.smul_def, TensorProduct.smul_tmul'] using
      Submodule.smul_mem _ (⟨_, hy c⟩ : B) hn

end Points

end TauCeti.Subcomodule
