/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.Algebra.Module.Projective.Complement
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.LinearAlgebra.Matrix.Dual.Basic

/-!
# Specializing a basis of the module of linear relations

Let `R` be a principal ideal domain and `f : ι → M` a finite family in a torsion-free `R`-module.
The `R`-linear relations `c : ι → R` with `∑ i, c i • f i = 0` form the kernel of
`Fintype.linearCombination R f`. The range of this map is finite and torsion-free, hence free, so
the relation module is a direct summand of `ι → R`. This file shows that applying any ring
homomorphism `φ : R →+* S` coordinatewise to a basis of a direct summand of `ι → R` gives a family
that is still linearly independent over `S`. For `R = K[X]` and `φ = Polynomial.evalRingHom ξ`,
the specializations at every point `ξ` of a basis of the polynomial relations are linearly
independent over `K`. When `M` is a vector space over the fraction field `F` of `R`, the relation
module has rank `card ι - m`, where `m` is the dimension of the `F`-span of `f`.

This is Beukers' Lemma 3.1, an input to his Theorem 3.2, which lifts linear relations among values
of E-functions at an algebraic point to polynomial relations among the functions. The power-series
form used there is in `TauCeti.RingTheory.PowerSeries.RelationBasis`.

## Main results

* `Module.Basis.linearIndependent_ringHom_comp_of_isCompl`: a basis of a complemented submodule of
  `ι → R` stays linearly independent after applying a ring homomorphism coordinatewise.
* `LinearMap.linearIndependent_ringHom_comp_basis_ker`: the specializations of a basis of the
  kernel of a linear map `(ι → R) →ₗ[R] M` with projective range are linearly independent.
* `TauCeti.finrank_ker_linearCombination_add_finrank_span`: the rank of the relation module plus
  the dimension of the span over the fraction field is `card ι`.

## References

* F. Beukers, *A refined version of the Siegel–Shidlovskii theorem*, Ann. of Math. (2) **163**
  (2006), 369–379, Lemma 3.1.
-/

public section

open Module Submodule

namespace Module.Basis

variable {R : Type*} [CommRing R] {ι κ : Type*} [Finite ι] {N q : Submodule R (ι → R)}

/-- A basis of a submodule `N` of `ι → R` that has a complement stays linearly independent over
`S` after a ring homomorphism `φ : R →+* S` is applied to every coordinate. -/
theorem linearIndependent_ringHom_comp_of_isCompl (b : Basis κ R N) (h : IsCompl N q)
    {S : Type*} [CommSemiring S] (φ : R →+* S) :
    LinearIndependent S fun j ↦ φ ∘ (b j : ι → R) := by
  classical
  have := Fintype.ofFinite ι
  -- The coordinate functionals of `b`, extended by zero on `q`, are dot products with vectors
  -- `w j`, which pair diagonally with the `b l`; so do their images under `φ`.
  let w (j : κ) : ι → R := (dotProductEquiv R ι).symm (b.coord j ∘ₗ N.projectionOnto q h)
  have hw (l j : κ) : φ ∘ (b l : ι → R) ⬝ᵥ φ ∘ w j = φ (Finsupp.single l 1 j) := by
    rw [← RingHom.map_dotProduct, dotProduct_comm, ← dotProductEquiv_apply_apply,
      LinearEquiv.apply_symm_apply, LinearMap.comp_apply, projectionOnto_apply_left, coord_apply,
      repr_self]
  refine TauCeti.linearIndependent_of_dotProduct_diagonal (w := fun j ↦ φ ∘ w j)
    (c := fun _ ↦ 1) (fun _ ↦ isRegular_one.right) (fun j ↦ ?_) (fun l j hlj ↦ ?_)
  · rw [hw, Finsupp.single_eq_same, map_one]
  · rw [hw, Finsupp.single_eq_of_ne hlj.symm, map_zero]

end Module.Basis

namespace LinearMap

/-- Let `g : (ι → R) →ₗ[R] M` be a linear map with projective range, for instance
`Fintype.linearCombination R f` with `f` a family in a torsion-free module over a principal ideal
domain, whose kernel is the module of linear relations among the `f i`. Applying any ring
homomorphism `φ : R →+* S` to the coordinates of a basis of the kernel gives a family that is
linearly independent over `S`. -/
theorem linearIndependent_ringHom_comp_basis_ker {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] {ι κ : Type*} [Finite ι] (g : (ι → R) →ₗ[R] M)
    [Module.Projective R (range g)] (b : Basis κ R (ker g)) {S : Type*} [CommSemiring S]
    (φ : R →+* S) :
    LinearIndependent S fun j ↦ φ ∘ (b j : ι → R) := by
  obtain ⟨q, hq⟩ := isComplemented_ker_of_surjective g.rangeRestrict g.surjective_rangeRestrict
  rw [ker_rangeRestrict] at hq
  exact b.linearIndependent_ringHom_comp_of_isCompl hq φ

end LinearMap

namespace TauCeti

/-- Let `F` be the fraction field of `R` and `f : ι → M` a finite family in an `F`-vector space.
The rank of the module of `R`-linear relations among the `f i` and the dimension of the `F`-span
of the `f i` add up to `card ι`. -/
theorem finrank_ker_linearCombination_add_finrank_span {R F M : Type*} [CommRing R] [Field F]
    [Algebra R F] [IsFractionRing R F] [AddCommGroup M] [Module R M] [Module F M]
    [IsScalarTower R F M] {ι : Type*} [Fintype ι] (f : ι → M) :
    finrank R (LinearMap.ker (Fintype.linearCombination R f)) +
      finrank F (span F (Set.range f)) = Fintype.card ι := by
  have : IsDomain R := Function.Injective.isDomain _ (IsFractionRing.injective R F)
  have h := (Fintype.linearCombination R f).quotKerEquivRange.finrank_eq
  rw [Fintype.range_linearCombination] at h
  have h' := (LinearMap.ker (Fintype.linearCombination R f)).finrank_quotient_add_finrank
  rw [h, Module.finrank_fintype_fun_eq_card] at h'
  have hspan : finrank F (span F (Set.range f)) = finrank R (span R (Set.range f)) := by
    rw [← span_span_of_tower R F (Set.range f)]
    exact finrank_span_eq_finrank_of_linearIndepOn _ fun s _ hs ↦
      (LinearIndependent.iff_fractionRing R F).mp hs
  rw [hspan, add_comm, h']

end TauCeti
