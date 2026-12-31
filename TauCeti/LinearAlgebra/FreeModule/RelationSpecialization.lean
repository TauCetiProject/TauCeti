/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Localization.Module
import Mathlib.Algebra.Ring.Hom.InjSurj

/-!
# Specializing a basis of the module of linear relations

Let `R` be a principal ideal domain and `f : ι → M` a finite family in a torsion-free `R`-module.
The `R`-linear relations `c : ι → R` with `∑ i, c i • f i = 0` form the kernel of
`Fintype.linearCombination R f`. This file shows that this relation module is a direct summand of
`ι → R`, so that applying any ring homomorphism `φ : R →+* S` coordinatewise to a basis of the
relations gives a family that is still linearly independent over `S`. For `R = K[X]` and
`φ = Polynomial.evalRingHom ξ`, the specializations at every point `ξ` of a basis of the
polynomial relations are linearly independent over `K`. When `M` is a vector space over the
fraction field `F` of `R`, the relation module has rank `card ι - m`, where `m` is the dimension
of the `F`-span of `f`.

This is Beukers' Lemma 3.1, which lifts linear relations among values of E-functions at an
algebraic point to polynomial relations among the functions. The power-series form used there is
in `TauCeti.RingTheory.PowerSeries.RelationBasis`.

## Main results

* `Module.Basis.linearIndependent_ringHom_comp_of_isCompl`: a basis of a complemented submodule of
  `ι → R` stays linearly independent after applying a ring homomorphism coordinatewise.
* `LinearMap.exists_isCompl_ker`: over a principal ideal domain, the kernel of a linear map from a
  finite module to a torsion-free module has a complement.
* `LinearMap.linearIndependent_ringHom_comp_basis_ker`: the specializations of a basis of the
  kernel of a linear map `(ι → R) →ₗ[R] M` into a torsion-free module are linearly independent.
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
  -- The coordinate functionals of `b`, extended by zero on `q`, form a dual family `w` to `b`
  -- in `ι → R`; their images under `φ` give a dual family to the specialized vectors.
  set w : κ → ι → R := fun j i ↦ b.coord j (N.projectionOnto q h (Pi.single i 1))
  have hw (j l : κ) : ∑ i, w j i * (b l : ι → R) i = Finsupp.single l (1 : R) j := by
    have := LinearMap.pi_apply_eq_sum_univ (b.coord j ∘ₗ N.projectionOnto q h) (b l : ι → R)
    have hs (i : ι) : (fun i' ↦ if i = i' then (1 : R) else 0) = Pi.single i 1 := by
      ext i'
      simp [Pi.single_apply, eq_comm]
    simp only [LinearMap.coe_comp, Function.comp_apply, projectionOnto_apply_left,
      coord_apply, repr_self, hs, smul_eq_mul] at this
    simp [w, this, mul_comm]
  let Ψ : (ι → S) →ₗ[S] κ → S := LinearMap.pi fun j ↦
    Fintype.linearCombination S fun i ↦ φ (w j i)
  refine LinearIndependent.of_comp Ψ ?_
  convert Pi.linearIndependent_single_one κ S using 1
  ext l j
  have := congrArg φ (hw j l)
  simp only [map_sum, map_mul] at this
  simp only [Ψ, LinearMap.pi_apply, Fintype.linearCombination_apply,
    Function.comp_apply, smul_eq_mul, Pi.single_apply, Finsupp.single_apply] at this ⊢
  simp_rw [mul_comm (φ ((b l : ι → R) _)), this, eq_comm (a := j)]
  split_ifs <;> simp

end Module.Basis

namespace LinearMap

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Over a principal ideal domain, the kernel of a linear map from a finite module to a
torsion-free module has a complement: the image is finite and torsion-free, hence free, so the
map onto its image splits. -/
theorem exists_isCompl_ker {P M : Type*} [AddCommGroup P] [Module R P] [Module.Finite R P]
    [AddCommGroup M] [Module R M] [IsTorsionFree R M] (g : P →ₗ[R] M) :
    ∃ q : Submodule R P, IsCompl (ker g) q := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g.rangeRestrict LinearMap.id
    g.surjective_rangeRestrict
  have hinj : ker s = ⊥ := ker_eq_bot_of_inverse hs
  have hT : IsIdempotentElem (s ∘ₗ g.rangeRestrict) :=
    LinearMap.ext fun x ↦ congrArg s (LinearMap.congr_fun hs (g.rangeRestrict x))
  refine ⟨range s, ?_⟩
  have := (IsIdempotentElem.isCompl hT).symm
  rwa [ker_comp_of_ker_eq_bot _ hinj, ker_rangeRestrict,
    range_comp_of_range_eq_top _ (range_eq_top.mpr g.surjective_rangeRestrict)] at this

/-- Let `g : (ι → R) →ₗ[R] M` be a linear map from a finite free module over a principal ideal
domain to a torsion-free module, for instance `Fintype.linearCombination R f`, whose kernel is the
module of linear relations among the `f i`. Applying any ring homomorphism `φ : R →+* S` to the
coordinates of a basis of the kernel gives a family that is linearly independent over `S`. -/
theorem linearIndependent_ringHom_comp_basis_ker {M : Type*} [AddCommGroup M] [Module R M]
    [IsTorsionFree R M] {ι κ : Type*} [Finite ι] (g : (ι → R) →ₗ[R] M)
    (b : Basis κ R (ker g)) {S : Type*} [CommSemiring S] (φ : R →+* S) :
    LinearIndependent S fun j ↦ φ ∘ (b j : ι → R) :=
  have := Fintype.ofFinite ι
  b.linearIndependent_ringHom_comp_of_isCompl g.exists_isCompl_ker.choose_spec φ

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
