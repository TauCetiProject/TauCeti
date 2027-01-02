/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.Algebra.CentralSimple.ReducedCharpoly
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Perfect
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
import TauCeti.RingTheory.Adjoin.Polynomial.Basic

/-!
# Elements with separable reduced characteristic polynomial

Let `A` be a central simple algebra over a field `K`. An element `a : A` whose reduced
characteristic polynomial is separable is a regular semisimple element of the unit group of `A`, if
it is a unit: over a splitting field it becomes a matrix with distinct eigenvalues. This file shows
that the minimal polynomial of such an element is its reduced characteristic polynomial, so that
it generates a subalgebra of dimension `deg K A`, and that such elements exist over every field.

For the existence over an infinite field, the discriminant of the characteristic polynomial is a
nonzero polynomial function on the base change of `A` to a separable closure, so it does not vanish
on all of `A`. Over a finite field `A` is a matrix algebra, and the companion matrix of an
irreducible polynomial of degree `deg K A` is such an element.

## Main results

* `TauCeti.Algebra.reducedCharpoly_dvd_pow_deg`: the reduced characteristic polynomial of `a`
  divides `q ^ deg K A` for every polynomial `q` such that `q(a)` is nilpotent.
* `TauCeti.Algebra.minpoly_eq_reducedCharpoly`: a squarefree reduced characteristic polynomial is
  the minimal polynomial.
* `TauCeti.Algebra.finrank_adjoin_singleton_eq_deg`: then `K[a]` has dimension `deg K A`.
* `TauCeti.Algebra.discr_ne_zero_iff_separable_reducedCharpoly`: the reduced characteristic
  polynomial of `a` is separable exactly when the matrix of `a` in a splitting has nonzero
  discriminant.
* `TauCeti.Algebra.exists_separable_reducedCharpoly`: some element of `A` has separable reduced
  characteristic polynomial.
-/

public section

open scoped TensorProduct

open Module Polynomial

namespace TauCeti.Algebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A]

/-- If `q(a)` is nilpotent, for example zero, then the reduced characteristic polynomial of `a`
divides `q ^ deg K A`. -/
theorem reducedCharpoly_dvd_pow_deg (a : A) {q : K[X]} (hq : IsNilpotent (aeval a q)) :
    reducedCharpoly K A a ∣ q ^ deg K A := by
  let e := sepClosureSplitting K A
  let φ : A →ₐ[K] Module.End (SeparableClosure K) (Fin (deg K A) → SeparableClosure K) :=
    ((e.trans Matrix.toLinAlgEquiv').toAlgHom.restrictScalars K).comp
      Algebra.TensorProduct.includeRight
  have hφ : φ a = (e (1 ⊗ₜ a)).mulVecLin := by ext; simp [φ]
  have h := hq.map φ
  rw [← aeval_algHom_apply, hφ, ← aeval_map_algebraMap (SeparableClosure K)] at h
  rw [← map_dvd_map' (algebraMap K (SeparableClosure K)), map_reducedCharpoly e,
    Polynomial.map_pow, ← Matrix.charpoly_mulVecLin]
  simpa using LinearMap.charpoly_dvd_pow_of_isNilpotent_aeval _ h

/-- If the reduced characteristic polynomial of `a` is squarefree, for example separable, then it
is the minimal polynomial of `a`. -/
theorem minpoly_eq_reducedCharpoly {a : A} (h : Squarefree (reducedCharpoly K A a)) :
    minpoly K a = reducedCharpoly K A a := by
  have hd := reducedCharpoly_dvd_pow_deg a (q := minpoly K a) (by
    rw [minpoly.aeval]
    exact .zero)
  exact eq_of_monic_of_associated (minpoly.monic (.of_finite K a)) (monic_reducedCharpoly a)
    (associated_of_dvd_dvd (minpoly.dvd K a (aeval_self_reducedCharpoly a)) (h.isRadical _ _ hd))

/-- If the reduced characteristic polynomial of `a` is squarefree, for example separable, then
`K[a]` has dimension `deg K A`. -/
theorem finrank_adjoin_singleton_eq_deg {a : A} (h : Squarefree (reducedCharpoly K A a)) :
    finrank K (Algebra.adjoin K {a}) = deg K A := by
  rw [finrank_adjoin_singleton_eq_natDegree_minpoly (.of_finite K a), minpoly_eq_reducedCharpoly h,
    natDegree_reducedCharpoly]

/-- The matrix of `a` in a splitting of `A` has nonzero discriminant exactly when the reduced
characteristic polynomial of `a` is separable. -/
theorem discr_ne_zero_iff_separable_reducedCharpoly {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] [DecidableEq m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L) (a : A) :
    (e (1 ⊗ₜ a)).discr ≠ 0 ↔ (reducedCharpoly K A a).Separable := by
  rw [Matrix.discr_ne_zero_iff, ← map_reducedCharpoly, separable_map]

variable (K A)

private theorem exists_separable_reducedCharpoly_of_infinite [Infinite K] :
    ∃ a : A, (reducedCharpoly K A a).Separable := by
  let L := SeparableClosure K
  let e : L ⊗[K] A ≃ₐ[L] _ := sepClosureSplitting K A
  -- A diagonal matrix with distinct entries has nonzero discriminant.
  have : Infinite L := .of_injective _ (algebraMap K L).injective
  let d := Infinite.natEmbedding L
  let M : Matrix (Fin (deg K A)) (Fin (deg K A)) L := Matrix.diagonal fun i ↦ d i
  have hM : M.discr ≠ 0 :=
    Matrix.discr_diagonal_ne_zero_iff.2 (d.injective.comp Fin.val_injective)
  -- The discriminant on `L ⊗[K] A` is a polynomial `D` in the coordinates of a basis of `A`.
  let b := finBasis K A
  let bL := b.baseChange L
  obtain ⟨D, hD⟩ := Matrix.exists_eval_eq_linearMap_discr
    (0 : Matrix (Fin (deg K A)) (Fin (deg K A)) L)
    (e.toLinearMap ∘ₗ bL.equivFun.symm.toLinearMap) LinearMap.id
  have hD0 : D ≠ 0 := by
    rintro rfl
    refine hM ?_
    have := hD (bL.equivFun (e.symm M))
    simpa using this.symm
  -- If `D` vanished at all points with coordinates in the infinite field `K`, it would be zero.
  by_contra! h
  refine hD0 (MvPolynomial.funext_set (fun _ ↦ Set.range (algebraMap K L))
    (fun _ ↦ Set.infinite_range_of_injective (algebraMap K L).injective) fun x hx ↦ ?_)
  choose y hy using fun i ↦ hx i trivial
  obtain rfl : algebraMap K L ∘ y = x := funext hy
  have hy' : bL.equivFun.symm (algebraMap K L ∘ y) = 1 ⊗ₜ b.equivFun.symm y := by
    simp [bL, Basis.equivFun_symm_apply, TensorProduct.tmul_sum]
  have := not_imp_comm.1 (discr_ne_zero_iff_separable_reducedCharpoly e _).1
    (h (b.equivFun.symm y))
  rw [hD, map_zero]
  simpa [hy'] using this

/-- **Existence of regular semisimple elements.** A central simple algebra over any field, finite
or infinite, has an element with separable reduced characteristic polynomial. -/
theorem exists_separable_reducedCharpoly : ∃ a : A, (reducedCharpoly K A a).Separable := by
  cases finite_or_infinite K
  · obtain ⟨e⟩ := (isSplittingField_self_of_finite K A).nonempty_algEquiv_matrix_deg
    let e' := (Algebra.TensorProduct.lid K A).symm.trans e
    obtain ⟨p, hp, hirr, hdeg⟩ := exists_monic_irreducible_natDegree_eq K (deg K A) (deg_pos K A)
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (deg K A)) (Fin (deg K A)) K, M.charpoly = p := by
      rw [← hdeg]
      exact ⟨_, charpoly_companion hp⟩
    exact ⟨e'.symm M, by
      rw [reducedCharpoly_eq_charpoly e', AlgEquiv.apply_symm_apply, hM]
      exact PerfectField.separable_of_irreducible hirr⟩
  · exact exists_separable_reducedCharpoly_of_infinite K A

end TauCeti.Algebra
