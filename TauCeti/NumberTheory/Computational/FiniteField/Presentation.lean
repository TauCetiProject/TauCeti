/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.IsAdjoinRoot
public import TauCeti.FieldTheory.Finite.Irreducible.Rabin
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Exact presentations of finite fields

Let `F` be a finite field and `K` an `F`-algebra. A *finite-field presentation* of `K` over `F` is
the finite data `F[X]/(f) ≅ K` by which a computation names the elements of `K`: a polynomial
`f ∈ F[X]` certified monic irreducible by Rabin's conditions `Polynomial.RabinCriterion`, an
element `α ∈ K` with `f(α) = 0`, and the full-degree condition `[K : F] = deg f`.

Such data determine the `F`-algebra isomorphism `AdjoinRoot f ≃ₐ[F] K` sending the class of `X`
to `α`; its inverse sends `x ∈ K` to the class of `∑_{i < n} cᵢ Xⁱ`, where `(cᵢ)` are the
coordinates of `x` in the power basis `1, α, …, α ^ (n - 1)`. In particular `K` has
`|F| ^ deg f` elements, and `f` is the minimal polynomial of `α`, so a presentation is determined
by its root. Conversely every finite field extension `K` of `F` has a presentation, and when `K` is
a field every polynomial satisfying Rabin's conditions whose degree is `[K : F]` presents `K`.

## Main definitions

* `TauCeti.Computational.FiniteFieldPresentation F K`: a presentation of `K` over `F`.
* `TauCeti.Computational.FiniteFieldPresentation.equiv`: the isomorphism
  `AdjoinRoot f ≃ₐ[F] K` sending the class of `X` to `α`.
* `TauCeti.Computational.FiniteFieldPresentation.isAdjoinRootMonic`: `K` is obtained from `F` by
  adjoining the root `α` of `f`; this supplies the power basis `1, α, …, α ^ (n - 1)`.
* `TauCeti.Computational.FiniteFieldPresentation.adjoinRoot`: the presentation of `F[X]/(f)` by
  the class of `X`, for `f` satisfying Rabin's conditions.

## Main results

* `TauCeti.Computational.FiniteFieldPresentation.equiv_symm_apply`: the inverse isomorphism is
  read off from power-basis coordinates.
* `TauCeti.Computational.FiniteFieldPresentation.minpoly_root`: the presenting polynomial is the
  minimal polynomial of the root.
* `TauCeti.Computational.FiniteFieldPresentation.natCard_eq`: `|K| = |F| ^ deg f`.
* `TauCeti.Computational.FiniteFieldPresentation.exists_poly_eq`: every polynomial satisfying
  Rabin's conditions with degree `[K : F]` presents the finite field `K`.
* `TauCeti.Computational.FiniteFieldPresentation.nonempty_iff`: a field extension of `F` has a
  presentation exactly when it is finite-dimensional.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., Theorem 19.14
  and its proof, pp. 515–516, and §20.1, p. 523.
-/

public section

namespace TauCeti.Computational

open Polynomial

/-- A *presentation* of an `F`-algebra `K` over a finite field `F`: a polynomial `f ∈ F[X]`
satisfying Rabin's irreducibility conditions (in particular monic), a root `α ∈ K` of `f`, and the
full-degree condition `[K : F] = deg f`. It determines the isomorphism `AdjoinRoot f ≃ₐ[F] K`
sending the class of `X` to `α` (`FiniteFieldPresentation.equiv`). -/
structure FiniteFieldPresentation (F K : Type*) [Field F] [Finite F] [CommRing K] [Algebra F K]
    where
  /-- The presenting polynomial `f`. -/
  poly : F[X]
  /-- Rabin's conditions certify that `f` is monic and irreducible. -/
  rabinCriterion : RabinCriterion poly
  /-- The presented generator `α` of `K`. -/
  root : K
  /-- The generator is a root of `f`. -/
  aeval_root : aeval root poly = 0
  /-- The full-degree condition `[K : F] = deg f`. -/
  finrank_eq : Module.finrank F K = poly.natDegree

namespace FiniteFieldPresentation

variable {F K : Type*} [Field F] [Finite F] [CommRing K] [Algebra F K]
  (P : FiniteFieldPresentation F K)

/-- The presenting polynomial is monic. -/
theorem monic : P.poly.Monic :=
  P.rabinCriterion.monic

/-- The presenting polynomial is irreducible. -/
theorem irreducible : Irreducible P.poly :=
  (rabin_iff_irreducible _ P.monic).1 P.rabinCriterion

/-- A presented algebra is finite-dimensional. -/
theorem finite (P : FiniteFieldPresentation F K) : Module.Finite F K :=
  Module.finite_of_finrank_pos (P.finrank_eq ▸ P.rabinCriterion.natDegree_pos)

/-- A presented algebra is nontrivial. -/
theorem nontrivial (P : FiniteFieldPresentation F K) : Nontrivial K :=
  Module.nontrivial_of_finrank_pos (R := F) (P.finrank_eq ▸ P.rabinCriterion.natDegree_pos)

/-- The presenting polynomial is the minimal polynomial of the root. -/
theorem minpoly_root : minpoly F P.root = P.poly :=
  have := P.nontrivial
  (minpoly.eq_of_irreducible_of_monic P.irreducible P.aeval_root P.monic).symm

/-- Two presentations with the same root are equal: the polynomial is the minimal polynomial of
the root. -/
@[ext]
theorem ext {P Q : FiniteFieldPresentation F K} (h : P.root = Q.root) : P = Q := by
  have hpoly : P.poly = Q.poly := by rw [← P.minpoly_root, ← Q.minpoly_root, h]
  cases P
  cases Q
  simp_all

/-- The `F`-algebra map `F[X]/(f) →ₐ[F] K` sending the class of `X` to the root `α`. -/
noncomputable def toAlgHom : AdjoinRoot P.poly →ₐ[F] K :=
  AdjoinRoot.liftAlgHom P.poly (Algebra.ofId F K) P.root
    (by rw [Algebra.toRingHom_ofId, ← aeval_def, P.aeval_root])

@[simp]
theorem toAlgHom_mk (g : F[X]) : P.toAlgHom (AdjoinRoot.mk P.poly g) = aeval P.root g := by
  rw [toAlgHom, AdjoinRoot.liftAlgHom_mk, Algebra.toRingHom_ofId, aeval_def]

@[simp]
theorem toAlgHom_root : P.toAlgHom (AdjoinRoot.root P.poly) = P.root :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Under the full-degree condition, the map `F[X]/(f) → K` sending the class of `X` to `α` is
bijective. -/
theorem bijective_toAlgHom : Function.Bijective P.toAlgHom := by
  have := Fact.mk P.irreducible
  have := P.nontrivial
  have := P.finite
  have := P.monic.finite_adjoinRoot
  -- `F[X]/(f)` is a field, so the map is injective; both sides have dimension `deg f`.
  have hinj : Function.Injective P.toAlgHom := P.toAlgHom.toRingHom.injective
  refine ⟨hinj, ?_⟩
  have hdim : Module.finrank F (AdjoinRoot P.poly) = Module.finrank F K := by
    rw [(AdjoinRoot.powerBasis' P.monic).finrank, AdjoinRoot.powerBasis'_dim, P.finrank_eq]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := P.toAlgHom.toLinearMap)).1 hinj

/-- The `F`-algebra isomorphism `F[X]/(f) ≃ₐ[F] K` sending the class of `X` to the root `α`. -/
noncomputable def equiv : AdjoinRoot P.poly ≃ₐ[F] K :=
  AlgEquiv.ofBijective P.toAlgHom P.bijective_toAlgHom

@[simp]
theorem equiv_apply (x : AdjoinRoot P.poly) : P.equiv x = P.toAlgHom x :=
  (rfl)

/-- The isomorphism sends the class of a polynomial `g` to `g(α)`. -/
theorem equiv_mk (g : F[X]) : P.equiv (AdjoinRoot.mk P.poly g) = aeval P.root g := by
  simp

/-- The isomorphism sends the class of `X` to the root `α`. -/
theorem equiv_root : P.equiv (AdjoinRoot.root P.poly) = P.root := by
  simp

/-- The inverse isomorphism sends the root `α` to the class of `X`. -/
@[simp]
theorem equiv_symm_root : P.equiv.symm P.root = AdjoinRoot.root P.poly :=
  P.equiv.symm_apply_eq.2 P.equiv_root.symm

/-- A presentation exhibits `K` as obtained from `F` by adjoining the root `α` of the monic
polynomial `f`. This gives access to Mathlib's `IsAdjoinRootMonic` API, in particular the power
basis `1, α, …, α ^ (n - 1)` of `K` over `F`, where `n = deg f`. -/
noncomputable def isAdjoinRootMonic : IsAdjoinRootMonic K P.poly where
  __ := IsAdjoinRoot.ofAdjoinRootEquiv P.equiv
  monic := P.monic

@[simp]
theorem isAdjoinRootMonic_root : P.isAdjoinRootMonic.root = P.root := by
  simp [isAdjoinRootMonic]

/-- The inverse isomorphism is read off from power-basis coordinates: it sends `x ∈ K` to the
class of `∑_{i < n} cᵢ Xⁱ`, where `(cᵢ)` are the coordinates of `x` in the power basis
`1, α, …, α ^ (n - 1)`. -/
theorem equiv_symm_apply (x : K) :
    P.equiv.symm x = AdjoinRoot.mk P.poly
      (∑ i : Fin P.poly.natDegree, C (P.isAdjoinRootMonic.basis.repr x i) * X ^ (i : ℕ)) := by
  conv_lhs => rw [← P.isAdjoinRootMonic.basis.sum_repr x]
  simp [IsAdjoinRootMonic.basis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]

/-- A presented algebra has `|F| ^ deg f` elements. -/
theorem natCard_eq : Nat.card K = Nat.card F ^ P.poly.natDegree := by
  have := P.finite
  rw [Module.natCard_eq_pow_finrank (K := F), P.finrank_eq]

/-- For `f` satisfying Rabin's conditions, the class of `X` presents `F[X]/(f)`. -/
@[expose, simps poly root]
noncomputable def adjoinRoot {f : F[X]} (hf : RabinCriterion f) :
    FiniteFieldPresentation F (AdjoinRoot f) where
  poly := f
  rabinCriterion := hf
  root := AdjoinRoot.root f
  aeval_root := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  finrank_eq := by
    rw [(AdjoinRoot.powerBasis' hf.monic).finrank, AdjoinRoot.powerBasis'_dim]

/-- The isomorphism of the presentation of `F[X]/(f)` by the class of `X` is the identity. -/
@[simp]
theorem adjoinRoot_equiv {f : F[X]} (hf : RabinCriterion f) :
    (adjoinRoot hf).equiv = AlgEquiv.refl :=
  AlgEquiv.ext fun x => AdjoinRoot.induction_on f x fun g =>
    ((adjoinRoot hf).equiv_mk g).trans (AdjoinRoot.aeval_eq g)

section Field

variable {L : Type*} [Field L] [Algebra F L]

/-- Every polynomial `f` satisfying Rabin's conditions with `deg f = [L : F]` presents `L`: it has a
root in `L`. -/
theorem exists_poly_eq {f : F[X]} (hf : RabinCriterion f)
    (h : Module.finrank F L = f.natDegree) : ∃ P : FiniteFieldPresentation F L, P.poly = f := by
  have := Fact.mk ((rabin_iff_irreducible f hf.monic).1 hf)
  have := Module.finite_of_finrank_pos (h ▸ hf.natDegree_pos)
  have := Module.finite_of_finite F (M := L)
  -- An `F`-algebra map `F[X]/(f) → L` exists because the degrees agree, and it sends the class
  -- of `X` to a root of `f`.
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (K := AdjoinRoot f) (L := L)
    (by rw [(adjoinRoot hf).finrank_eq, h, adjoinRoot_poly])
  refine ⟨⟨f, hf, φ (AdjoinRoot.root f), ?_, h⟩, rfl⟩
  rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

/-- A field extension `L` of a finite field `F` has a presentation exactly when it is
finite-dimensional. A presentation of a finite extension comes from a primitive element and its
minimal polynomial. -/
theorem nonempty_iff : Nonempty (FiniteFieldPresentation F L) ↔ Module.Finite F L := by
  refine ⟨fun ⟨P⟩ => P.finite, fun _ => ?_⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_bot F L
  have hint : IsIntegral F α := .of_finite F α
  refine ⟨⟨minpoly F α, (rabin_iff_irreducible _ (minpoly.monic hint)).2 (minpoly.irreducible hint),
    α, minpoly.aeval F α, ?_⟩⟩
  rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top']

end Field

/-! ### Examples -/

/-- Over `ZMod 2`, the polynomial `X ^ 2 + X + 1` presents `GaloisField 2 2`; with `α` the
presented root, the class of `X + 1` is sent to `α + 1`, and `α ^ 2 = α + 1`. -/
example : ∃ P : FiniteFieldPresentation (ZMod 2) (GaloisField 2 2),
    P.poly = X ^ 2 + X + 1 ∧ P.equiv (AdjoinRoot.mk P.poly (X + 1)) = P.root + 1 ∧
      P.root ^ 2 = P.root + 1 := by
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  -- A quadratic without roots is irreducible.
  have hrabin : RabinCriterion (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
    refine (rabin_iff_irreducible _ (by monicity!)).2
      (irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x => ?_)
    simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide
  obtain ⟨P, hP⟩ := exists_poly_eq hrabin (by rw [GaloisField.finrank 2 two_ne_zero, hdeg])
  refine ⟨P, hP, by simp, ?_⟩
  have h := P.aeval_root
  rw [hP] at h
  simp only [map_add, map_pow, aeval_X, map_one] at h
  linear_combination h - (P.root + 1) * CharTwo.two_eq_zero (R := GaloisField 2 2)

/-- A finite field `F` is presented over itself by `X - a` with root `a`; the inverse isomorphism
sends `x` to the class of the constant `x`. -/
example {F : Type*} [Field F] [Finite F] (a x : F) :
    ∃ P : FiniteFieldPresentation F F, P.poly = X - C a ∧ P.root = a ∧
      P.equiv.symm x = AdjoinRoot.mk P.poly (C x) := by
  refine ⟨⟨X - C a, (rabin_iff_irreducible _ (monic_X_sub_C a)).2 (irreducible_X_sub_C a), a,
    by simp, by rw [Module.finrank_self, natDegree_X_sub_C]⟩, rfl, rfl, ?_⟩
  rw [AlgEquiv.symm_apply_eq, equiv_mk, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

end FiniteFieldPresentation

end TauCeti.Computational
