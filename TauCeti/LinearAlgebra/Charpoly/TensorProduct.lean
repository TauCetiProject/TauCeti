/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import TauCeti.LinearAlgebra.Matrix.Kronecker.Charpoly
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The characteristic polynomial of a tensor product

Let `f` and `g` be endomorphisms of finite free modules `M` and `N` over a commutative ring `R`.
After mapping to a field `Ω` over which the characteristic polynomials of `f` and `g` split, for
instance an algebraically closed one, the characteristic polynomial of `TensorProduct.map f g` on
`M ⊗[R] N` is `∏ (X - α * β)`, the product running over all pairs of a root `α` of the
characteristic polynomial of `f` and a root `β` of that of `g` in `Ω`, counted with multiplicity.
So the eigenvalues of `f ⊗ g` are the products `α * β`, with multiplicity.

In bases of `M` and `N`, the matrix of `f ⊗ g` is the Kronecker product of the matrices of `f` and
`g`, so this is `Matrix.map_charpoly_kronecker`, proved by Schur triangularization.

Since the characteristic polynomial of `f ⊗ g` is determined by those of `f` and `g`
(`Matrix.charpoly_kronecker_eq_companion`), integrality of characteristic polynomials passes to
tensor products: if those of `f` and `g` are images of polynomials over a ring `S` with an algebra
map `S → R`, so is that of `f ⊗ g`. Indeed it is the image of the characteristic polynomial of the
Kronecker product of the companion matrices of those polynomials over `S`.

## Main results

* `LinearMap.charpoly_tensorProduct_of_splits`: over a field where the characteristic
  polynomials of `f` and `g` split, that of `f ⊗ g` is the product of the `X - α * β` over pairs
  of roots.
* `LinearMap.map_charpoly_tensorProduct`: the same after mapping to a field over which both
  characteristic polynomials split, over any commutative ring.
* `LinearMap.aroots_charpoly_tensorProduct`: the roots of the characteristic polynomial of
  `f ⊗ g` in such a field are the products of those of `f` and `g`.
* `LinearMap.map_charpoly_tensorProduct_eq_prod`: if that of `g` becomes `∏ i ∈ s, (X - F i)`,
  that of `f ⊗ g` becomes the product of the `X - a F i` over the roots `a` of that of `f`.
* `LinearMap.charpoly_tensorProduct_mem_lifts`: if the characteristic polynomials of `f` and `g`
  come from `S[X]`, so does that of `f ⊗ g`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, Stabilités
  (1.2.5)(ii).
-/

public section

open Module Polynomial
open scoped Kronecker

namespace LinearMap

section Field

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Over a field where the characteristic polynomials of `f` and `g` split, the characteristic
polynomial of `f ⊗ g` is the product of the `X - C (α * β)` over all pairs of a root `α` of that
of `f` and a root `β` of that of `g`, counted with multiplicity. -/
theorem charpoly_tensorProduct_of_splits {f : V →ₗ[K] V} {g : W →ₗ[K] W}
    (hf : f.charpoly.Splits) (hg : g.charpoly.Splits) :
    (TensorProduct.map f g).charpoly =
      (((f.charpoly.roots ×ˢ g.charpoly.roots).map fun x ↦ x.1 * x.2).map (X - C ·)).prod := by
  let b := Module.finBasis K V
  let e := Module.finBasis K W
  rw [← charpoly_toMatrix _ (b.tensorProduct e), TensorProduct.toMatrix_map]
  rw [← charpoly_toMatrix f b] at hf ⊢
  rw [← charpoly_toMatrix g e] at hg ⊢
  exact Matrix.charpoly_kronecker_of_splits hf hg

end Field

section CommRing

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
  {Ω : Type*} [Field Ω] [Algebra R Ω] {f : M →ₗ[R] M} {g : N →ₗ[R] N}

/-- After mapping to a field `Ω` over which the characteristic polynomials of `f` and `g` split,
the characteristic polynomial of `f ⊗ g` is the product of the `X - C (α * β)` over all pairs of a
root `α` in `Ω` of that of `f` and a root `β` in `Ω` of that of `g`, counted with multiplicity. -/
theorem map_charpoly_tensorProduct (hf : (f.charpoly.map (algebraMap R Ω)).Splits)
    (hg : (g.charpoly.map (algebraMap R Ω)).Splits) :
    (TensorProduct.map f g).charpoly.map (algebraMap R Ω) =
      (((f.charpoly.aroots Ω ×ˢ g.charpoly.aroots Ω).map fun x ↦ x.1 * x.2).map
        (X - C ·)).prod := by
  classical
  let b := Module.Free.chooseBasis R M
  let e := Module.Free.chooseBasis R N
  rw [← charpoly_toMatrix _ (b.tensorProduct e), TensorProduct.toMatrix_map, aroots_def,
    aroots_def]
  rw [← charpoly_toMatrix f b] at hf ⊢
  rw [← charpoly_toMatrix g e] at hg ⊢
  exact Matrix.map_charpoly_kronecker _ hf hg

/-- The roots in a field `Ω`, over which the characteristic polynomials of `f` and `g` split, of
the characteristic polynomial of `f ⊗ g` are the products `α * β` of a root `α` of that of `f` and
a root `β` of that of `g`, counted with multiplicity. -/
theorem aroots_charpoly_tensorProduct (hf : (f.charpoly.map (algebraMap R Ω)).Splits)
    (hg : (g.charpoly.map (algebraMap R Ω)).Splits) :
    (TensorProduct.map f g).charpoly.aroots Ω =
      (f.charpoly.aroots Ω ×ˢ g.charpoly.aroots Ω).map fun x ↦ x.1 * x.2 := by
  rw [aroots_def, map_charpoly_tensorProduct hf hg, roots_multiset_prod_X_sub_C]

/-- If the characteristic polynomial of `f` splits over a field `Ω` and that of `g` becomes the
product of the `X - F i` over a finite set `s`, then that of `f ⊗ g` becomes the product, over the
roots `a` of that of `f` counted with multiplicity, of the products of the `X - a F i`. -/
theorem map_charpoly_tensorProduct_eq_prod {ι : Type*} {s : Finset ι} {F : ι → Ω}
    (hf : (f.charpoly.map (algebraMap R Ω)).Splits)
    (hg : g.charpoly.map (algebraMap R Ω) = ∏ i ∈ s, (X - C (F i))) :
    (TensorProduct.map f g).charpoly.map (algebraMap R Ω) =
      ((f.charpoly.aroots Ω).map fun a ↦ ∏ i ∈ s, (X - C (a * F i))).prod := by
  rw [map_charpoly_tensorProduct hf (hg ▸ Splits.prod fun i _ ↦ Splits.X_sub_C (F i)),
    aroots_def g.charpoly, hg, roots_prod_X_sub_C_map]
  induction f.charpoly.aroots Ω using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.map_add, Multiset.prod_add, ih,
      Multiset.map_cons, Multiset.prod_cons]
    simp only [Multiset.map_map, Function.comp_apply, Finset.prod_map_val]

/-- If the characteristic polynomials of `f` and `g` are images of polynomials over a commutative
ring `S` with an algebra map `S → R`, so is that of `f ⊗ g`. -/
theorem charpoly_tensorProduct_mem_lifts {S : Type*} [CommRing S] [Algebra S R]
    (hf : f.charpoly ∈ lifts (algebraMap S R)) (hg : g.charpoly ∈ lifts (algebraMap S R)) :
    (TensorProduct.map f g).charpoly ∈ lifts (algebraMap S R) := by
  classical
  obtain ⟨P, hP, -, hPm⟩ := lifts_and_natDegree_eq_and_monic hf f.charpoly_monic
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic hg g.charpoly_monic
  let b := Module.Free.chooseBasis R M
  let e := Module.Free.chooseBasis R N
  rw [← charpoly_toMatrix f b] at hP
  rw [← charpoly_toMatrix g e] at hQ
  -- The Kronecker product of the companion matrices of `P` and `Q` has the right charpoly.
  refine ⟨(P.companion ⊗ₖ Q.companion).charpoly, ?_⟩
  rw [coe_mapRingHom, ← charpoly_toMatrix _ (b.tensorProduct e), TensorProduct.toMatrix_map,
    Matrix.charpoly_kronecker_eq_map_companion _ hPm hQm hP.symm hQ.symm]

end CommRing

end LinearMap
