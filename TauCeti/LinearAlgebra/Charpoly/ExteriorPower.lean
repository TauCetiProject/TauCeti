/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Compound

/-!
# The characteristic polynomial of an exterior power

Let `f` be an endomorphism of a finite free module `M` over a commutative ring `R`, and `r` a
natural number. After mapping to a field `Ω` over which the characteristic polynomial of `f`
splits, for instance an algebraically closed one, the characteristic polynomial of
`exteriorPower.map r f` on `⋀[R]^r M` is `∏ (X - ∏_{i ∈ S} αᵢ)`, the product running over the
`r`-element sub-multisets `S` of the roots `α` of the characteristic polynomial of `f` in `Ω`. So
if `α₁, …, α_d` are the eigenvalues of `f`, listed with multiplicity, the eigenvalues of `⋀ʳ f`
are the products `∏_{i ∈ I} αᵢ` over the `r`-element sets `I ⊆ {1, …, d}` of positions, each
counted once. In particular `⋀⁰ f` has the sole eigenvalue `1`, `⋀ᵈ f` has the sole eigenvalue
`det f`, and `⋀ʳ M = 0` for `r > d`.

In bases of `M`, the matrix of `⋀ʳ f` is the `r`-th compound matrix of the matrix of `f`, so this
is `Matrix.map_charpoly_compound`, proved by Schur triangularization.

Since the characteristic polynomial of `⋀ʳ f` is determined by that of `f`
(`Matrix.charpoly_compound_eq_companion`), integrality of characteristic polynomials passes to
exterior powers: if that of `f` is the image of a polynomial over a ring `S` with an algebra map
`S → R`, so is that of `⋀ʳ f`. Indeed it is the image of the characteristic polynomial of the
compound matrix of the companion matrix of that polynomial over `S`. This follows
`LinearMap.charpoly_tensorProduct_mem_lifts` for tensor products, in
`TauCeti.LinearAlgebra.Charpoly.TensorProduct`.

## Main results

* `LinearMap.charpoly_exteriorPower_map_of_splits`: over a field where the characteristic
  polynomial of `f` splits, that of `⋀ʳ f` is the product of the `X - ∏ S` over the `r`-element
  sub-multisets `S` of its roots.
* `LinearMap.map_charpoly_exteriorPower_map`: the same after mapping to a field over which the
  characteristic polynomial of `f` splits, over any commutative ring.
* `LinearMap.aroots_charpoly_exteriorPower_map`: the roots of the characteristic polynomial of
  `⋀ʳ f` in such a field are the products of the `r`-element sub-multisets of those of `f`.
* `LinearMap.charpoly_exteriorPower_map_mem_lifts`: if the characteristic polynomial of `f` comes
  from `S[X]`, so does that of `⋀ʳ f`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.5, proof of (1.5.3).
* J. S. Milne, *Abelian Varieties*, version 2.00 (2008), Chapter II, Corollary 1.5 and
  Remark 1.6(a).
-/

public section

open Module Polynomial

namespace LinearMap

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over a field where the characteristic polynomial of `f` splits, the characteristic polynomial
of `⋀ʳ f` is the product of the `X - C S.prod` over the `r`-element sub-multisets `S` of the roots
of that of `f`, counted with multiplicity. -/
theorem charpoly_exteriorPower_map_of_splits {f : V →ₗ[K] V} (hf : f.charpoly.Splits) (r : ℕ) :
    (exteriorPower.map r f).charpoly =
      (((f.charpoly.roots.powersetCard r).map Multiset.prod).map (X - C ·)).prod := by
  let b := Module.finBasis K V
  rw [← charpoly_toMatrix _ (b.exteriorPower r), b.toMatrix_exteriorPower_map_eq_compound b]
  rw [← charpoly_toMatrix f b] at hf ⊢
  exact Matrix.charpoly_compound_of_splits hf r

end Field

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] {Ω : Type*} [Field Ω] [Algebra R Ω] {f : M →ₗ[R] M}

/-- After mapping to a field `Ω` over which the characteristic polynomial of `f` splits, the
characteristic polynomial of `⋀ʳ f` is the product of the `X - C S.prod` over the `r`-element
sub-multisets `S` of the roots in `Ω` of that of `f`, counted with multiplicity. -/
theorem map_charpoly_exteriorPower_map (hf : (f.charpoly.map (algebraMap R Ω)).Splits) (r : ℕ) :
    (exteriorPower.map r f).charpoly.map (algebraMap R Ω) =
      ((((f.charpoly.aroots Ω).powersetCard r).map Multiset.prod).map (X - C ·)).prod := by
  have := (algebraMap R Ω).domain_nontrivial
  let b := Module.finBasis R M
  rw [← charpoly_toMatrix _ (b.exteriorPower r), b.toMatrix_exteriorPower_map_eq_compound b,
    aroots_def]
  rw [← charpoly_toMatrix f b] at hf ⊢
  exact Matrix.map_charpoly_compound _ hf r

/-- The roots in a field `Ω`, over which the characteristic polynomial of `f` splits, of the
characteristic polynomial of `⋀ʳ f` are the products of the `r`-element sub-multisets of the roots
of that of `f`, counted with multiplicity. -/
theorem aroots_charpoly_exteriorPower_map (hf : (f.charpoly.map (algebraMap R Ω)).Splits)
    (r : ℕ) :
    (exteriorPower.map r f).charpoly.aroots Ω =
      ((f.charpoly.aroots Ω).powersetCard r).map Multiset.prod := by
  rw [aroots_def, map_charpoly_exteriorPower_map hf, roots_multiset_prod_X_sub_C]

/-- If the characteristic polynomial of `f` is the image of a polynomial over a commutative ring
`S` with an algebra map `S → R`, so is that of `⋀ʳ f`. -/
theorem charpoly_exteriorPower_map_mem_lifts {S : Type*} [CommRing S] [Algebra S R]
    (hf : f.charpoly ∈ lifts (algebraMap S R)) (r : ℕ) :
    (exteriorPower.map r f).charpoly ∈ lifts (algebraMap S R) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨P, hP, -, hPm⟩ := lifts_and_natDegree_eq_and_monic hf f.charpoly_monic
  let b := Module.finBasis R M
  rw [← charpoly_toMatrix f b] at hP
  -- The compound matrix of the companion matrix of `P` has the right charpoly.
  refine ⟨(P.companion.compound r).charpoly, ?_⟩
  rw [coe_mapRingHom, ← charpoly_toMatrix _ (b.exteriorPower r),
    b.toMatrix_exteriorPower_map_eq_compound b,
    Matrix.charpoly_compound_eq_map_companion _ hPm hP.symm]

end CommRing

end LinearMap

section Examples

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {f : V →ₗ[K] V}

/- Check: in degree zero the sole eigenvalue is `1`. -/
example (hf : f.charpoly.Splits) : (exteriorPower.map 0 f).charpoly = X - 1 := by
  simp [LinearMap.charpoly_exteriorPower_map_of_splits hf]

/- Check: in the top degree `dim V` the sole eigenvalue is the determinant. -/
example (hf : f.charpoly.Splits) :
    (exteriorPower.map (finrank K V) f).charpoly = X - C (LinearMap.det f) := by
  rw [LinearMap.charpoly_exteriorPower_map_of_splits hf, ← f.charpoly_natDegree,
    hf.natDegree_eq_card_roots, Multiset.powersetCard_self,
    Module.End.det_eq_prod_roots_charpoly_of_splits hf]
  simp

/- Check: above the top degree there are no eigenvalues. -/
example (hf : f.charpoly.Splits) {r : ℕ} (hr : finrank K V < r) :
    (exteriorPower.map r f).charpoly = 1 := by
  rw [LinearMap.charpoly_exteriorPower_map_of_splits hf, Multiset.powersetCard_eq_empty]
  · simp
  · rwa [← hf.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]

end Examples
