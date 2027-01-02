/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.Zeros
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.Algebra.MvPolynomial.Laurent.KrullDimension
import TauCeti.Algebra.MvPolynomial.Laurent.Newton.LatticeMap
import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl
import TauCeti.Analysis.Convex.Polyhedron.PrimitiveNormal
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Matrix.DotProduct
import TauCeti.RingTheory.KrullDimension.Presentation

/-!
# Face systems of Laurent systems

Let `f = (f_j)_{j ∈ ι}` be a system of Laurent polynomials in finitely many variables `K`, and let
`P = ∑ⱼ NP(f_j)` be the Minkowski sum of their Newton polytopes. This file studies systems
satisfying the following condition on their behaviour at infinity: for every nonzero weight `ν` for
which the lower face `lowerFace ν P` has codimension at least two in `ℝ^K`, the initial forms
`initialForm ν (f_j)` have no common zero on the torus. For as many equations as variables minus
one, this is part of proper non-degeneracy (`TauCeti.LaurentRing.IsProperlyNondegenerate`), and over
an algebraically closed field it holds for generic coefficients on fixed nonempty finite supports.

The only weights at which such a system has zeros at infinity are then those with a lower face of
codimension one: up to positive multiples, the finitely many normals of the facets of `P` if `P` has
full dimension, or the two normals of its hyperplane if it has codimension one. Over an
algebraically closed field the common zero set of the system on the torus has dimension at most
one, and each **face system**, the initial system for a primitive weight `ν` written in one variable
less through a completion of `ν` to a nonsingular matrix, is non-degenerate, so it has finitely
many zeros.

Face systems enter the facet formula for root counts, which is not proved here. That formula is for
a system of `n` equations `f₁, …, fₙ` in `n + 1` variables and for completions of `ν` to a
*unimodular* matrix (determinant `±1`), with all zeros counted with multiplicity. For a further
Laurent polynomial `f₀` such that the initial forms of `f₀, …, fₙ` have no common zero for any
nonzero weight, it says that the number of common zeros of `f₀, …, fₙ` is minus the sum over the
primitive weights `ν` of the least weight of `f₀` for `ν` times the number of zeros of the face
system for `ν`. For a general nonsingular completion the face system and its number of zeros depend
on the completion. Non-degeneracy and the finiteness statements hold for all of them.

## Main results

* `TauCeti.LaurentRing.isBKKNondegenerate_mapDomain_latticeMap_initialForm`: the face systems are
  non-degenerate.
* `TauCeti.LaurentRing.finite_setOf_isPrimitive_and_exists_aeval_initialForm_eq_zero`: only
  finitely many primitive weights have an initial system with a common zero.
* `TauCeti.LaurentRing.finite_setOf_isPrimitive_and_torusRootCount_ne_zero`: for a fixed choice of
  an integer matrix for each primitive weight, only finitely many primitive weights give an initial
  system with a nonzero root count after the substitution.
* `TauCeti.LaurentRing.ringKrullDim_quotient_span_range_le_one` and
  `TauCeti.LaurentRing.ringKrullDim_quotient_eq_one_of_mem_minimalPrimes`: the common zero set has
  dimension at most one, and with fewer equations than variables all its components are curves.
* `TauCeti.LaurentRing.isBKKNondegenerate_of_lowerFace`: if a subsystem satisfies the condition and
  the initial forms of the whole system have no common zero for the nonzero weights with a lower
  face of codimension one for the subsystem, then the whole system is non-degenerate.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  Proposition 3.20 and Claim 3.21.1 of arXiv version 1 (Proposition VII.26 and Claim VII.27.1 of
  version 5).
-/

public section

open AddMonoidAlgebra Matrix Module
open scoped Pointwise

namespace TauCeti.LaurentRing

/-! ### The face systems -/

section CommSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- **Face systems are non-degenerate.** Let `f` be a system of Laurent polynomials in `n + 1`
variables whose initial forms have no common zero for the nonzero weights with a lower face of
dimension less than `n` on the Minkowski sum of the Newton polytopes. If `ν` is completed by the
rows `A` to a nonsingular matrix, the initial system for `ν`, written in `n` variables through `A`,
is non-degenerate. -/
theorem isBKKNondegenerate_mapDomain_latticeMap_initialForm {n : ℕ}
    {f : ι → LaurentRing R (Fin (n + 1))} {ν : Fin (n + 1) → ℤ} {A : Fin n → Fin (n + 1) → ℤ}
    (hA : (Matrix.of (Fin.cons ν A : Fin (n + 1) → Fin (n + 1) → ℤ)).det ≠ 0)
    (hf : ∀ w : Fin (n + 1) → ℤ, w ≠ 0 →
      finrank ℝ (vectorSpan ℝ (lowerFace w (∑ j, AddMonoidAlgebra.newtonPolytope (f j)))) < n →
      ¬∃ x : Fin (n + 1) → Rˣ, ∀ j, aeval x (initialForm w (f j)) = 0) :
    IsBKKNondegenerate fun j ↦ mapDomain (latticeMap A) (initialForm ν (f j)) := by
  refine isBKKNondegenerate_iff.2 fun μ hμ x ↦ ?_
  by_contra! hx
  -- For large `N`, the initial forms of the face system for `μ` are initial forms of `f` for
  -- the weight `w = N ν + μ * A`.
  obtain ⟨N, hN⟩ := (Filter.eventually_all.2 fun j ↦
    eventually_initialForm_nsmul_add_eq ν (μ ᵥ* Matrix.of A) (f j)).exists
  set w := N • ν + μ ᵥ* Matrix.of A
  have hw : w ≠ 0 := fun h ↦ hμ <| by
    have hvec : (Fin.cons (N : ℤ) μ : Fin (n + 1) → ℤ) ᵥ*
        Matrix.of (Fin.cons ν A : Fin (n + 1) → Fin (n + 1) → ℤ) = 0 := by
      rw [← h]
      ext i
      simp [w, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
    exact funext fun l ↦ congrFun (Matrix.eq_zero_of_vecMul_eq_zero hA hvec) l.succ
  -- The matrix `A` preserves the dimension of the lower face for `w` and maps it into a hyperplane
  -- on which the weight for `μ` is constant, so that dimension is less than `n`.
  have hface : lowerFace w (∑ j, AddMonoidAlgebra.newtonPolytope (f j)) =
      lowerFace (μ ᵥ* Matrix.of A)
        (lowerFace ν (∑ j, AddMonoidAlgebra.newtonPolytope (f j))) := by
    simp [hN]
  refine hf w hw ?_ ⟨fun i ↦ ∏ l, x l ^ A l i, fun j ↦ ?_⟩
  · rw [hface, ← finrank_vectorSpan_image_realLatticeMap hA lowerFace_subset,
      ← lowerFace_image_realLatticeMap]
    simpa using finrank_vectorSpan_lowerFace_lt hμ
      (realLatticeMap A '' lowerFace ν (∑ j, AddMonoidAlgebra.newtonPolytope (f j)))
  · rw [hN, ← aeval_mapDomain_latticeMap, ← initialForm_mapDomain_latticeMap
      (injOn_latticeMap_support_initialForm hA (f j))]
    exact hx j

variable {K : Type*} [Fintype K] {f : ι → LaurentRing R K}

/-- If the initial forms of a system have no common zero for the nonzero weights with a lower face
of codimension at least two on the Minkowski sum of the Newton polytopes, then they have a common
zero only for finitely many primitive weights. -/
theorem finite_setOf_isPrimitive_and_exists_aeval_initialForm_eq_zero
    (hf : ∀ ν : K → ℤ, ν ≠ 0 →
      finrank ℝ (vectorSpan ℝ (lowerFace ν (∑ j, AddMonoidAlgebra.newtonPolytope (f j)))) + 1 <
        Fintype.card K →
      ¬∃ x : K → Rˣ, ∀ j, aeval x (initialForm ν (f j)) = 0) :
    {ν : K → ℤ | IsPrimitive ν ∧ ∃ x : K → Rˣ, ∀ j, aeval x (initialForm ν (f j)) = 0}.Finite := by
  have hP : IsConvexPolyhedron (∑ j, AddMonoidAlgebra.newtonPolytope (f j)) := by
    simp only [AddMonoidAlgebra.newtonPolytope_def, ← convexHull_sum]
    refine Set.Finite.isConvexPolyhedron_convexHull ?_
    exact Finset.sum_induction _ Set.Finite (fun _ _ ↦ Set.Finite.add) Set.finite_zero
      fun j _ ↦ (Finset.finite_toSet _).image _
  refine hP.finite_setOf_finrank_vectorSpan_lowerFace_add_one_eq.subset fun ν ⟨hν, hx⟩ ↦ ⟨hν, ?_⟩
  have hlt := finrank_vectorSpan_lowerFace_lt hν.ne_zero
    (∑ j, AddMonoidAlgebra.newtonPolytope (f j))
  exact le_antisymm hlt (not_lt.1 fun h ↦ hf ν hν.ne_zero h hx)

end CommSemiring

/-- Let `f` be a system of Laurent polynomials whose initial forms have no common zero for the
nonzero weights with a lower face of codimension at least two on the Minkowski sum of the Newton
polytopes. For a fixed choice of integer matrices `A ν`, only for finitely many primitive weights
`ν` does the initial system, rewritten through `A ν`, have a nonzero root count. -/
theorem finite_setOf_isPrimitive_and_torusRootCount_ne_zero {k ι K K' : Type*} [Field k] [Fintype ι]
    [Fintype K] [Finite K'] {f : ι → LaurentRing k K} (A : (K → ℤ) → K' → K → ℤ)
    (hf : ∀ ν : K → ℤ, ν ≠ 0 →
      finrank ℝ (vectorSpan ℝ (lowerFace ν (∑ j, AddMonoidAlgebra.newtonPolytope (f j)))) + 1 <
        Fintype.card K →
      ¬∃ x : K → kˣ, ∀ j, aeval x (initialForm ν (f j)) = 0) :
    {ν | IsPrimitive ν ∧
      torusRootCount (fun j ↦ mapDomain (latticeMap (A ν)) (initialForm ν (f j))) ≠ 0}.Finite := by
  have := Fintype.ofFinite K'
  refine (finite_setOf_isPrimitive_and_exists_aeval_initialForm_eq_zero hf).subset
    fun ν ⟨hν, hne⟩ ↦ ⟨hν, ?_⟩
  rw [Ne, torusRootCount_eq_zero_iff, not_not] at hne
  obtain ⟨x, hx⟩ := hne
  exact ⟨_, fun j ↦ (aeval_mapDomain_latticeMap (A ν) x _).symm.trans (hx j)⟩

/-! ### The dimension of the zero set -/

section Dimension

variable {k ι K : Type*} [Field k] [IsAlgClosed k]

/-- Let the initial forms of a system have no common zero for the nonzero weights with a lower face
of codimension at least two on the Minkowski sum of the Newton polytopes. If the exponent `β` has
nonzero weight for every primitive `ν` at which they have a common zero, then the system has
finitely many common zeros in each level set `x^β = c`. -/
private theorem finite_setOf_aeval_eq_zero_and_aeval_single_eq [Finite K] {f : ι → LaurentRing k K}
    {β : K →₀ ℤ}
    (hβ : ∀ ν : K → ℤ, IsPrimitive ν →
      (∃ x : K → kˣ, ∀ j, aeval x (initialForm ν (f j)) = 0) → Finsupp.weight ν β ≠ 0) (c : k) :
    {x : K → kˣ | ∀ o : Option ι,
      aeval x (o.elim (single β 1 - algebraMap k (LaurentRing k K) c) f) = 0}.Finite := by
  by_contra h
  obtain ⟨φ, hφ, hw⟩ := exists_branchWeight_ne_zero_of_infinite h
  -- The branch sends `x^β` to a constant, so `β` has weight `0` for the weight of the branch.
  have hwβ : Finsupp.weight (branchWeight φ) β = 0 := by
    have hβc : φ (single β 1) = φ (algebraMap k _ c) := by
      simpa only [Option.elim_none, map_sub, sub_eq_zero] using hφ none
    rw [← order_apply_single_one, hβc, AlgHom.commutes, HahnSeries.algebraMap_apply']
    by_cases hc : c = 0 <;> simp [hc]
  -- That weight is a positive multiple of a primitive one, with the same initial forms.
  obtain ⟨d, ν, hd, hν, hdν⟩ := exists_eq_zsmul_isPrimitive hw
  refine hβ ν hν ⟨branchLeadingCoeff φ, fun j ↦ ?_⟩ ?_
  · rw [← initialForm_zsmul_left hd, ← hdν]
    exact aeval_initialForm_eq_zero_of_apply_eq_zero φ (hφ (some j))
  · rwa [hdν, Finsupp.weight_smul_left, smul_eq_mul, mul_eq_zero_iff_left hd.ne'] at hwβ

/-- **The zero set is at most a curve.** Let the initial forms of a system have no common zero for
the nonzero weights with a lower face of codimension at least two on the Minkowski sum of the Newton
polytopes. Then the zero set of the system on the torus has dimension at most one. -/
theorem ringKrullDim_quotient_span_range_le_one [Fintype ι] [Fintype K] {f : ι → LaurentRing k K}
    (hf : ∀ ν : K → ℤ, ν ≠ 0 →
      finrank ℝ (vectorSpan ℝ (lowerFace ν (∑ j, AddMonoidAlgebra.newtonPolytope (f j)))) + 1 <
        Fintype.card K →
      ¬∃ x : K → kˣ, ∀ j, aeval x (initialForm ν (f j)) = 0) :
    ringKrullDim (LaurentRing k K ⧸ Ideal.span (Set.range f)) ≤ 1 := by
  have : IsNoetherianRing (LaurentRing k K) := Algebra.FiniteType.isNoetherianRing k _
  set I := Ideal.span (Set.range f)
  -- Choose a monomial `x^β` which is not constant on any branch of the zero set at infinity.
  have hfin := finite_setOf_isPrimitive_and_exists_aeval_initialForm_eq_zero hf
  obtain ⟨b, hb⟩ := hfin.toFinset.exists_forall_dotProduct_ne_zero fun ν hν ↦
    (hfin.mem_toFinset.1 hν).1.ne_zero
  set β : K →₀ ℤ := Finsupp.equivFunOnFinite.symm b
  have hβ (ν : K → ℤ) (hν : IsPrimitive ν)
      (hx : ∃ x : K → kˣ, ∀ j, aeval x (initialForm ν (f j)) = 0) : Finsupp.weight ν β ≠ 0 := by
    simpa [β, Finsupp.weight_eq_sum, dotProduct] using
      hb ν (hfin.mem_toFinset.2 ⟨hν, hx⟩)
  refine (ringKrullDim_le_iff_isMaximal_height_le 1).2 fun M hM ↦ ?_
  have := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (K := M)
  obtain ⟨s, hs⟩ := exists_eq_torusIdeal_of_isMaximal (M.comap (Ideal.Quotient.mk I))
  have hIs : ∀ j, aeval s (f j) = 0 := span_range_le_torusIdeal_iff.1 <| by
    rw [← hs, ← Ideal.map_le_iff_le_comap, Ideal.map_quotient_self]
    exact bot_le
  -- The point `s` is isolated in its level set of `x^β`, so its ideal is minimal over `I` and one
  -- further equation, and Krull's principal ideal theorem applies.
  let p : LaurentRing k K := single β 1 - algebraMap k _ (aeval s (single β 1))
  have hmin := torusIdeal_mem_minimalPrimes (f := fun o : Option ι ↦ o.elim p f) (x := s)
    (finite_setOf_aeval_eq_zero_and_aeval_single_eq hβ (aeval s (single β 1))) fun o ↦ by
      cases o with
      | none => simp [p]
      | some j => exact hIs j
  have hspan : Ideal.span (Set.range fun o : Option ι ↦ o.elim p f) = I ⊔ Ideal.span {p} := by
    rw [Option.range_elim, Set.insert_eq, Ideal.span_union, sup_comm]
  rw [hspan, ← hs] at hmin
  have h := Ideal.map_height_le_one_of_mem_minimalPrimes hmin
  rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at h
  exact_mod_cast h

/-- **The components of the zero set are curves.** Let the initial forms of a system of fewer
equations than variables have no common zero for the nonzero weights with a lower face of
codimension at least two on the Minkowski sum of the Newton polytopes. Then every minimal prime over
the ideal of the system has a quotient of dimension one. -/
theorem ringKrullDim_quotient_eq_one_of_mem_minimalPrimes [Fintype ι] [Fintype K]
    {f : ι → LaurentRing k K} (hι : Fintype.card ι < Fintype.card K)
    (hf : ∀ ν : K → ℤ, ν ≠ 0 →
      finrank ℝ (vectorSpan ℝ (lowerFace ν (∑ j, AddMonoidAlgebra.newtonPolytope (f j)))) + 1 <
        Fintype.card K →
      ¬∃ x : K → kˣ, ∀ j, aeval x (initialForm ν (f j)) = 0)
    {q : Ideal (LaurentRing k K)} (hq : q ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    ringKrullDim (LaurentRing k K ⧸ q) = 1 := by
  refine le_antisymm ((ringKrullDim_le_of_surjective (Ideal.Quotient.factor hq.le)
    (Ideal.Quotient.factor_surjective hq.le)).trans
      (ringKrullDim_quotient_span_range_le_one hf)) ?_
  -- Each of the `card ι` equations lowers the dimension `card K` by at most one.
  have h := ringKrullDim_le_ringKrullDim_quotient_add_of_mem_minimalPrimes_span_range k hq
  rw [ringKrullDim_eq_natCard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  have hle : (1 : WithBot ℕ∞) + Fintype.card ι ≤
      ringKrullDim (LaurentRing k K ⧸ q) + Fintype.card ι :=
    le_trans (by exact_mod_cast (Nat.add_comm _ _).trans_le hι) h
  exact ENat.WithBot.add_le_add_natCast_right_iff.1 hle

end Dimension

/-! ### Adding equations -/

/-- Let `f` be a system of Laurent polynomials and let `P` be the Minkowski sum of the Newton
polytopes of a finite subsystem `f ∘ e`. The system `f` is non-degenerate if the initial forms of
the subsystem have no common zero for the nonzero weights with a lower face of `P` of codimension at
least two, and those of `f` have none for the nonzero weights with a lower face of `P` of
codimension one. -/
theorem isBKKNondegenerate_of_lowerFace {R K ι ι' : Type*} [CommSemiring R] [Fintype K] [Fintype ι']
    {f : ι → LaurentRing R K} (e : ι' → ι)
    (h₁ : ∀ ν : K → ℤ, ν ≠ 0 →
      finrank ℝ (vectorSpan ℝ (lowerFace ν (∑ j, AddMonoidAlgebra.newtonPolytope (f (e j))))) + 1 <
        Fintype.card K →
      ¬∃ x : K → Rˣ, ∀ j, aeval x (initialForm ν (f (e j))) = 0)
    (h₂ : ∀ ν : K → ℤ, ν ≠ 0 →
      finrank ℝ (vectorSpan ℝ (lowerFace ν (∑ j, AddMonoidAlgebra.newtonPolytope (f (e j))))) + 1 =
        Fintype.card K →
      ¬∃ x : K → Rˣ, ∀ j, aeval x (initialForm ν (f j)) = 0) :
    IsBKKNondegenerate f := by
  refine isBKKNondegenerate_iff.2 fun ν hν x ↦ ?_
  by_contra! hx
  have hle := Nat.succ_le_of_lt <| finrank_vectorSpan_lowerFace_lt hν
    (∑ j, AddMonoidAlgebra.newtonPolytope (f (e j)))
  rcases hle.lt_or_eq with h | h
  · exact h₁ ν hν h ⟨x, fun j ↦ hx (e j)⟩
  · exact h₂ ν hν h ⟨x, hx⟩

end TauCeti.LaurentRing
