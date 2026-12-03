/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homology
import TauCeti.Algebra.Homology.ModuleCat.HopfTrace
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# The Lefschetz number of a map of a finite complex as a chain-level trace

Let `K` be a simplicial complex with finitely many faces and linearly ordered vertices, `k` a field
and `φ : |K| → |K|` a continuous map. Choose a subdivision of `K` in the following form: a complex
`L`, a homeomorphism `h : |L| ≃ₜ |K|` with a simplicial approximation `l : L → K`, and a chain map
`S : C(K) → C(L)` of ordered chains with `l_# ∘ S = 1`. For the `r`-fold barycentric subdivision,
`h` is the canonical homeomorphism `|sd^r K| ≃ₜ |K|`, `l` the composite of the last-vertex maps and
`S` the composite of the subdivision operators. If `a : L → K` is a simplicial approximation of
`φ ∘ h`, then the finite chain endomorphism `T = a_# ∘ S` of `C(K)` computes the Lefschetz number
of `φ`:

`∑ₙ (-1) ^ n tr (Tₙ : Cₙ(K; k) → Cₙ(K; k)) = L(φ)`

(`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation.`
`finsum_neg_one_pow_trace_eq_lefschetzNumber`).
For the ordered iterated subdivision `sd^r K`
(`AbstractSimplicialComplex.orderedIteratedBarycentricSubdivision`), with `S` the iterated
subdivision chain map `Sd^r` (`TauCeti.iteratedSubdivisionHomotopyEquiv`), this reads
`∑ₙ (-1) ^ n tr ((a_# ∘ Sd^r)ₙ) = L(φ)` for every simplicial approximation `a : sd^r K → K` of
`φ ∘ b_r`
(`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation.`
`finsum_neg_one_pow_trace_iteratedSubdivision_eq_lefschetzNumber`); such an `a` exists for all
large `r` (`AbstractSimplicialComplex.eventually_exists_isSimplicialApproximation_orderedIterated`).
Indeed `T` induces `φ_*` on homology
(`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation.`
`orderedSimplicialHomologyIsoSingularHomology_hom_naturality_comp`), so the traces of `T` on
homology are those of `φ_*`, and the Hopf trace formula
(`ChainComplex.sum_range_trace_f_eq_sum_range_trace_homologyMap`) equates the alternating sums of
the traces of `T` on chains and on homology.

This is the homological half of the proof of the Lefschetz fixed point theorem; the geometric half
compares the diagonal entries of `T`, which record how the simplices of `K` are carried into
themselves, with the fixed points of `φ`
(`TauCeti.AlgebraicTopology.Singular.LefschetzNumber.FixedPoint`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press 2002, Section 2.C, proof of
  Theorem 2C.3, pp. 179–180.
* J. R. Munkres, *Elements of Algebraic Topology*, Addison–Wesley 1984, §22.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti AbstractSimplicialComplex

universe u

namespace PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
  {l : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex}
  {h : Realization L ≃ₜ Realization K}

section CommRing

variable (R : Type u) [CommRing R]
  {S : orderedSimplicialChainComplex K R ⟶ orderedSimplicialChainComplex L R}

/-- Let `l : L → K` be a simplicial approximation of a homeomorphism `h : |L| ≃ₜ |K|`,
`S : C(K) → C(L)` a chain map with `l_# ∘ S = 1`, and `a : L → K` a simplicial approximation of
`φ ∘ h` for a continuous map `φ : |K| → |K|`. In every degree, the trace of the map induced on
ordered simplicial homology by the chain endomorphism `a_# ∘ S` is the trace of `φ_*` on singular
homology. -/
theorem trace_homologyMap_eq_trace_singularHomologyMap
    (hl : l.IsSimplicialApproximation h) (hS : S ≫ orderedSimplicialChainComplexMap R l = 𝟙 _)
    {a : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex}
    {φ : C(Realization K, Realization K)}
    (ha : a.IsSimplicialApproximation (φ.comp h.toContinuousMap)) (n : ℕ) :
    LinearMap.trace R _
        (HomologicalComplex.homologyMap (S ≫ orderedSimplicialChainComplexMap R a) n).hom =
      LinearMap.trace R _ (φ.singularHomologyMap R n) := by
  -- The two maps are conjugate through the identification of the homologies.
  have hT : HomologicalComplex.homologyMap (S ≫ orderedSimplicialChainComplexMap R a) n =
      (orderedSimplicialHomologyIsoSingularHomology K R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map (TopCat.ofHom φ) ≫
          (orderedSimplicialHomologyIsoSingularHomology K R n).inv := by
    rw [← hl.orderedSimplicialHomologyIsoSingularHomology_hom_naturality_comp_assoc R hS ha n,
      Iso.hom_inv_id, Category.comp_id]
  rw [hT, ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  exact ModuleCat.trace_hom_conj _ _

end CommRing

variable (k : Type u) [Field k]
  {S : orderedSimplicialChainComplex K k ⟶ orderedSimplicialChainComplex L k}

/-- **The Lefschetz number as the trace of a subdivided simplicial approximation.** Let `K` have
finitely many faces, let `l : L → K` be a simplicial approximation of a homeomorphism
`h : |L| ≃ₜ |K|` and `S : C(K) → C(L)` a chain map with `l_# ∘ S = 1`, and let `a : L → K` be a
simplicial approximation of `φ ∘ h` for a continuous map `φ : |K| → |K|`. Then the alternating sum
of the traces of the chain endomorphism `a_# ∘ S` of the ordered chains of `K` over a field `k` is
the Lefschetz number of `φ`. -/
theorem finsum_neg_one_pow_trace_eq_lefschetzNumber [Finite (TauCeti.SetLike.Face K)]
    (hl : l.IsSimplicialApproximation h) (hS : S ≫ orderedSimplicialChainComplexMap k l = 𝟙 _)
    {a : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex}
    {φ : C(Realization K, Realization K)}
    (ha : a.IsSimplicialApproximation (φ.comp h.toContinuousMap)) :
    ∑ᶠ n : ℕ, (-1 : k) ^ n *
        LinearMap.trace k _ ((S ≫ orderedSimplicialChainComplexMap k a).f n).hom =
      φ.lefschetzNumber k := by
  have htrace := hl.trace_homologyMap_eq_trace_singularHomologyMap k hS ha
  set T := S ≫ orderedSimplicialChainComplexMap k a
  -- The chains vanish above the largest number `N` of vertices of a face.
  have := Fintype.ofFinite (TauCeti.SetLike.Face K)
  set N := Finset.univ.sup fun σ : TauCeti.SetLike.Face K ↦ σ.val.card
  have hN (n : ℕ) (hn : N ≤ n) : IsZero ((orderedSimplicialChainComplex K k).X n) :=
    isZero_orderedSimplicialChainComplex_X k fun σ hσ ↦
      (Finset.le_sup (f := fun σ : TauCeti.SetLike.Face K ↦ σ.val.card)
        (Finset.mem_univ ⟨σ, hσ⟩)).trans hn
  have hfin (n : ℕ) : Module.Finite k ((orderedSimplicialChainComplex K k).X n) := by
    rw [orderedSimplicialChainComplex_X]
    infer_instance
  -- Above degree `N` the chains, hence the homology, vanish, and so do the traces and the terms
  -- of both alternating sums.
  have hsupport {t : ℕ → k} (ht : ∀ n, N ≤ n → t n = 0) :
      (Function.support fun n : ℕ ↦ (-1 : k) ^ n * t n) ⊆ Finset.range (N + 1) := fun n hn ↦ by
    by_contra h
    rw [Finset.coe_range, Set.mem_Iio, not_lt] at h
    exact hn (by simp only [ht n (by omega), mul_zero])
  rw [ContinuousMap.lefschetzNumber_def,
    finsum_eq_sum_of_support_subset _ (hsupport fun n hn ↦ (htrace n).symm.trans <|
      have : Subsingleton ((orderedSimplicialChainComplex K k).homology n) :=
        ModuleCat.isZero_iff_subsingleton.1 (ShortComplex.isZero_homology_of_isZero_X₂ _ (hN n hn))
      LinearMap.trace_eq_zero_of_subsingleton _),
    finsum_eq_sum_of_support_subset _ (hsupport fun n hn ↦
      have := ModuleCat.isZero_iff_subsingleton.1 (hN n hn)
      LinearMap.trace_eq_zero_of_subsingleton _),
    ChainComplex.sum_range_trace_f_eq_sum_range_trace_homologyMap T (fun i _ ↦ hfin i)
      ((hN (N + 1) N.le_succ).eq_of_src _ _)]
  simp only [htrace]

/-- **The Lefschetz number as the trace of a simplicial approximation after iterated
subdivision.** Let `K` have finitely many faces, `φ : |K| → |K|` be a continuous map and
`a : sd^r K → K` a simplicial approximation of `φ ∘ b_r`, where `sd^r K` is the ordered iterated
barycentric subdivision and `b_r : |sd^r K| ≃ₜ |K|` the canonical homeomorphism. Then the
alternating sum of the traces of the chain endomorphism `a_# ∘ Sd^r` of the ordered chains of `K`
over a field `k` is the Lefschetz number of `φ`. -/
theorem finsum_neg_one_pow_trace_iteratedSubdivision_eq_lefschetzNumber
    [Finite (TauCeti.SetLike.Face K)] {r : ℕ}
    {a : SimplicialMap (K.orderedIteratedBarycentricSubdivision r).2.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex}
    {φ : C(Realization K, Realization K)}
    (ha : a.IsSimplicialApproximation
      (φ.comp (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r).toContinuousMap)) :
    ∑ᶠ n : ℕ, (-1 : k) ^ n * LinearMap.trace k _
        (((iteratedSubdivisionHomotopyEquiv K k r).hom ≫
          orderedSimplicialChainComplexMap k a).f n).hom =
      φ.lefschetzNumber k :=
  (isSimplicialApproximation_iteratedLastVertexMap K r).finsum_neg_one_pow_trace_eq_lefschetzNumber
    k (ha := ha) <|
    iteratedSubdivisionHomotopyEquiv_hom_comp_orderedSimplicialChainComplexMap_iteratedLastVertexMap
      K k r

end PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation
