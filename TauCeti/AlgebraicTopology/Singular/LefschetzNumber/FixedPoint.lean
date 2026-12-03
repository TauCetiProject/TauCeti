/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Simplicial
import TauCeti.LinearAlgebra.Finsupp.Supported

/-!
# The Lefschetz fixed-point theorem for finite simplicial complexes

Let `X` be a space triangulated by a simplicial complex `K` with finitely many faces, that is
homeomorphic to its realization `|K|`, and let `k` be a field. The **Lefschetz fixed-point
theorem** says that a continuous self-map `φ` of `X` with nonzero Lefschetz number
`L(φ) = ∑ₙ (-1) ^ n tr (φ_* | Hₙ(X; k))` has a fixed point
(`ContinuousMap.exists_isFixedPt_of_lefschetzNumber_ne_zero`). In particular, if the Euler
characteristic of `X` is nonzero, every map homotopic to the identity has a fixed point, since its
Lefschetz number is `χ(X)` (`ContinuousMap.exists_isFixedPt_of_homotopic_id`).

The proof is Hopf's. By `TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Simplicial`, for a
simplicial approximation `a : sd^r K → K` of `φ ∘ b_r`, where `b_r : |sd^r K| ≃ₜ |K|` is the
canonical homeomorphism of the `r`-th ordered barycentric subdivision, the Lefschetz number of `φ`
is the alternating sum of the traces of the chain endomorphism `a_# ∘ Sd^r` of the ordered chains
of `K`. The geometric half, carried out here, shows that this endomorphism has zero diagonal when
no point `x` of `|K|` shares a vertex of its support with `φ x`
(`ContinuousMap.lefschetzNumber_eq_zero_of_forall_disjoint_support`). Indeed, if the cell `c`
occurs in `a_# (Sd^r c)`, then `a` maps some cell `d` of `Sd^r c` onto `c`. A point `y` in the
interior of `d` is carried by `b_r` into the closed simplex of `c`
(`TauCeti.OrderedSimplicialChain.support_subset_of_mem_support_iteratedSubdivision`), while the
support of `φ (b_r y)` contains the vertices `a(d) = c`, by the star condition. So `b_r y` and
`φ (b_r y)` share a vertex.

A fixed-point-free map satisfies this disjointness after subdividing `K` finely enough. Every point
has an open neighbourhood disjoint from its image, and for large `m` the open vertex stars of the
ordered `sd^m K` refine the resulting cover
(`eventually_forall_exists_image_openStarRealization_subset_orderedIterated`, in the namespace
`AbstractSimplicialComplex`).
Conjugating `φ` by the homeomorphism `|sd^m K| ≃ₜ X` does not change its Lefschetz number
(`ContinuousMap.lefschetzNumber_homeomorph_symm_comp_comp`).

## Main results

* `ContinuousMap.lefschetzNumber_eq_zero_of_forall_disjoint_support`: a self-map of `|K|` moving
  every point off the open star of every vertex of its support has Lefschetz number zero.
* `ContinuousMap.exists_isFixedPt_of_lefschetzNumber_ne_zero`: **the Lefschetz fixed-point
  theorem** for spaces triangulated by a finite simplicial complex.
* `ContinuousMap.exists_isFixedPt_of_homotopic_id`: on such a space with nonzero Euler
  characteristic, every map homotopic to the identity has a fixed point.

## References

* H. Hopf, *A new proof of the Lefschetz formula on invariant points*, Proc. Nat. Acad. Sci.
  U.S.A. 14 (1928), 149–153.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press 2002, Section 2.C, Theorem 2C.3
  and its proof, pp. 179–180.
* J. R. Munkres, *Elements of Algebraic Topology*, Addison–Wesley 1984, §22, Theorem 22.1.
-/

public section

noncomputable section

open CategoryTheory Filter TauCeti AbstractSimplicialComplex

universe u v

namespace PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation

variable {α : Type u} [LinearOrder α] {K : AbstractSimplicialComplex α}
  {φ : C(Realization K, Realization K)} {r : ℕ}
  {a : SimplicialMap (K.orderedIteratedBarycentricSubdivision r).2.toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex}

/-- **The subdivided simplicial approximation has zero diagonal.** If no point `x` of `|K|` shares
a vertex of its support with `φ x`, and `a : sd^r K → K` is a simplicial approximation of
`φ ∘ b_r`, then for every cell `c` of `K` the coefficient of `c` in `a_# (Sd^r c)` is zero. -/
theorem map_iteratedSubdivision_single_apply_self_eq_zero {R : Type v} [Ring R]
    (hφ : ∀ x, Disjoint x.val.support (φ x).val.support)
    (ha : a.IsSimplicialApproximation
      (φ.comp (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r).toContinuousMap))
    {n : ℕ} (c : RealizationCell K n) :
    OrderedSimplicialChain.map R a n
      (OrderedSimplicialChain.iteratedSubdivision K R r n (Finsupp.single c 1)) c = 0 := by
  classical
  by_contra h
  -- Some cell `d` of `Sd^r c` is mapped by `a` onto `c`.
  obtain ⟨d, hd, hcd⟩ :=
    Finsupp.exists_mem_support_of_mem_support_map R _ (Finsupp.mem_support_iff.2 h)
  have himg := OrderedSimplicialChain.val_eq_image_of_mem_support_map_single a hcd
  -- A point `y` in the interior of `d` goes into the closed simplex of `c` under `b_r`, while the
  -- support of `φ (b_r y)` contains `a(d) = c`.
  obtain ⟨y, hy⟩ := exists_support_eq d.val.property
  have h₁ := OrderedSimplicialChain.support_subset_of_mem_support_iteratedSubdivision hd hy.subset
  have h₂ := isSimplicialApproximation_iff.1 ha y
  rw [hy, ← himg] at h₂
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (support_mem K
    (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r y))).1
  exact Finset.disjoint_left.1 (hφ _) hv (h₂ (h₁ hv))

/-- **The subdivided simplicial approximation has trace zero.** If no point `x` of `|K|` shares a
vertex of its support with `φ x`, and `a : sd^r K → K` is a simplicial approximation of `φ ∘ b_r`,
then in every degree the chain endomorphism `a_# ∘ Sd^r` of the ordered chains of `K` over a
commutative ring has trace zero. -/
theorem trace_iteratedSubdivisionHomotopyEquiv_hom_comp_eq_zero {k : Type v} [CommRing k]
    [Finite (TauCeti.SetLike.Face K)] (hφ : ∀ x, Disjoint x.val.support (φ x).val.support)
    (ha : a.IsSimplicialApproximation
      (φ.comp (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r).toContinuousMap))
    (n : ℕ) :
    LinearMap.trace k _ (((iteratedSubdivisionHomotopyEquiv K k r).hom ≫
      orderedSimplicialChainComplexMap k a).f n).hom = 0 := by
  classical
  rw [HomologicalComplex.comp_f, iteratedSubdivisionHomotopyEquiv_hom_f,
    orderedSimplicialChainComplexMap_f, ← orderedSimplicialChainComplexXHomOfLinearMap_def,
    orderedSimplicialChainComplexXHomOfLinearMap_comp,
    orderedSimplicialChainComplexXHomOfLinearMap_def]
  have hconj := ModuleCat.trace_hom_conj (eqToIso (orderedSimplicialChainComplex_X (K := K) k n))
    (ModuleCat.ofHom (OrderedSimplicialChain.map k a n ∘ₗ
      OrderedSimplicialChain.iteratedSubdivision K k r n))
  rw [eqToIso.hom, eqToIso.inv, ModuleCat.hom_ofHom] at hconj
  rw [hconj]
  -- In the basis of cells, every diagonal entry vanishes.
  have : Fintype (RealizationCell K n) := Fintype.ofFinite _
  rw [LinearMap.trace_eq_matrix_trace k Finsupp.basisSingleOne, Matrix.trace]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne,
    Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply, LinearMap.comp_apply]
  exact map_iteratedSubdivision_single_apply_self_eq_zero hφ ha c

end PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation

namespace ContinuousMap

variable {k : Type u} [Field k] {α : Type u} [LinearOrder α] {K : AbstractSimplicialComplex α}
  [Finite (TauCeti.SetLike.Face K)]

/-- If no point `x` of the realization of a finite complex `K` shares a vertex of its support with
its image `φ x`, then the Lefschetz number of `φ` vanishes. -/
theorem lefschetzNumber_eq_zero_of_forall_disjoint_support {φ : C(Realization K, Realization K)}
    (hφ : ∀ x, Disjoint x.val.support (φ x).val.support) :
    φ.lefschetzNumber k = 0 := by
  obtain ⟨r, a, ha⟩ := (eventually_exists_isSimplicialApproximation_orderedIterated K
    (Set.finite_coe_iff.mp ‹_›) φ.continuous).exists
  rw [← ha.finsum_neg_one_pow_trace_iteratedSubdivision_eq_lefschetzNumber k]
  exact finsum_eq_zero_of_forall_eq_zero fun n ↦ by
    rw [ha.trace_iteratedSubdivisionHomotopyEquiv_hom_comp_eq_zero hφ n, mul_zero]

variable {X : Type u} [TopologicalSpace X]

/-- **The Lefschetz fixed-point theorem.** Let `X` be homeomorphic to the realization of a
simplicial complex with finitely many faces. A continuous self-map of `X` whose Lefschetz number
over some field is nonzero has a fixed point. -/
theorem exists_isFixedPt_of_lefschetzNumber_ne_zero (e : Realization K ≃ₜ X) {φ : C(X, X)}
    (hφ : φ.lefschetzNumber k ≠ 0) : ∃ x, Function.IsFixedPt φ x := by
  by_contra! hfix
  -- Every point has an open neighbourhood disjoint from its image under `φ`.
  have : T2Space X := e.symm.isEmbedding.t2Space
  have hU (p : X) : ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∀ z ∈ U, φ z ∉ U := by
    obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := t2_separation (Ne.symm (hfix p))
    exact ⟨A ∩ φ ⁻¹' B, hA.inter (hB.preimage φ.continuous), ⟨hpA, hpB⟩,
      fun z hz hφz ↦ Set.disjoint_left.1 hAB hφz.1 hz.2⟩
  choose U hUo hpU hUφ using hU
  -- For large `m` the open vertex stars of `sd^m K` refine the cover by these neighbourhoods.
  obtain ⟨m, hm⟩ := (eventually_forall_exists_image_openStarRealization_subset_orderedIterated K
    (Set.finite_coe_iff.mp ‹_›) (fun p ↦ (hUo p).preimage e.continuous)
    (Set.eq_univ_of_forall fun q ↦ Set.mem_iUnion.2 ⟨e q, hpU (e q)⟩)).exists
  have : Finite α :=
    Finite.of_injective (fun v : α ↦ (⟨{v}, K.singleton_mem v⟩ : TauCeti.SetLike.Face K))
      fun v w h ↦ Finset.singleton_injective (congrArg Subtype.val h)
  have := finite_orderedIteratedBarycentricSubdivision_fst K m
  have : Finite (TauCeti.SetLike.Face (K.orderedIteratedBarycentricSubdivision m).2) :=
    Subtype.finite
  -- Conjugated to `|sd^m K|`, the map `φ` moves every point off the open stars of its support.
  set e' := (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph m).trans e
  refine hφ ?_
  rw [← lefschetzNumber_homeomorph_symm_comp_comp e' φ]
  refine lefschetzNumber_eq_zero_of_forall_disjoint_support fun x ↦ Finset.disjoint_left.2
    fun v hvx hvφ ↦ ?_
  obtain ⟨p, hp⟩ := hm v
  have hx : e' x ∈ U p := hp ⟨x, (mem_openStarRealization_iff_mem_support _).2 hvx, rfl⟩
  have hφx : e' (e'.symm (φ (e' x))) ∈ U p :=
    hp ⟨_, (mem_openStarRealization_iff_mem_support _).2 hvφ, rfl⟩
  rw [Homeomorph.apply_symm_apply] at hφx
  exact hUφ p _ hx hφx

/-- Let `X` be homeomorphic to the realization of a simplicial complex with finitely many faces,
with nonzero Euler characteristic. Then every continuous self-map of `X` homotopic to the identity
has a fixed point. -/
theorem exists_isFixedPt_of_homotopic_id [FiniteCWType X] (e : Realization K ≃ₜ X) {φ : C(X, X)}
    (hφ : φ.Homotopic (ContinuousMap.id X)) (hχ : eulerChar X ≠ 0) :
    ∃ x, Function.IsFixedPt φ x := by
  -- Over `ℚ`, the Lefschetz number of `φ` is that of the identity, the Euler characteristic.
  refine exists_isFixedPt_of_lefschetzNumber_ne_zero (k := ULift.{u} ℚ) e fun h ↦ hχ ?_
  rw [lefschetzNumber_eq_of_homotopic hφ, lefschetzNumber_id] at h
  exact_mod_cast congrArg ULift.down h

end ContinuousMap
