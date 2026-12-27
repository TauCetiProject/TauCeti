/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.DirectSum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Quotient

/-!
# Weight gradings

Let `R` be a commutative `ℤ[v, v⁻¹]`-algebra and `U_R` the specialization of Lusztig's integral
form. A grading of a `U_R`-module `M` by `X` is a *weight grading* if the elements of degree `ν`
have weight `ν`. The weight spaces are independent, so then degree `ν` consists of all vectors of
weight `ν`, and `M` has at most one weight grading. Elements of `U_R` of degree `ν` raise the degree
by `ν`, and `U_R`-linear maps preserve the degrees. A direct sum of modules with weight gradings has
a weight grading.

Over a field, the weight gradings are the gradings that satisfy the weight laws, that is, the type-1
gradings.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading D G`: `G` is a weight grading.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.piece_eq`: degree `ν` consists of the vectors
  of weight `ν`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.unique`: there is at most one weight grading.
* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.directSum`: the grading of a direct sum of
  modules with weight gradings is a weight grading.
* `TauCeti.QuantizedEnvelopingAlgebra.isWeightGrading_iff_satisfiesWeightLaws`: the comparison with
  the weight laws over a field.
* `TauCeti.QuantizedEnvelopingAlgebra.isWeightGrading_weightQuotientGrading`: the grading of
  `U_R 1_μ` is a weight grading.
* `TauCeti.QuantizedEnvelopingAlgebra.satisfiesWeightLaws_weightQuotientGrading`: over a field,
  `U_k 1_μ` is type-1.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, Chapter 23.
-/

public section

open DirectSum LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M]

variable (D) in
/-- A grading of a `U_R`-module by `X` is a weight grading if the elements of degree `ν` have weight
`ν`. -/
structure IsWeightGrading (G : InternalGrading R M X) : Prop where
  /-- Elements of degree `ν` have weight `ν`. -/
  piece_le (ν : X) : G.piece ν ≤ toralWeightSpace D R M ν

namespace IsWeightGrading

variable {G : InternalGrading R M X}

/-- Degree `ν` of a weight grading consists of all vectors of weight `ν`. -/
theorem piece_eq (hG : IsWeightGrading D G) (ν : X) : G.piece ν = toralWeightSpace D R M ν :=
  congrFun (((iSupIndep_toralWeightSpace D R M).le_iff_eq_of_iSup_eq_top
    G.isInternal.submodule_iSup_eq_top).1 hG.piece_le) ν

/-- A `U_R`-module has at most one weight grading. -/
theorem unique {G' : InternalGrading R M X} (hG : IsWeightGrading D G)
    (hG' : IsWeightGrading D G') : G = G' :=
  InternalGrading.ext fun ν => (hG.piece_eq ν).trans (hG'.piece_eq ν).symm

/-- Elements of `U_R` of degree `ν` raise the degrees of a weight grading by `ν`. -/
theorem smul_mem (hG : IsWeightGrading D G) {ν κ : X} {u : IntegralFormBaseChange D R} {m : M}
    (hu : u ∈ (specializedGrading D R).piece ν) (hm : m ∈ G.piece κ) :
    u • m ∈ G.piece (ν + κ) := by
  rw [hG.piece_eq] at hm ⊢
  exact add_comm κ ν ▸ smul_mem_toralWeightSpace hu hm

/-- A `U_R`-linear map between modules with weight gradings preserves the degrees. -/
theorem map_mem_piece {M' : Type*} [AddCommGroup M'] [Module R M']
    [Module (IntegralFormBaseChange D R) M'] [IsScalarTower R (IntegralFormBaseChange D R) M']
    {G' : InternalGrading R M' X} (hG : IsWeightGrading D G) (hG' : IsWeightGrading D G')
    (g : M →ₗ[IntegralFormBaseChange D R] M') {ν : X} {m : M} (hm : m ∈ G.piece ν) :
    g m ∈ G'.piece ν := by
  rw [hG'.piece_eq]
  exact g.map_mem_toralWeightSpace (hG.piece_le ν hm)

/-- The grading of a direct sum of modules with weight gradings is a weight grading. -/
theorem directSum {κ : Type*} {N : κ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, Module (IntegralFormBaseChange D R) (N i)]
    [∀ i, IsScalarTower R (IntegralFormBaseChange D R) (N i)] {G : ∀ i, InternalGrading R (N i) X}
    (hG : ∀ i, IsWeightGrading D (G i)) : IsWeightGrading D (InternalGrading.directSum G) where
  piece_le ν x hx := by
    rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff] at hx
    have h (i : κ) := mem_toralWeightSpace.1 ((hG i).piece_le ν (hx i))
    refine mem_toralWeightSpace.2
      ⟨fun y => DFinsupp.ext fun i => ?_, fun y c n => DFinsupp.ext fun i => ?_⟩
    · rw [DirectSum.smul_apply, DirectSum.smul_apply, (h i).1]
    · rw [DirectSum.smul_apply, DirectSum.smul_apply, (h i).2]

end IsWeightGrading

/-- Over a field, a grading is a weight grading exactly when it satisfies the weight laws. -/
theorem isWeightGrading_iff_satisfiesWeightLaws {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
    {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
    [IsScalarTower k (IntegralFormBaseChange D k) M] {G : InternalGrading k M X} :
    IsWeightGrading D G ↔ SatisfiesWeightLaws D M G.piece := by
  refine ⟨fun hG => ⟨fun hm y => ?_, fun hm => (mem_toralWeightSpace.1 (hG.piece_le _ hm)).2,
    fun hm i n => ?_, fun {μ m} hm i r => ?_, fun {μ m} hm i r => ?_⟩,
    fun h => ⟨fun ν m hm => mem_toralWeightSpace.2 ⟨fun y => ?_, h.toralBinomial_smul hm⟩⟩⟩
  · rw [(mem_toralWeightSpace.1 (hG.piece_le _ hm)).1, algebraMap_T_eq_laurentParameter_zpow]
  · rw [specializedSimpleToralBinomial_smul_of_mem_toralWeightSpace (hG.piece_le _ hm),
      algebraMap_laurentEval_T]
  · rw [add_comm]
    exact hG.smul_mem (specializedDividedE_mem_specializedGrading i r) hm
  · rw [sub_eq_neg_add]
    exact hG.smul_mem (specializedDividedF_mem_specializedGrading i r) hm
  · rw [h.k_smul hm, algebraMap_T_eq_laurentParameter_zpow]

/-- The grading of `U_R 1_μ` is a weight grading. -/
theorem isWeightGrading_weightQuotientGrading (μ : X) :
    IsWeightGrading D (weightQuotientGrading D R μ) :=
  ⟨weightQuotientGrading_piece_le_toralWeightSpace μ⟩

/-- **`U_k 1_μ` is type-1** for its grading, over a field `k`. -/
theorem satisfiesWeightLaws_weightQuotientGrading {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
    (μ : X) :
    SatisfiesWeightLaws D (WeightQuotient D k μ) (weightQuotientGrading D k μ).piece :=
  isWeightGrading_iff_satisfiesWeightLaws.1 (isWeightGrading_weightQuotientGrading μ)

end TauCeti.QuantizedEnvelopingAlgebra
