/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
public import TauCeti.Analysis.CStarAlgebra.Module.Graded

/-!
# Graded Fredholm pairs over a C⋆-algebra

Let `A` be a C⋆-algebra with a `ℤ/2`-grading `γ`. A *graded Fredholm pair* over `(A, γ)` is a
countably generated Hilbert C⋆-module `E` over `A`, graded by `S`, together with an odd
adjointable operator `F` on `E` such that `F - F*` and `F² - 1` are module-compact. It is
*degenerate* when `F = F*` and `F² = 1`. Graded Fredholm pairs over `A` (with the trivial grading
of `A`) are the cycles whose homotopy classes give `K₀(A)`, and they are the Kasparov cycles for
`KK(ℂ, A)`. Following `TauCeti.Analysis.CStarAlgebra.Module.Adjointable`, the coefficient action is
written on the left; for right Hilbert `B`-modules take `A = Bᵐᵒᵖ`.

This file develops the pairs on a fixed module and their transport along module unitaries, using
the transport of gradings (`TauCeti.CStarModuleGrading.map`), of countable generation
(`CStarModule.IsCountablyGenerated.of_unitary`) and of module-compactness
(`TauCeti.CStarModuleUnitary.conjStarAlgEquiv_mem_compactOperator_iff`) along a module unitary.

## Main declarations

* `TauCeti.GradedFredholmPair γ E`: graded Fredholm pairs on `E` over `(A, γ)`.
* `TauCeti.GradedFredholmPair.IsDegenerate`: degenerate pairs; `GradedFredholmPair.ofDegenerate`
  builds the pair of an odd self-adjoint unitary.
* `TauCeti.GradedFredholmPair.opposite`: the pair `(-S, -F)` with the opposite grading.
* `TauCeti.GradedFredholmPair.perturb`: perturbation of the operator by an odd module-compact
  operator.
* `TauCeti.GradedFredholmPair.map`: transport along a module unitary, with `map_refl`,
  `map_map`, `map_opposite` and `map_perturb`, and unitary equivalence `IsUnitarilyEquivalent` of
  pairs on possibly different modules, with `isUnitarilyEquivalent_iff`,
  `isUnitarilyEquivalent_map`, `refl`, `symm`, `trans` and `isUnitarilyEquivalent_equivalence`.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Definition 17.1.1.
* John Roe, *Lectures on K-Theory and Operator Algebras*, Lemmas 12.6–12.8 and Theorem 12.16.
-/

public section

open CStarModule

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {γ : StarGrading A} {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]

/-! ### Graded Fredholm pairs -/

variable (γ E) in
/-- A graded Fredholm pair over `(A, γ)` on the Hilbert C⋆-module `E`: `E` is countably generated,
`S` is a grading of `E`, and `F` is an odd adjointable operator on `E` with `F - F*` and `F² - 1`
module-compact. -/
@[ext]
structure GradedFredholmPair where
  /-- The grading of the module. -/
  grading : CStarModuleGrading γ E
  /-- The operator of the pair. -/
  op : AdjointableMap A E E
  /-- The module is countably generated. -/
  isCountablyGenerated : IsCountablyGenerated A E
  /-- The operator is odd. -/
  op_mem_odd : op ∈ grading.operatorGrading.odd
  /-- The operator is self-adjoint modulo module-compact operators. -/
  op_sub_star_mem : op - star op ∈ AdjointableMap.compactOperator A E E
  /-- The square of the operator is `1` modulo module-compact operators. -/
  op_mul_self_sub_one_mem : op * op - 1 ∈ AdjointableMap.compactOperator A E E

namespace GradedFredholmPair

variable (P : GradedFredholmPair γ E)

/-- A graded Fredholm pair is degenerate when its operator is a self-adjoint unitary:
`F = F*` and `F² = 1`. -/
@[mk_iff]
structure IsDegenerate : Prop where
  /-- The operator of a degenerate pair is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint P.op
  /-- The operator of a degenerate pair squares to `1`. -/
  op_mul_self : P.op * P.op = 1

variable (S : CStarModuleGrading γ E) (T : AdjointableMap A E E)

/-- The degenerate graded Fredholm pair of an odd self-adjoint unitary `T` on a countably generated
graded module. -/
def ofDegenerate (hE : IsCountablyGenerated A E) (hT : T ∈ S.operatorGrading.odd)
    (hsa : IsSelfAdjoint T) (hsq : T * T = 1) : GradedFredholmPair γ E where
  grading := S
  op := T
  isCountablyGenerated := hE
  op_mem_odd := hT
  op_sub_star_mem := by rw [hsa.star_eq, sub_self]; exact zero_mem _
  op_mul_self_sub_one_mem := by rw [hsq, sub_self]; exact zero_mem _

variable {S T}

@[simp]
theorem grading_ofDegenerate (hE : IsCountablyGenerated A E) (hT : T ∈ S.operatorGrading.odd)
    (hsa : IsSelfAdjoint T) (hsq : T * T = 1) : (ofDegenerate S T hE hT hsa hsq).grading = S :=
  (rfl)

@[simp]
theorem op_ofDegenerate (hE : IsCountablyGenerated A E) (hT : T ∈ S.operatorGrading.odd)
    (hsa : IsSelfAdjoint T) (hsq : T * T = 1) : (ofDegenerate S T hE hT hsa hsq).op = T :=
  (rfl)

theorem isDegenerate_ofDegenerate (hE : IsCountablyGenerated A E)
    (hT : T ∈ S.operatorGrading.odd) (hsa : IsSelfAdjoint T) (hsq : T * T = 1) :
    (ofDegenerate S T hE hT hsa hsq).IsDegenerate :=
  ⟨hsa, hsq⟩

/-- A degenerate pair is the pair `ofDegenerate` of its grading and operator. -/
theorem IsDegenerate.eq_ofDegenerate {P : GradedFredholmPair γ E} (hP : P.IsDegenerate) :
    P = ofDegenerate P.grading P.op P.isCountablyGenerated P.op_mem_odd hP.isSelfAdjoint
      hP.op_mul_self :=
  (rfl)

/-! #### The opposite pair -/

/-- The opposite graded Fredholm pair `(-S, -F)`: the grading of the module is reversed and the
operator is negated. -/
def opposite : GradedFredholmPair γ E where
  grading := -P.grading
  op := -P.op
  isCountablyGenerated := P.isCountablyGenerated
  op_mem_odd := by
    rw [CStarModuleGrading.operatorGrading_neg]
    exact neg_mem P.op_mem_odd
  op_sub_star_mem := by
    simpa [sub_eq_add_neg, add_comm] using neg_mem P.op_sub_star_mem
  op_mul_self_sub_one_mem := by
    rw [neg_mul_neg]
    exact P.op_mul_self_sub_one_mem

@[simp] theorem grading_opposite : P.opposite.grading = -P.grading := (rfl)

@[simp] theorem op_opposite : P.opposite.op = -P.op := (rfl)

@[simp]
theorem opposite_opposite : P.opposite.opposite = P :=
  GradedFredholmPair.ext (neg_neg _) (neg_neg _)

/-- The opposite of a degenerate pair is degenerate. -/
theorem IsDegenerate.opposite {P : GradedFredholmPair γ E} (hP : P.IsDegenerate) :
    P.opposite.IsDegenerate :=
  ⟨hP.isSelfAdjoint.neg, by rw [op_opposite, neg_mul_neg, hP.op_mul_self]⟩

@[simp]
theorem isDegenerate_opposite_iff : P.opposite.IsDegenerate ↔ P.IsDegenerate :=
  ⟨fun h ↦ by simpa using h.opposite, IsDegenerate.opposite⟩

/-! #### Compact perturbations -/

/-- Perturbing the operator of a graded Fredholm pair by an odd module-compact operator gives a
graded Fredholm pair. -/
def perturb (K : AdjointableMap A E E) (hK : K ∈ AdjointableMap.compactOperator A E E)
    (hKodd : K ∈ P.grading.operatorGrading.odd) : GradedFredholmPair γ E where
  grading := P.grading
  op := P.op + K
  isCountablyGenerated := P.isCountablyGenerated
  op_mem_odd := add_mem P.op_mem_odd hKodd
  op_sub_star_mem := by
    rw [star_add, add_sub_add_comm]
    exact add_mem P.op_sub_star_mem
      (sub_mem hK (AdjointableMap.adjoint_mem_compactOperator hK))
  op_mul_self_sub_one_mem := by
    have hK' : K ∈ AdjointableMap.compactOperatorIdeal A E :=
      AdjointableMap.mem_compactOperatorIdeal.mpr hK
    have h : (P.op + K) * (P.op + K) - 1 = (P.op * P.op - 1) + (P.op * K + K * (P.op + K)) := by
      noncomm_ring
    rw [h]
    refine add_mem P.op_mul_self_sub_one_mem
      (AdjointableMap.mem_compactOperatorIdeal.mp ?_)
    exact add_mem ((AdjointableMap.compactOperatorIdeal A E).mul_mem_left _ _ hK')
      ((AdjointableMap.compactOperatorIdeal A E).mul_mem_right _ _ hK')

@[simp]
theorem grading_perturb (K : AdjointableMap A E E)
    (hK : K ∈ AdjointableMap.compactOperator A E E) (hKodd : K ∈ P.grading.operatorGrading.odd) :
    (P.perturb K hK hKodd).grading = P.grading := (rfl)

@[simp]
theorem op_perturb (K : AdjointableMap A E E) (hK : K ∈ AdjointableMap.compactOperator A E E)
    (hKodd : K ∈ P.grading.operatorGrading.odd) : (P.perturb K hK hKodd).op = P.op + K := (rfl)

/-! #### Unitary equivalence -/

/-- Transport a graded Fredholm pair along a module unitary `U : E → F`: the grading becomes
`U S U⁻¹` and the operator `U F U⁻¹`. -/
noncomputable def map (U : CStarModuleUnitary A E F) : GradedFredholmPair γ F where
  grading := P.grading.map U
  op := U.conjStarAlgEquiv P.op
  isCountablyGenerated := P.isCountablyGenerated.of_unitary U
  op_mem_odd := (CStarModuleGrading.conjStarAlgEquiv_mem_odd_operatorGrading_map_iff _ _).mpr
    P.op_mem_odd
  op_sub_star_mem := by
    rw [← map_star, ← map_sub]
    exact U.conjStarAlgEquiv_mem_compactOperator P.op_sub_star_mem
  op_mul_self_sub_one_mem := by
    rw [← map_mul, ← map_one U.conjStarAlgEquiv, ← map_sub]
    exact U.conjStarAlgEquiv_mem_compactOperator P.op_mul_self_sub_one_mem

@[simp]
theorem grading_map (U : CStarModuleUnitary A E F) : (P.map U).grading = P.grading.map U := (rfl)

@[simp]
theorem op_map (U : CStarModuleUnitary A E F) : (P.map U).op = U.conjStarAlgEquiv P.op := (rfl)

@[simp]
theorem map_refl : P.map (.refl A E) = P :=
  GradedFredholmPair.ext P.grading.map_refl (by simp)

theorem map_map (U : CStarModuleUnitary A E F) (V : CStarModuleUnitary A F G) :
    (P.map U).map V = P.map (U.trans V) :=
  GradedFredholmPair.ext (P.grading.map_map U V)
    (by simp [CStarModuleUnitary.conjStarAlgEquiv_trans])

/-- Transport along a module unitary preserves degeneracy. -/
theorem IsDegenerate.map {P : GradedFredholmPair γ E} (hP : P.IsDegenerate)
    (U : CStarModuleUnitary A E F) : (P.map U).IsDegenerate :=
  ⟨by rw [op_map, IsSelfAdjoint, ← map_star, hP.isSelfAdjoint.star_eq],
    by rw [op_map, ← map_mul, hP.op_mul_self, map_one]⟩

@[simp]
theorem isDegenerate_map_iff (U : CStarModuleUnitary A E F) :
    (P.map U).IsDegenerate ↔ P.IsDegenerate := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map U⟩
  simpa [map_map, CStarModuleUnitary.self_trans_symm] using h.map U.symm

/-- Transporting the opposite pair gives the opposite of the transported pair. -/
@[simp]
theorem map_opposite (U : CStarModuleUnitary A E F) : P.opposite.map U = (P.map U).opposite :=
  GradedFredholmPair.ext (CStarModuleGrading.map_neg U P.grading) (map_neg _ _)

/-- Transporting a perturbed pair gives the transported pair perturbed by the conjugate of the
perturbation. -/
theorem map_perturb (U : CStarModuleUnitary A E F) (K : AdjointableMap A E E)
    (hK : K ∈ AdjointableMap.compactOperator A E E) (hKodd : K ∈ P.grading.operatorGrading.odd) :
    (P.perturb K hK hKodd).map U =
      (P.map U).perturb (U.conjStarAlgEquiv K) (U.conjStarAlgEquiv_mem_compactOperator hK)
        (by simpa only [grading_map,
          CStarModuleGrading.conjStarAlgEquiv_mem_odd_operatorGrading_map_iff] using hKodd) :=
  GradedFredholmPair.ext rfl (map_add _ _ _)

/-- A graded Fredholm pair on `E` and one on `F` are unitarily equivalent when a module unitary
`E → F` carries the grading and the operator of the first to those of the second. -/
def IsUnitarilyEquivalent (P : GradedFredholmPair γ E) (Q : GradedFredholmPair γ F) : Prop :=
  ∃ U : CStarModuleUnitary A E F, P.map U = Q

theorem isUnitarilyEquivalent_iff {Q : GradedFredholmPair γ F} :
    P.IsUnitarilyEquivalent Q ↔ ∃ U : CStarModuleUnitary A E F, P.map U = Q :=
  Iff.rfl

/-- A pair is unitarily equivalent to its transport along any module unitary. -/
theorem isUnitarilyEquivalent_map (U : CStarModuleUnitary A E F) :
    P.IsUnitarilyEquivalent (P.map U) :=
  ⟨U, rfl⟩

@[refl]
theorem IsUnitarilyEquivalent.refl : P.IsUnitarilyEquivalent P :=
  ⟨.refl A E, P.map_refl⟩

@[symm]
theorem IsUnitarilyEquivalent.symm {P : GradedFredholmPair γ E} {Q : GradedFredholmPair γ F}
    (h : P.IsUnitarilyEquivalent Q) : Q.IsUnitarilyEquivalent P := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨U.symm, by rw [map_map, CStarModuleUnitary.self_trans_symm, map_refl]⟩

@[trans]
theorem IsUnitarilyEquivalent.trans {P : GradedFredholmPair γ E} {Q : GradedFredholmPair γ F}
    {R : GradedFredholmPair γ G} (hPQ : P.IsUnitarilyEquivalent Q)
    (hQR : Q.IsUnitarilyEquivalent R) : P.IsUnitarilyEquivalent R := by
  obtain ⟨U, rfl⟩ := hPQ
  obtain ⟨V, rfl⟩ := hQR
  exact ⟨U.trans V, (P.map_map U V).symm⟩

/-- Unitary equivalence of graded Fredholm pairs on a fixed module is an equivalence relation. -/
theorem isUnitarilyEquivalent_equivalence :
    Equivalence (IsUnitarilyEquivalent (γ := γ) (E := E) (F := E)) :=
  ⟨IsUnitarilyEquivalent.refl, IsUnitarilyEquivalent.symm, IsUnitarilyEquivalent.trans⟩

end GradedFredholmPair

end TauCeti
