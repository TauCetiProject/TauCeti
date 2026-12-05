/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
public import TauCeti.Analysis.CStarAlgebra.Module.Graded
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary

/-!
# Graded Fredholm pairs over a C⋆-algebra

Let `A` be a C⋆-algebra with a `ℤ/2`-grading `γ`. A *graded Fredholm pair* over `(A, γ)` is a
countably generated Hilbert C⋆-module `E` over `A`, graded by `S`, together with an odd
adjointable operator `F` on `E` such that `F - F*` and `F² - 1` are module-compact. It is
*degenerate* when `F = F*` and `F² = 1`. Graded Fredholm pairs over `A` (with the trivial grading
of `A`) are the cycles whose homotopy classes give `K₀(A)`, and they are the Kasparov cycles for
`KK(ℂ, A)`. Following `TauCeti.Analysis.CStarAlgebra.Module.Adjointable`, the coefficient action is
written on the left; for right Hilbert `B`-modules take `A = Bᵐᵒᵖ`.

This file develops the pairs on a fixed module and their transport along module unitaries:
gradings and countable generation transport along a module unitary `U : E → F`, and conjugation by
`U` preserves module-compactness and the grading of the adjointable operators.

## Main declarations

* `TauCeti.CStarModuleGrading.map`: the grading `U S U⁻¹` of `F` transported from a grading `S` of
  `E` along a module unitary `U`, with `operatorGrading_map` (conjugation by `U` intertwines the
  gradings of the adjointable operators).
* `CStarModule.IsCountablyGenerated.of_unitary`: countable generation transports along module
  unitaries.
* `TauCeti.CStarModuleUnitary.conjStarAlgEquiv_mem_compactOperator_iff`: conjugation by a module
  unitary preserves the module-compact operators.
* `TauCeti.GradedFredholmPair γ E`: graded Fredholm pairs on `E` over `(A, γ)`.
* `TauCeti.GradedFredholmPair.IsDegenerate`: degenerate pairs; `GradedFredholmPair.ofDegenerate`
  builds the pair of an odd self-adjoint unitary.
* `TauCeti.GradedFredholmPair.opposite`: the pair `(-S, -F)` with the opposite grading.
* `TauCeti.GradedFredholmPair.perturb`: perturbation of the operator by an odd module-compact
  operator.
* `TauCeti.GradedFredholmPair.map`: transport along a module unitary, with `map_refl` and
  `map_map`, and the unitary equivalence relation `IsUnitarilyEquivalent` with
  `isUnitarilyEquivalent_equivalence`.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Definition 17.1.1.
* John Roe, *Lectures on K-Theory and Operator Algebras*, Lemmas 12.6–12.8 and Theorem 12.16.
-/

public section

open CStarModule

namespace TauCeti

/-! ### Transport along module unitaries -/

namespace CStarModuleGrading

section Map

variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [Norm A] {γ : StarGrading A} {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]

/-- The grading `x ↦ U (S (U⁻¹ x))` of `F` transported from a grading `S` of `E` along a module
unitary `U : E → F`. -/
noncomputable def map (U : CStarModuleUnitary A E F) (S : CStarModuleGrading γ E) :
    CStarModuleGrading γ F where
  toLinearMap := U.toLinearIsometryEquiv.toLinearEquiv.toLinearMap ∘ₗ S.toLinearMap ∘ₗ
    U.symm.toLinearIsometryEquiv.toLinearEquiv.toLinearMap
  apply_apply' x := by simp
  map_smul_coeff' a x := by simp
  inner_map_map' x y := by simp

@[simp]
theorem map_apply (U : CStarModuleUnitary A E F) (S : CStarModuleGrading γ E) (x : F) :
    S.map U x = U (S (U.symm x)) := (rfl)

@[simp]
theorem map_refl (S : CStarModuleGrading γ E) : S.map (.refl A E) = S :=
  ext fun _ ↦ by simp

theorem map_map (U : CStarModuleUnitary A E F) (V : CStarModuleUnitary A F G)
    (S : CStarModuleGrading γ E) : (S.map U).map V = S.map (U.trans V) :=
  ext fun _ ↦ by simp [CStarModuleUnitary.symm_trans]

end Map

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {γ : StarGrading A} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- Conjugation by a module unitary intertwines the gradings of the adjointable operators induced
by a grading and by its transport. -/
theorem operatorGrading_map (U : CStarModuleUnitary A E F) (S : CStarModuleGrading γ E)
    (T : AdjointableMap A E E) :
    (S.map U).operatorGrading (U.conjStarAlgEquiv T) =
      U.conjStarAlgEquiv (S.operatorGrading T) :=
  AdjointableMap.ext fun _ ↦ by simp

end CStarModuleGrading

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {γ : StarGrading A} {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]

omit [StarOrderedRing A] in
/-- Countable generation transports along module unitaries. -/
theorem _root_.CStarModule.IsCountablyGenerated.of_unitary (U : CStarModuleUnitary A E F)
    (h : IsCountablyGenerated A E) : IsCountablyGenerated A F := by
  obtain ⟨s, hs, hd⟩ := isCountablyGenerated_iff.mp h
  refine isCountablyGenerated_iff.mpr ⟨U '' s, hs.image _, ?_⟩
  have hset : {z | ∃ a : A, ∃ x ∈ U '' s, a • x = z} =
      U.toLinearIsometryEquiv.toLinearEquiv.toLinearMap '' {z | ∃ a : A, ∃ x ∈ s, a • x = z} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, CStarModuleUnitary.toLinearIsometryEquiv_apply]
    constructor
    · rintro ⟨a, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a • x, ⟨a, x, hx, rfl⟩, U.map_smul_coeff a x⟩
    · rintro ⟨_, ⟨a, x, hx, rfl⟩, rfl⟩
      exact ⟨a, U x, ⟨x, hx, rfl⟩, (U.map_smul_coeff a x).symm⟩
  rw [hset, Submodule.span_image, Submodule.map_coe]
  exact U.toLinearIsometryEquiv.surjective.denseRange.dense_image
    U.toLinearIsometryEquiv.continuous hd

namespace CStarModuleUnitary

/-- Conjugation by a module unitary maps module-compact operators to module-compact operators. -/
theorem conjStarAlgEquiv_mem_compactOperator (U : CStarModuleUnitary A E F)
    {T : AdjointableMap A E E} (hT : T ∈ AdjointableMap.compactOperator A E E) :
    U.conjStarAlgEquiv T ∈ AdjointableMap.compactOperator A F F := by
  rw [conjStarAlgEquiv_apply]
  exact AdjointableMap.comp_mem_compactOperator_right
    (AdjointableMap.comp_mem_compactOperator_left _ hT) _

/-- An adjointable operator is module-compact exactly when its conjugate by a module unitary is. -/
@[simp]
theorem conjStarAlgEquiv_mem_compactOperator_iff (U : CStarModuleUnitary A E F)
    {T : AdjointableMap A E E} :
    U.conjStarAlgEquiv T ∈ AdjointableMap.compactOperator A F F ↔
      T ∈ AdjointableMap.compactOperator A E E := by
  refine ⟨fun h ↦ ?_, U.conjStarAlgEquiv_mem_compactOperator⟩
  simpa only [← conjStarAlgEquiv_symm, StarAlgEquiv.symm_apply_apply] using
    U.symm.conjStarAlgEquiv_mem_compactOperator h

end CStarModuleUnitary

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
    rw [star_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub]
    exact neg_mem P.op_sub_star_mem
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
  op_mem_odd := by
    rw [StarGrading.mem_odd, CStarModuleGrading.operatorGrading_map,
      StarGrading.mem_odd.mp P.op_mem_odd, map_neg]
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

/-- Two graded Fredholm pairs on the same module are unitarily equivalent when a module unitary
carries the grading and the operator of the first to those of the second. -/
def IsUnitarilyEquivalent (P Q : GradedFredholmPair γ E) : Prop :=
  ∃ U : CStarModuleUnitary A E E, P.map U = Q

/-- Unitary equivalence of graded Fredholm pairs is an equivalence relation. -/
theorem isUnitarilyEquivalent_equivalence :
    Equivalence (IsUnitarilyEquivalent (γ := γ) (E := E)) where
  refl P := ⟨.refl A E, P.map_refl⟩
  symm := by
    rintro P Q ⟨U, rfl⟩
    exact ⟨U.symm, by rw [map_map, CStarModuleUnitary.self_trans_symm, map_refl]⟩
  trans := by
    rintro P Q R ⟨U, rfl⟩ ⟨V, rfl⟩
    exact ⟨U.trans V, (P.map_map U V).symm⟩

end GradedFredholmPair

end TauCeti
