/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.KasparovCycle.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated.Prod
public import TauCeti.Analysis.CStarAlgebra.Module.Graded.Prod

/-!
# The direct sum of Kasparov cycles

The direct sum of Kasparov cycles `(E, φ, T)` and `(F, ψ, U)` for the same graded algebras is
`(E ⊕ F, φ ⊕ ψ, T ⊕ U)`. It induces the addition of `KK(A, B)`. Up to unitary equivalence it is
commutative and associative, the cycle on a zero module is neutral, and it is compatible with
opposites, restriction and unitary equivalence.

## Main declarations

* `TauCeti.KasparovCycle.prod P Q`: the direct sum, on `C⋆ᵐᵒᵈ(B, E × F)`.
* `TauCeti.KasparovCycle.isDegenerate_prod_iff`: a direct sum is degenerate if and only if both
  summands are.
* `TauCeti.KasparovCycle.opposite_prod`, `comap_prod`, `map_prod_prodCongr`: compatibility with
  the other operations on cycles.
* `TauCeti.KasparovCycle.isUnitarilyEquivalent_prod_comm`, `isUnitarilyEquivalent_prod_assoc`,
  `isUnitarilyEquivalent_prod_of_subsingleton`: commutativity, associativity and the zero cycle; and
  `TauCeti.KasparovCycle.IsUnitarilyEquivalent.prod`.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Definition 17.1.1.
-/

public section

open CStarModule
open scoped WithCStarModule

namespace TauCeti.KasparovCycle

open AdjointableMap

variable {A A' B : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [NonUnitalRing A'] [StarRing A'] [Module ℂ A']
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {α : StarGrading A} {α' : StarGrading A'} {β : StarGrading B} {E E' F F' G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B E'] [CStarModule B E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul B F] [CStarModule B F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul B F'] [CStarModule B F']
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul B G] [CStarModule B G]

/-- The direct sum `(E ⊕ F, φ ⊕ ψ, T ⊕ U)` of two Kasparov cycles. -/
noncomputable def prod (P : KasparovCycle α β E) (Q : KasparovCycle α β F) :
    KasparovCycle α β C⋆ᵐᵒᵈ(B, E × F) where
  grading := P.grading.prod Q.grading
  rep := prodStarHom P.rep Q.rep
  op := prodMap P.op Q.op
  isCountablyGenerated := P.isCountablyGenerated.prod Q.isCountablyGenerated
  isGradedHom_rep := StarGrading.isGradedHom_iff.2 fun a ↦ by
    simp [P.isGradedHom_rep.map_apply, Q.isGradedHom_rep.map_apply]
  op_mem_odd := CStarModuleGrading.prodMap_mem_odd_iff.2 ⟨P.op_mem_odd, Q.op_mem_odd⟩
  op_mul_rep_sub_mem a := by
    simpa using ⟨P.op_mul_rep_sub_mem a, Q.op_mul_rep_sub_mem a⟩
  op_mul_self_sub_one_mul_rep_mem a := by
    rw [← prodMap_one, prodMap_mul_prodMap, prodMap_sub_prodMap, prodStarHom_apply,
      prodMap_mul_prodMap]
    exact prodMap_mem_compactOperator_iff.2
      ⟨P.op_mul_self_sub_one_mul_rep_mem a, Q.op_mul_self_sub_one_mul_rep_mem a⟩
  op_sub_star_mul_rep_mem a := by
    simpa using ⟨P.op_sub_star_mul_rep_mem a, Q.op_sub_star_mul_rep_mem a⟩

variable (P : KasparovCycle α β E) (Q : KasparovCycle α β F) (R : KasparovCycle α β G)

@[simp] theorem grading_prod : (P.prod Q).grading = P.grading.prod Q.grading := (rfl)

@[simp] theorem rep_prod_apply (a : A) : (P.prod Q).rep a = prodMap (P.rep a) (Q.rep a) :=
  prodStarHom_apply ..

@[simp] theorem op_prod : (P.prod Q).op = prodMap P.op Q.op := (rfl)

/-- A direct sum of cycles is degenerate if and only if both summands are. -/
@[simp]
theorem isDegenerate_prod_iff : (P.prod Q).IsDegenerate ↔ P.IsDegenerate ∧ Q.IsDegenerate := by
  simp only [isDegenerate_iff, op_prod, rep_prod_apply, prodMap_mul_prodMap, star_prodMap,
    prodMap_inj, forall_and]
  tauto

/-- The opposite of a direct sum is the direct sum of the opposites. -/
theorem opposite_prod : (P.prod Q).opposite = P.opposite.prod Q.opposite :=
  KasparovCycle.ext (by simp [CStarModuleGrading.neg_prod])
    (NonUnitalStarAlgHom.ext fun _ ↦ by simp) (by simp [prodMap_neg])

theorem comap_prod (f : A' →⋆ₙₐ[ℂ] A) (hf : α'.IsGradedHom α f) :
    (P.prod Q).comap f hf = (P.comap f hf).prod (Q.comap f hf) :=
  KasparovCycle.ext (by simp) (NonUnitalStarAlgHom.ext fun _ ↦ by simp) (by simp)

theorem map_prod_prodCongr (U : CStarModuleUnitary B E E') (V : CStarModuleUnitary B F F') :
    (P.prod Q).map (.prodCongr U V) = (P.map U).prod (Q.map V) :=
  KasparovCycle.ext (by simp) (NonUnitalStarAlgHom.ext fun _ ↦ by simp) (by simp)

variable {P Q} in
/-- Direct sums of unitarily equivalent cycles are unitarily equivalent. -/
theorem IsUnitarilyEquivalent.prod {P' : KasparovCycle α β E'} {Q' : KasparovCycle α β F'}
    (hP : P.IsUnitarilyEquivalent P') (hQ : Q.IsUnitarilyEquivalent Q') :
    (P.prod Q).IsUnitarilyEquivalent (P'.prod Q') := by
  obtain ⟨U, rfl⟩ := isUnitarilyEquivalent_iff.1 hP
  obtain ⟨V, rfl⟩ := isUnitarilyEquivalent_iff.1 hQ
  exact isUnitarilyEquivalent_iff.2 ⟨_, P.map_prod_prodCongr Q U V⟩

/-- The direct sum of cycles is commutative up to unitary equivalence. -/
theorem isUnitarilyEquivalent_prod_comm : (P.prod Q).IsUnitarilyEquivalent (Q.prod P) :=
  isUnitarilyEquivalent_iff.2 ⟨.prodComm B E F, KasparovCycle.ext (by simp)
    (NonUnitalStarAlgHom.ext fun _ ↦ by simp) (by simp)⟩

/-- The direct sum of cycles is associative up to unitary equivalence. -/
theorem isUnitarilyEquivalent_prod_assoc :
    ((P.prod Q).prod R).IsUnitarilyEquivalent (P.prod (Q.prod R)) :=
  isUnitarilyEquivalent_iff.2 ⟨.prodAssoc B E F G, KasparovCycle.ext (by simp)
    (NonUnitalStarAlgHom.ext fun _ ↦ by simp) (by simp)⟩

/-- A cycle on a zero module is neutral for the direct sum, up to unitary equivalence. -/
theorem isUnitarilyEquivalent_prod_of_subsingleton [Subsingleton F] :
    (P.prod Q).IsUnitarilyEquivalent P :=
  isUnitarilyEquivalent_iff.2 ⟨.prodSubsingleton B E F, KasparovCycle.ext (by simp)
    (NonUnitalStarAlgHom.ext fun _ ↦ by simp) (by simp)⟩

end TauCeti.KasparovCycle
