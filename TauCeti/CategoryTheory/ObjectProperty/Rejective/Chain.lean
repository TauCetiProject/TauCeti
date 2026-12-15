/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Cosemisimple
public import TauCeti.CategoryTheory.ObjectProperty.Rejective.Transport
import TauCeti.CategoryTheory.ObjectProperty.Approximation.FullSubcategory
import TauCeti.CategoryTheory.ObjectProperty.Equivalence

/-!
# Total rejective chains

A chain descends strictly from the whole category to the zero objects. Its terms are full
subcategories closed under retracts and existing finite biproducts. Each successor must be
cosemisimple in its predecessor. Total right or left rejectivity requires every term to be
right or left rejective in the original category.

For a cosemisimple chain, total right rejectivity is equivalent to the existence of
successive right approximations that are monic in the original category. In particular,
successive right rejectivity suffices if the inclusions preserve monomorphisms. The dual
criterion uses left approximations that are epic in the original category.
All three chain conditions are invariant under additive equivalences.

## References

* M. Tsukamoto, *Strongly quasi-hereditary algebras and rejective subcategories*,
  Nagoya Mathematical Journal 237 (2020), 10–38, Definitions 3.17 and 3.19.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.ObjectProperty CategoryTheory.Limits

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {n : ℕ}

/-- A strictly descending chain of full subcategories from the whole category to the zero
objects. Each term is closed under retracts and existing finite biproducts, and each
successor is cosemisimple in its predecessor. -/
structure IsCosemisimpleChain (P : Fin (n + 1) → ObjectProperty C) : Prop where
  /-- The initial term is the ambient category. -/
  first : P 0 = ⊤
  /-- The final term consists of all zero objects. -/
  last : P (Fin.last n) = IsZero
  /-- Each inclusion is strict. -/
  strictAnti : StrictAnti P
  /-- Each term is closed under summands, hence also under isomorphisms. -/
  retracts : ∀ i, (P i).IsStableUnderRetracts
  /-- Each term is closed under existing finite products, hence under existing finite
  biproducts in the preadditive category. -/
  finiteProducts : ∀ i, (P i).IsClosedUnderFiniteProducts
  /-- The quotient of each term by maps through its successor has zero radical. -/
  cosemisimple : ∀ i : Fin n, ((P i.succ).inverseImage (P i.castSucc).ι).IsCosemisimple

/-- A total right rejective chain is a cosemisimple chain whose terms are right rejective
in the original category. -/
structure IsTotalRightRejectiveChain (P : Fin (n + 1) → ObjectProperty C) : Prop
    extends IsCosemisimpleChain P where
  /-- Each term admits monic right approximations of all ambient objects. -/
  rightRejective : ∀ i, (P i).IsRightRejective

/-- A total left rejective chain is a cosemisimple chain whose terms are left rejective
in the original category. -/
structure IsTotalLeftRejectiveChain (P : Fin (n + 1) → ObjectProperty C) : Prop
    extends IsCosemisimpleChain P where
  /-- Each term admits epic left approximations of all ambient objects. -/
  leftRejective : ∀ i, (P i).IsLeftRejective

attribute [to_dual existing IsTotalLeftRejectiveChain] IsTotalRightRejectiveChain

variable {P : Fin (n + 1) → ObjectProperty C}

/-- In a total right rejective chain each term is right rejective in every earlier term. -/
@[to_dual IsTotalLeftRejectiveChain.isLeftRejective_inverseImage_ι
  /-- In a total left rejective chain each term is left rejective in every earlier term. -/]
theorem IsTotalRightRejectiveChain.isRightRejective_inverseImage_ι
    (h : IsTotalRightRejectiveChain P) {i j : Fin (n + 1)} (hij : i ≤ j) :
    ((P j).inverseImage (P i).ι).IsRightRejective :=
  (h.rightRejective j).inverseImage_ι (h.strictAnti.antitone hij)

/-- For a cosemisimple chain, total right rejectivity is equivalent to the existence of
successive right approximations that remain monic in the original category. -/
@[to_dual isTotalLeftRejectiveChain_iff
  /-- For a cosemisimple chain, total left rejectivity is equivalent to the existence of
  successive left approximations that remain epic in the original category. -/]
theorem isTotalRightRejectiveChain_iff :
    IsTotalRightRejectiveChain P ↔ IsCosemisimpleChain P ∧
      ∀ (i : Fin n) (M : (P i.castSucc).FullSubcategory),
        ∃ (X : (P i.castSucc).FullSubcategory) (f : X ⟶ M),
          ((P i.succ).inverseImage (P i.castSucc).ι).IsRightApproximation f ∧ Mono f.hom := by
  refine ⟨fun h ↦ ⟨h.toIsCosemisimpleChain, fun i ↦
    (h.rightRejective i.succ).exists_isRightApproximation_and_mono_of_le
      (h.strictAnti Fin.castSucc_lt_succ).le⟩, ?_⟩
  rintro ⟨h, ha⟩
  refine ⟨h, fun i ↦ ?_⟩
  induction i using Fin.induction with
  | zero => rw [h.first]; exact isRightRejective_top
  | succ i ih =>
    exact (ih.isRightRejective_iff_of_le (h.strictAnti Fin.castSucc_lt_succ).le).2 (ha i)

/-- For a cosemisimple chain whose inclusions preserve monomorphisms, right rejectivity
inside the preceding term suffices for total right rejectivity. -/
@[to_dual IsCosemisimpleChain.isTotalLeftRejectiveChain_iff_of_preservesEpimorphisms
  /-- For a cosemisimple chain whose inclusions preserve epimorphisms, left rejectivity
  inside the preceding term suffices for total left rejectivity. -/]
theorem IsCosemisimpleChain.isTotalRightRejectiveChain_iff_of_preservesMonomorphisms
    (h : IsCosemisimpleChain P) [∀ i : Fin n, (P i.castSucc).ι.PreservesMonomorphisms] :
    IsTotalRightRejectiveChain P ↔
      ∀ i : Fin n, ((P i.succ).inverseImage (P i.castSucc).ι).IsRightRejective := by
  refine ⟨fun ht i ↦ ht.isRightRejective_inverseImage_ι Fin.castSucc_lt_succ.le,
    fun hs ↦ isTotalRightRejectiveChain_iff.2 ⟨h, fun i M ↦ ?_⟩⟩
  obtain ⟨X, f, hf, hm⟩ :=
    (isRightRejective_iff_forall_exists_isRightApproximation_and_mono _).1 (hs i) M
  exact ⟨X, f, hf, (P i.castSucc).ι.map_mono f⟩

section Equivalence

/-- Pulling back a cosemisimple chain along an additive equivalence gives a cosemisimple
chain of the same length. -/
theorem IsCosemisimpleChain.inverseImage (h : IsCosemisimpleChain P)
    (e : D ≌ C) [e.functor.Additive] :
    IsCosemisimpleChain (fun i ↦ (P i).inverseImage e.functor) := by
  have hret := h.retracts
  have hprod := h.finiteProducts
  refine ⟨?_, ?_, ?_, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ ?_⟩
  · rw [h.first]
    ext
    simp
  · rw [h.last]
    ext X
    exact ⟨IsZero.of_full_of_faithful_of_isZero e.functor X, e.functor.map_isZero⟩
  · intro i j hij
    simpa only [lt_iff_le_not_ge, inverseImage_le_inverseImage_iff] using h.strictAnti hij
  · let E := e.congrFullSubcategory (Q := P i.castSucc) rfl
    refine (isCosemisimple_iff_of_equivalence E ?_ ?_).2 (h.cosemisimple i)
    · intro X hX
      simpa [E] using hX
    · intro Y hY
      simpa [E] using ((P i.succ).prop_inverseImage_inverse_obj_iff e Y.obj).2 hY

/-- Cosemisimplicity of a chain of replete subcategories is invariant under additive
equivalence. -/
theorem _root_.CategoryTheory.Equivalence.isCosemisimpleChain_inverseImage_iff
    (e : D ≌ C) [e.functor.Additive] [∀ i, (P i).IsClosedUnderIsomorphisms] :
    IsCosemisimpleChain (fun i ↦ (P i).inverseImage e.functor) ↔ IsCosemisimpleChain P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.inverseImage e⟩
  have : e.symm.functor.Additive := e.inverse_additive
  have hinv (i) : ((P i).inverseImage e.functor).inverseImage e.symm.functor = P i :=
    (P i).inverseImage_functor_inverseImage_inverse e.symm
  simpa only [hinv] using h.inverseImage e.symm

/-- An additive equivalence pulls a total right rejective chain back to a total
right rejective chain of the same length. -/
@[to_dual
  /-- An additive equivalence pulls a total left rejective chain back to a total
  left rejective chain of the same length. -/]
theorem IsTotalRightRejectiveChain.inverseImage (h : IsTotalRightRejectiveChain P)
    (e : D ≌ C) [e.functor.Additive] :
    IsTotalRightRejectiveChain (fun i ↦ (P i).inverseImage e.functor) := by
  have := h.retracts
  refine ⟨h.toIsCosemisimpleChain.inverseImage e, fun i ↦ ?_⟩
  exact ((P i).isRightRejective_inverseImage_iff e).2 (h.rightRejective i)

/-- Total right rejectivity of a chain of replete subcategories is invariant under additive
equivalence. -/
@[to_dual _root_.CategoryTheory.Equivalence.isTotalLeftRejectiveChain_inverseImage_iff
  /-- Total left rejectivity of a chain of replete subcategories is invariant under additive
  equivalence. -/]
theorem _root_.CategoryTheory.Equivalence.isTotalRightRejectiveChain_inverseImage_iff
    (e : D ≌ C) [e.functor.Additive] [∀ i, (P i).IsClosedUnderIsomorphisms] :
    IsTotalRightRejectiveChain (fun i ↦ (P i).inverseImage e.functor) ↔
      IsTotalRightRejectiveChain P := by
  refine ⟨fun h ↦ ⟨e.isCosemisimpleChain_inverseImage_iff.1 h.toIsCosemisimpleChain,
    fun i ↦ ?_⟩, fun h ↦ h.inverseImage e⟩
  exact ((P i).isRightRejective_inverseImage_iff e).1 (h.rightRejective i)

end Equivalence

end TauCeti
