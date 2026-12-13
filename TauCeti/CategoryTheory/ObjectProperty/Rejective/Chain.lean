/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Cosemisimple
public import TauCeti.CategoryTheory.ObjectProperty.Rejective.Transport
public import Mathlib.CategoryTheory.Functor.EpiMono
import TauCeti.CategoryTheory.ObjectProperty.Equivalence
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Total rejective chains

A chain of full additive subcategories runs strictly down from the whole category to the
zero objects. Cosemisimplicity tests each term in its predecessor, whereas total right or
left rejectivity tests every term in the original category.

The successive approximation criteria below separate these two ambient categories.
For total right rejectivity one can work one step at a time if the right approximations
are monic in the original category. In particular, successive right rejectivity suffices if
the inclusions preserve monomorphisms. The dual criterion uses epic left approximations.
All three chain conditions are invariant under additive equivalences.

## References

* M. Tsukamoto, *Strongly quasi-hereditary algebras and rejective subcategories*,
  Nagoya Mathematical Journal 237 (2020), 10–38, Definitions 3.17 and 3.19.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {n : ℕ}

/-- A strictly descending chain from the whole category to the zero objects, with
summand-closed additive terms and cosemisimple successive inclusions. In a preadditive
category finite product closure expresses closure under the available finite biproducts. -/
structure IsCosemisimpleChain (P : Fin (n + 1) → ObjectProperty C) : Prop where
  /-- The initial term is the ambient category. -/
  first : P 0 = ⊤
  /-- The final term consists of all zero objects. -/
  last : P (Fin.last n) = IsZero
  /-- Each inclusion is strict. -/
  strictAnti : StrictAnti P
  /-- Each term is closed under summands, hence also under isomorphisms. -/
  retracts : ∀ i, (P i).IsStableUnderRetracts
  /-- Each term is closed under finite sums. -/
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

variable {P : Fin (n + 1) → ObjectProperty C}

/-- In a total right rejective chain each term is right rejective in every earlier term. -/
theorem IsTotalRightRejectiveChain.isRightRejective_inverseImage_ι
    (h : IsTotalRightRejectiveChain P) {i j : Fin (n + 1)} (hij : i ≤ j) :
    ((P j).inverseImage (P i).ι).IsRightRejective :=
  (h.rightRejective j).inverseImage_ι (h.strictAnti.antitone hij)

/-- In a total left rejective chain each term is left rejective in every earlier term. -/
theorem IsTotalLeftRejectiveChain.isLeftRejective_inverseImage_ι
    (h : IsTotalLeftRejectiveChain P) {i j : Fin (n + 1)} (hij : i ≤ j) :
    ((P j).inverseImage (P i).ι).IsLeftRejective :=
  (h.leftRejective j).inverseImage_ι (h.strictAnti.antitone hij)

/-- Total right rejectivity is equivalent to the existence of successive right approximations
that remain monic in the original category. -/
theorem isTotalRightRejectiveChain_iff :
    IsTotalRightRejectiveChain P ↔ IsCosemisimpleChain P ∧
      ∀ (i : Fin n) (M : (P i.castSucc).FullSubcategory),
        ∃ (X : (P i.castSucc).FullSubcategory) (f : X ⟶ M),
          ((P i.succ).inverseImage (P i.castSucc).ι).IsRightApproximation f ∧ Mono f.hom := by
  refine ⟨fun h ↦ ⟨h.toIsCosemisimpleChain, fun i ↦
    (h.rightRejective i.succ).exists_rightApproximation_of_le
      (h.strictAnti Fin.castSucc_lt_succ).le⟩, ?_⟩
  rintro ⟨h, ha⟩
  refine ⟨h, fun i ↦ ?_⟩
  induction i using Fin.induction with
  | zero => rw [h.first]; exact isRightRejective_top
  | succ i ih => exact (ih.iff_of_le (h.strictAnti Fin.castSucc_lt_succ).le).2 (ha i)

/-- Total left rejectivity is equivalent to the existence of successive left approximations
that remain epic in the original category. -/
theorem isTotalLeftRejectiveChain_iff :
    IsTotalLeftRejectiveChain P ↔ IsCosemisimpleChain P ∧
      ∀ (i : Fin n) (M : (P i.castSucc).FullSubcategory),
        ∃ (X : (P i.castSucc).FullSubcategory) (f : M ⟶ X),
          ((P i.succ).inverseImage (P i.castSucc).ι).IsLeftApproximation f ∧ Epi f.hom := by
  refine ⟨fun h ↦ ⟨h.toIsCosemisimpleChain, fun i ↦
    (h.leftRejective i.succ).exists_leftApproximation_of_le
      (h.strictAnti Fin.castSucc_lt_succ).le⟩, ?_⟩
  rintro ⟨h, ha⟩
  refine ⟨h, fun i ↦ ?_⟩
  induction i using Fin.induction with
  | zero => rw [h.first]; exact isLeftRejective_top
  | succ i ih => exact (ih.iff_of_le (h.strictAnti Fin.castSucc_lt_succ).le).2 (ha i)

/-- If the inclusions preserve monomorphisms, right rejectivity inside the preceding
term suffices for total right rejectivity. -/
theorem IsCosemisimpleChain.isTotalRightRejectiveChain_iff_of_preservesMonomorphisms
    (h : IsCosemisimpleChain P) [∀ i : Fin n, (P i.castSucc).ι.PreservesMonomorphisms] :
    IsTotalRightRejectiveChain P ↔
      ∀ i : Fin n, ((P i.succ).inverseImage (P i.castSucc).ι).IsRightRejective := by
  refine ⟨fun ht i ↦ ht.isRightRejective_inverseImage_ι Fin.castSucc_lt_succ.le,
    fun hs ↦ isTotalRightRejectiveChain_iff.2 ⟨h, fun i M ↦ ?_⟩⟩
  obtain ⟨X, f, hf, hm⟩ :=
    (isRightRejective_iff_forall_exists_isRightApproximation_and_mono _).1 (hs i) M
  exact ⟨X, f, hf, (P i.castSucc).ι.map_mono f⟩

/-- If the inclusions preserve epimorphisms, left rejectivity inside the preceding
term suffices for total left rejectivity. -/
theorem IsCosemisimpleChain.isTotalLeftRejectiveChain_iff_of_preservesEpimorphisms
    (h : IsCosemisimpleChain P) [∀ i : Fin n, (P i.castSucc).ι.PreservesEpimorphisms] :
    IsTotalLeftRejectiveChain P ↔
      ∀ i : Fin n, ((P i.succ).inverseImage (P i.castSucc).ι).IsLeftRejective := by
  refine ⟨fun ht i ↦ ht.isLeftRejective_inverseImage_ι Fin.castSucc_lt_succ.le,
    fun hs ↦ isTotalLeftRejectiveChain_iff.2 ⟨h, fun i M ↦ ?_⟩⟩
  obtain ⟨X, f, hf, he⟩ :=
    (isLeftRejective_iff_forall_exists_isLeftApproximation_and_epi _).1 (hs i) M
  exact ⟨X, f, hf, (P i.castSucc).ι.map_epi f⟩

section Equivalence

variable (e : D ≌ C) [e.functor.Additive]

/-- Pulling back a cosemisimple chain along an additive equivalence gives a cosemisimple
chain of the same length. -/
theorem IsCosemisimpleChain.inverseImage (h : IsCosemisimpleChain P) :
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
    refine lt_of_le_not_ge (inverseImage_monotone (h.strictAnti hij).le _) fun hji ↦ ?_
    apply (h.strictAnti hij).not_ge
    intro X hX
    exact (P j).prop_of_iso (e.counitIso.app X)
      (hji _ ((P i).prop_of_iso (e.counitIso.app X).symm hX))
  · let E := e.congrFullSubcategory (Q := P i.castSucc) rfl
    refine (isCosemisimple_iff_of_equivalence E ?_ ?_).2 (h.cosemisimple i)
    · intro X hX
      simpa only [E, Equivalence.congrFullSubcategory_functor, prop_inverseImage_iff, ι_obj,
        lift_obj_obj, Functor.comp_obj] using hX
    · intro Y hY
      simp only [E, Equivalence.congrFullSubcategory_inverse, prop_inverseImage_iff, ι_obj,
        lift_obj_obj, Functor.comp_obj]
      exact (P i.succ).prop_of_iso (e.counitIso.app Y.obj).symm hY

/-- Cosemisimplicity of a chain of replete subcategories is invariant under additive
equivalence. -/
theorem isCosemisimpleChain_inverseImage_iff [∀ i, (P i).IsClosedUnderIsomorphisms] :
    IsCosemisimpleChain (fun i ↦ (P i).inverseImage e.functor) ↔ IsCosemisimpleChain P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.inverseImage e⟩
  have : e.symm.functor.Additive := e.inverse_additive
  have hinv (i) : ((P i).inverseImage e.functor).inverseImage e.symm.functor = P i :=
    (P i).inverseImage_functor_inverseImage_inverse e.symm
  simpa only [hinv] using h.inverseImage e.symm

/-- An additive equivalence pulls a total right rejective chain back to a total
right rejective chain of the same length. -/
theorem IsTotalRightRejectiveChain.inverseImage (h : IsTotalRightRejectiveChain P) :
    IsTotalRightRejectiveChain (fun i ↦ (P i).inverseImage e.functor) := by
  have := h.retracts
  refine ⟨h.toIsCosemisimpleChain.inverseImage e, fun i ↦ ?_⟩
  exact (isRightRejective_iff_of_equivalence e (fun _ hX ↦ hX)
    (fun Y ↦ (P i).prop_of_iso (e.counitIso.app Y).symm)).2 (h.rightRejective i)

/-- Total right rejectivity of a chain of replete subcategories is invariant under additive
equivalence. -/
theorem isTotalRightRejectiveChain_inverseImage_iff [∀ i, (P i).IsClosedUnderIsomorphisms] :
    IsTotalRightRejectiveChain (fun i ↦ (P i).inverseImage e.functor) ↔
      IsTotalRightRejectiveChain P := by
  refine ⟨fun h ↦ ⟨(isCosemisimpleChain_inverseImage_iff e).1 h.toIsCosemisimpleChain,
    fun i ↦ ?_⟩, fun h ↦ h.inverseImage e⟩
  exact (isRightRejective_iff_of_equivalence e (fun _ hX ↦ hX)
    (fun Y ↦ (P i).prop_of_iso (e.counitIso.app Y).symm)).1 (h.rightRejective i)

/-- An additive equivalence pulls a total left rejective chain back to a total
left rejective chain of the same length. -/
theorem IsTotalLeftRejectiveChain.inverseImage (h : IsTotalLeftRejectiveChain P) :
    IsTotalLeftRejectiveChain (fun i ↦ (P i).inverseImage e.functor) := by
  have := h.retracts
  refine ⟨h.toIsCosemisimpleChain.inverseImage e, fun i ↦ ?_⟩
  exact (isLeftRejective_iff_of_equivalence e (fun _ hX ↦ hX)
    (fun Y ↦ (P i).prop_of_iso (e.counitIso.app Y).symm)).2 (h.leftRejective i)

/-- Total left rejectivity of a chain of replete subcategories is invariant under additive
equivalence. -/
theorem isTotalLeftRejectiveChain_inverseImage_iff [∀ i, (P i).IsClosedUnderIsomorphisms] :
    IsTotalLeftRejectiveChain (fun i ↦ (P i).inverseImage e.functor) ↔
      IsTotalLeftRejectiveChain P := by
  refine ⟨fun h ↦ ⟨(isCosemisimpleChain_inverseImage_iff e).1 h.toIsCosemisimpleChain,
    fun i ↦ ?_⟩, fun h ↦ h.inverseImage e⟩
  exact (isLeftRejective_iff_of_equivalence e (fun _ hX ↦ hX)
    (fun Y ↦ (P i).prop_of_iso (e.counitIso.app Y).symm)).1 (h.leftRejective i)

end Equivalence

end CategoryTheory.ObjectProperty
