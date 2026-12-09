/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.FactorThrough
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic
import TauCeti.CategoryTheory.Preadditive.Radical.Functor

/-!
# Cosemisimple full subcategories

A full subcategory is cosemisimple when the quotient by its factorization ideal has zero
Jacobson radical. In a Krull–Schmidt category this can be tested on morphisms into each
indecomposable outside the subcategory. If the subcategory is stable under retracts, its
factorization ideal must agree with the radical on each such target. The source is arbitrary.

## References

* M. Tsukamoto, *Strongly quasi-hereditary algebras and rejective subcategories*, Nagoya
  Mathematical Journal 237 (2020), 10–38, Definition 3.17 and the remark following it.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits TauCeti

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- An object property is cosemisimple if its factor quotient has zero Jacobson radical. -/
def IsCosemisimple (P : ObjectProperty C) : Prop :=
  jacobsonRadicalIdeal P.factorIdeal.Quotient = ⊥

/-- The quotient by the factorization ideal has zero radical precisely when `P` is
cosemisimple. -/
theorem isCosemisimple_iff (P : ObjectProperty C) :
    P.IsCosemisimple ↔ jacobsonRadicalIdeal P.factorIdeal.Quotient = ⊥ := Iff.rfl

/-- The factorization ideal consists of radical maps into an object with local endomorphism
ring if that object is not a retract of a `P`-object. -/
theorem factorIdeal_hom_le_jacobsonRadical (P : ObjectProperty C) {X : C} [IsLocalRing (End X)]
    (hX : ¬ P.retractClosure X) (Y : C) : P.factorIdeal.hom Y X ≤ jacobsonRadical Y X := by
  refine factorIdeal_hom_le_iff.2 fun hZ i p ↦ mem_jacobsonRadical_iff_not_isSplitEpi.2 ?_
  intro h
  obtain ⟨⟨s, hs⟩⟩ := h.exists_splitEpi
  exact hX (prop_retractClosure hZ ⟨s ≫ i, p, by simpa only [Category.assoc] using hs⟩)

/-- For a cosemisimple subcategory, the factorization ideal agrees with the radical on maps
into an object with local endomorphism ring outside its closure under retracts. -/
theorem IsCosemisimple.factorIdeal_hom_eq_jacobsonRadical {P : ObjectProperty C}
    (hP : P.IsCosemisimple) {X : C} [IsLocalRing (End X)] (hX : ¬ P.retractClosure X) (Y : C) :
    P.factorIdeal.hom Y X = jacobsonRadical Y X := by
  have hle : jacobsonRadicalIdeal C ≤ P.factorIdeal := by
    simpa only [MorphismIdeal.kerIdeal_quotientFunctor] using
      P.factorIdeal.quotientFunctor.jacobsonRadicalIdeal_le_kerIdeal hP
  exact le_antisymm (P.factorIdeal_hom_le_jacobsonRadical hX Y) fun f hf ↦
    MorphismIdeal.le_def.1 hle f (by simpa only [jacobsonRadicalIdeal_hom] using hf)

section KrullSchmidt

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable [HasFiniteBiproducts C] [IsKrullSchmidt C]

/-- If all radical maps into the indecomposables outside `P` lie in its factorization ideal,
then the quotient by that ideal has zero radical. -/
theorem isCosemisimple_of_jacobsonRadical_le (P : ObjectProperty C)
    (h : ∀ X, Indecomposable X → ¬ P X → ∀ Y, jacobsonRadical Y X ≤ P.factorIdeal.hom Y X) :
    P.IsCosemisimple := by
  refine le_antisymm (MorphismIdeal.le_def.mpr fun X Y f hf ↦ ?_) bot_le
  obtain ⟨f, rfl⟩ := P.factorIdeal.quotientFunctor.map_surjective (X := X.as) (Y := Y.as) f
  rw [jacobsonRadicalIdeal_hom] at hf
  rw [MorphismIdeal.mem_bot, MorphismIdeal.quotientFunctor_map_eq_zero_iff]
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsKrullSchmidt.exists_iso_biproduct Y.as
  have hm : f ≫ e.hom ∈ P.factorIdeal.hom X.as (⨁ S) := by
    refine (P.factorIdeal.mem_biproduct_right_iff S).2 fun i ↦ ?_
    set g := (f ≫ e.hom) ≫ biproduct.π S i with hg_def
    by_cases hi : P (S i)
    · simpa only [Category.comp_id] using comp_mem_factorIdeal hi g (𝟙 _)
    have := hS i
    by_cases hg : IsSplitEpi g
    · have hq : P.factorIdeal.quotientFunctor.map g ∈
          jacobsonRadical X (P.factorIdeal.quotientFunctor.obj (S i)) := by
        simpa only [hg_def, Functor.map_comp, Category.assoc] using
          comp_mem_jacobsonRadical_right hf (P.factorIdeal.quotientFunctor.map
            (e.hom ≫ biproduct.π S i))
      exact (P.factorIdeal.quotientFunctor_map_eq_zero_iff (f := g)).mp
        ((isZero_of_isSplitEpi_of_mem_jacobsonRadical hq).eq_of_tgt _ _)
    · exact h _ ((IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).2 (hS i)) hi _
        (mem_jacobsonRadical_iff_not_isSplitEpi.2 hg)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    P.factorIdeal.comp_mem_right e.inv hm

/-- In a Krull–Schmidt category, Tsukamoto's criterion says that a retract-closed `P` is
cosemisimple if and only if, for every indecomposable `X` outside `P` and every object `Y`, the
factorization ideal and the Jacobson radical agree on morphisms `Y ⟶ X`. -/
theorem isCosemisimple_iff_factorIdeal_hom_eq_jacobsonRadical (P : ObjectProperty C)
    [P.IsStableUnderRetracts] : P.IsCosemisimple ↔
      ∀ X, Indecomposable X → ¬ P X → ∀ Y, P.factorIdeal.hom Y X = jacobsonRadical Y X := by
  refine ⟨fun hP X hX hn Y ↦ ?_, fun h ↦ P.isCosemisimple_of_jacobsonRadical_le
    fun X hX hn Y ↦ (h X hX hn Y).ge⟩
  have := (IsKrullSchmidt.indecomposable_iff_isLocalRing_end X).1 hX
  exact hP.factorIdeal_hom_eq_jacobsonRadical (by rwa [P.retractClosure_eq_self]) Y

end KrullSchmidt

/-- Cosemisimplicity is invariant under an additive equivalence whose functor and inverse
carry the respective object properties to one another. -/
theorem isCosemisimple_iff_of_equivalence {P : ObjectProperty C} {Q : ObjectProperty D}
    (e : C ≌ D) [e.functor.Additive] (hPQ : ∀ X, P X → Q (e.functor.obj X))
    (hQP : ∀ Y, Q Y → P (e.inverse.obj Y)) : P.IsCosemisimple ↔ Q.IsCosemisimple := by
  have hI : P.factorIdeal = Q.factorIdeal.comap e.functor := by
    refine le_antisymm (factorIdeal_le_comap e.functor hPQ) ?_
    simpa only [MorphismIdeal.comap_functor_comap_inverse] using
      MorphismIdeal.comap_mono e.functor (factorIdeal_le_comap e.inverse hQP)
  let e' := MorphismIdeal.mapEquivalence e P.factorIdeal Q.factorIdeal hI
  exact ⟨e'.inverse.jacobsonRadicalIdeal_eq_bot, e'.functor.jacobsonRadicalIdeal_eq_bot⟩

end CategoryTheory.ObjectProperty
