/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum
public import TauCeti.CategoryTheory.Exact.Stable.TrivialIdeal

/-!
# The `Ext¹` description of the trivial ideals of an exact category

For an exact structure `E`, the ideals `𝒫_E` of projectively trivial and `ℐ_E` of injectively
trivial morphisms are defined in `TauCeti/CategoryTheory/Exact/Stable/TrivialIdeal.lean` by
lifting and extension properties. By exactness of the `Hom`–`Ext` sequences at `Hom(X, Y)`,
`f : X ⟶ Y` is projectively trivial exactly when it kills `Ext¹` from the left,
`f^* = 0 : Ext¹_E(Y, W) → Ext¹_E(X, W)` for every object `W`, and injectively trivial exactly when
it kills `Ext¹` from the right, `f_* = 0 : Ext¹_E(W, X) → Ext¹_E(W, Y)` for every `W`. The
quotients `E/𝒫_E` and `E/ℐ_E` are the categories between which an Auslander–Reiten duality is an
equivalence, in exact categories that need not have enough projectives or injectives.

## Main results

* `TauCeti.ExactStructure.mem_projectivelyTrivialIdeal_iff_forall_ext1` and
  `TauCeti.ExactStructure.mem_injectivelyTrivialIdeal_iff_forall_ext1`: `f ∈ 𝒫_E` exactly when
  `f^* = 0` on `Ext¹_E(-, W)` for every `W`, and `f ∈ ℐ_E` exactly when `f_* = 0` on
  `Ext¹_E(W, -)` for every `W`.
* `TauCeti.ExactStructure.isProjective_iff_forall_ext1_eq_zero` and
  `TauCeti.ExactStructure.isInjective_iff_forall_ext1_eq_zero`: relative projectives and
  injectives are detected by the vanishing of `Ext¹`.
* For the split exact structure both ideals are the ideal of all morphisms.
* `TauCeti.ExactStructure.Ext1.pushout_eq_of_quotientFunctor_map_eq` and
  `TauCeti.ExactStructure.Ext1.pushoutLinearEquivOfIso`: cobase change depends only on the class
  of a morphism modulo `ℐ_E`, so an isomorphism modulo `ℐ_E` induces an isomorphism of `Ext¹`.

## References

* Osamu Iyama, Hiroyuki Nakaoka, Yann Palu, *Auslander–Reiten theory in extriangulated
  categories*, <https://arxiv.org/abs/1805.03776> (v3). Definition 1.21 and Remark 1.22 define the
  two ideals, there for extriangulated categories.
* Haruhisa Enomoto, *Classifications of exact structures and Cohen–Macaulay-finite algebras*,
  Adv. Math. **335** (2018), 838–877, <https://arxiv.org/abs/1705.02163>. Section A.2 treats the
  Ext-trivial morphisms of an exact category.
* Helmut Lenzing, Rosa Zuazua, *Auslander–Reiten duality for abelian categories*, Bol. Soc. Mat.
  Mexicana (3) **10** (2004), 169–177, Section 2, for projectively and injectively trivial
  morphisms of an abelian category.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

namespace ExactStructure

variable {E : ExactStructure C} {X Y : C}

/-! ### The `Ext¹` descriptions -/

/-- **The `Ext¹` description of `𝒫_E`.** A morphism `f : X ⟶ Y` is projectively trivial exactly
when its base change `f^* : Ext¹_E(Y, W) → Ext¹_E(X, W)` vanishes for every `W`. This is the
exactness of `Hom(X, Y') → Hom(X, Y) → Ext¹_E(X, K)` for every conflation `K ⟶ Y' ⟶ Y`. -/
theorem mem_projectivelyTrivialIdeal_iff_forall_ext1 {f : X ⟶ Y} :
    f ∈ E.projectivelyTrivialIdeal.hom X Y ↔ ∀ (W : C) (ξ : E.Ext1 Y W), ξ.pullback f = 0 := by
  rw [mem_projectivelyTrivialIdeal_iff]
  refine ⟨fun h W ξ ↦ ?_, fun h Y' p hp ↦ ?_⟩
  · induction ξ using Ext1.induction with
    | h e => exact (Ext1.mk_pullback_eq_zero_iff e f).mpr (h (E.isDeflation_g e.conflation))
  · obtain ⟨K, i, zero, hc⟩ := (E.isDeflation_iff p).mp hp
    exact (Ext1.mk_pullback_eq_zero_iff ⟨Y', i, p, zero, hc⟩ f).mp (h K _)

/-- **The `Ext¹` description of `ℐ_E`.** A morphism `f : X ⟶ Y` is injectively trivial exactly
when its cobase change `f_* : Ext¹_E(W, X) → Ext¹_E(W, Y)` vanishes for every `W`. This is the
exactness of `Hom(X', Y) → Hom(X, Y) → Ext¹_E(Z, Y)` for every conflation `X ⟶ X' ⟶ Z`. -/
theorem mem_injectivelyTrivialIdeal_iff_forall_ext1 {f : X ⟶ Y} :
    f ∈ E.injectivelyTrivialIdeal.hom X Y ↔ ∀ (W : C) (ξ : E.Ext1 W X), ξ.pushout f = 0 := by
  rw [mem_injectivelyTrivialIdeal_iff]
  refine ⟨fun h W ξ ↦ ?_, fun h X' i hi ↦ ?_⟩
  · induction ξ using Ext1.induction with
    | h e => exact (Ext1.mk_pushout_eq_zero_iff e f).mpr (h (E.isInflation_f e.conflation))
  · obtain ⟨Z, p, zero, hc⟩ := (E.isInflation_iff i).mp hi
    exact (Ext1.mk_pushout_eq_zero_iff ⟨X', i, p, zero, hc⟩ f).mp (h Z _)

/-- **An object `X` is relatively projective exactly when `Ext¹_E(X, -)` vanishes.** -/
theorem isProjective_iff_forall_ext1_eq_zero (X : C) :
    E.isProjective X ↔ ∀ (W : C) (ξ : E.Ext1 X W), ξ = 0 := by
  rw [← id_mem_projectivelyTrivialIdeal_iff, mem_projectivelyTrivialIdeal_iff_forall_ext1]
  simp only [Ext1.pullback_id]

/-- **An object `X` is relatively injective exactly when `Ext¹_E(-, X)` vanishes.** -/
theorem isInjective_iff_forall_ext1_eq_zero (X : C) :
    E.isInjective X ↔ ∀ (W : C) (ξ : E.Ext1 W X), ξ = 0 := by
  rw [← id_mem_injectivelyTrivialIdeal_iff, mem_injectivelyTrivialIdeal_iff_forall_ext1]
  simp only [Ext1.pushout_id]

/-! ### The split exact structure -/

/-- For the split exact structure every morphism is projectively trivial, since every `Ext¹`
vanishes. -/
@[simp]
theorem split_projectivelyTrivialIdeal :
    (ExactStructure.split C).projectivelyTrivialIdeal = ⊤ :=
  eq_top_iff.mpr <| MorphismIdeal.le_def.mpr fun _ _ _ _ ↦
    mem_projectivelyTrivialIdeal_iff_forall_ext1.mpr fun _ _ ↦ Subsingleton.elim _ _

/-- For the split exact structure every morphism is injectively trivial, since every `Ext¹`
vanishes. -/
@[simp]
theorem split_injectivelyTrivialIdeal :
    (ExactStructure.split C).injectivelyTrivialIdeal = ⊤ :=
  eq_top_iff.mpr <| MorphismIdeal.le_def.mpr fun _ _ _ _ ↦
    mem_injectivelyTrivialIdeal_iff_forall_ext1.mpr fun _ _ ↦ Subsingleton.elim _ _

namespace Ext1

variable {I : MorphismIdeal C} (hI : I ≤ E.injectivelyTrivialIdeal) {X' Z Z' : C}
include hI

/-- **Cobase change depends only on the class of a morphism modulo injectively trivial
morphisms**, or modulo any smaller ideal `I`, such as the maps through relative injectives
(`TauCeti.ExactStructure.injectiveStableIdeal_le_injectivelyTrivialIdeal`). -/
theorem pushout_eq_of_quotientFunctor_map_eq (ξ : E.Ext1 Z X) {f g : X ⟶ X'}
    (h : I.quotientFunctor.map f = I.quotientFunctor.map g) :
    ξ.pushout f = ξ.pushout g := by
  rw [MorphismIdeal.quotientFunctor_map_eq_iff] at h
  rw [← sub_eq_zero, sub_eq_add_neg, ← pushout_neg, ← pushout_add, ← sub_eq_add_neg]
  exact mem_injectivelyTrivialIdeal_iff_forall_ext1.mp (MorphismIdeal.le_def.mp hI _ h) Z ξ

variable (R : Type*) [Semiring R] [Linear R C]

/-- **Cobase change along an isomorphism modulo injectively trivial morphisms**: for
`α : X ≅ X'` in the quotient by an ideal `I ⊆ ℐ_E`, cobase change along representatives of `α`
and `α⁻¹` is an `R`-linear equivalence `Ext¹_E(Z, X) ≃ Ext¹_E(Z, X')`. -/
noncomputable def pushoutLinearEquivOfIso (α : I.quotientFunctor.obj X ≅ I.quotientFunctor.obj X') :
    E.Ext1 Z X ≃ₗ[R] E.Ext1 Z X' :=
  { pushoutLinearMap R (I.quotientFunctor.preimage α.hom) with
    invFun ξ := ξ.pushout (I.quotientFunctor.preimage α.inv)
    left_inv ξ := by
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, pushoutLinearMap_apply,
        pushout_pushout]
      rw [pushout_eq_of_quotientFunctor_map_eq hI ξ (g := 𝟙 X) (by simp), pushout_id]
    right_inv ξ := by
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, pushoutLinearMap_apply,
        pushout_pushout]
      rw [pushout_eq_of_quotientFunctor_map_eq hI ξ (g := 𝟙 X') (by simp), pushout_id] }

/-- Cobase change along an isomorphism modulo `I` is cobase change along any representative. -/
theorem pushoutLinearEquivOfIso_apply (α : I.quotientFunctor.obj X ≅ I.quotientFunctor.obj X')
    (a : X ⟶ X') (ha : I.quotientFunctor.map a = α.hom) (ξ : E.Ext1 Z X) :
    pushoutLinearEquivOfIso hI R α ξ = ξ.pushout a :=
  (pushoutLinearMap_apply R _ ξ).trans
    (pushout_eq_of_quotientFunctor_map_eq hI ξ (by rw [Functor.map_preimage, ha]))

/-- The inverse of cobase change along an isomorphism modulo `I` is cobase change along any
representative of the inverse. -/
theorem pushoutLinearEquivOfIso_symm_apply
    (α : I.quotientFunctor.obj X ≅ I.quotientFunctor.obj X') (b : X' ⟶ X)
    (hb : I.quotientFunctor.map b = α.inv) (ξ : E.Ext1 Z X') :
    (pushoutLinearEquivOfIso hI R α).symm ξ = ξ.pushout b :=
  pushout_eq_of_quotientFunctor_map_eq hI ξ (by rw [Functor.map_preimage, hb])

/-- Cobase change along an isomorphism modulo `I` commutes with base change. -/
theorem pushoutLinearEquivOfIso_pullback
    (α : I.quotientFunctor.obj X ≅ I.quotientFunctor.obj X') (ξ : E.Ext1 Z X) (u : Z' ⟶ Z) :
    (pushoutLinearEquivOfIso hI R α ξ).pullback u =
      pushoutLinearEquivOfIso hI R α (ξ.pullback u) := by
  have ha := I.quotientFunctor.map_preimage α.hom
  rw [pushoutLinearEquivOfIso_apply hI R α _ ha, pushoutLinearEquivOfIso_apply hI R α _ ha,
    pushout_pullback]

/-- The inverse of cobase change along an isomorphism modulo `I` commutes with base change. -/
theorem pushoutLinearEquivOfIso_symm_pullback
    (α : I.quotientFunctor.obj X ≅ I.quotientFunctor.obj X') (ξ : E.Ext1 Z X') (u : Z' ⟶ Z) :
    (pushoutLinearEquivOfIso hI R α).symm (ξ.pullback u) =
      ((pushoutLinearEquivOfIso hI R α).symm ξ).pullback u := by
  have hb := I.quotientFunctor.map_preimage α.inv
  rw [pushoutLinearEquivOfIso_symm_apply hI R α _ hb,
    pushoutLinearEquivOfIso_symm_apply hI R α _ hb, pushout_pullback]

/-- **A commuting square modulo `I` gives a commuting square on `Ext¹`.** If `a : X ⟶ Y` and
`a' : X' ⟶ Y'` are compatible with isomorphisms `α : X ≅ X'` and `β : Y ≅ Y'` modulo `I`, then
cobase change along `a` and along `a'` correspond under the induced isomorphisms of `Ext¹`. -/
theorem pushoutLinearEquivOfIso_symm_pushout {Y Y' : C}
    (α : I.quotientFunctor.obj X ≅ I.quotientFunctor.obj X')
    (β : I.quotientFunctor.obj Y ≅ I.quotientFunctor.obj Y') {a : X ⟶ Y} {a' : X' ⟶ Y'}
    (h : I.quotientFunctor.map a ≫ β.hom = α.hom ≫ I.quotientFunctor.map a')
    (ξ : E.Ext1 Z X') :
    (pushoutLinearEquivOfIso hI R β).symm (ξ.pushout a') =
      ((pushoutLinearEquivOfIso hI R α).symm ξ).pushout a := by
  have hb := I.quotientFunctor.map_preimage α.inv
  have hb' := I.quotientFunctor.map_preimage β.inv
  rw [pushoutLinearEquivOfIso_symm_apply hI R β _ hb',
    pushoutLinearEquivOfIso_symm_apply hI R α _ hb, pushout_pushout, pushout_pushout]
  refine pushout_eq_of_quotientFunctor_map_eq hI ξ ?_
  rw [Functor.map_comp, Functor.map_comp, hb, hb', Iso.eq_inv_comp, ← Category.assoc,
    Iso.comp_inv_eq]
  exact h.symm

end Ext1

end ExactStructure

end TauCeti
