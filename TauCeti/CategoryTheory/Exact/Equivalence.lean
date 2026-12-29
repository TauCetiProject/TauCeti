/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.CategoryTheory.Exact.Functor
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Square
import Mathlib.CategoryTheory.Abelian.ShortExact
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Transporting exact structures along equivalences

An additive equivalence transports a Quillen exact structure to its target. A short complex in
the target is distinguished precisely when its image under the inverse equivalence is
distinguished. This file verifies all six exact-category axioms for that transported class and
shows that both functors of the equivalence preserve and reflect conflations.

It also introduces exact equivalences between two given exact structures, the isomorphisms of
exact categories: equivalences whose functor and inverse both preserve conflations, which is the
data that `TauCeti.ExactK0.mapEquiv` uses to identify exact Grothendieck groups.

## Main definitions and results

* `TauCeti.ExactStructure.transport`: the exact structure transported along an additive
  equivalence.
* `TauCeti.ExactStructure.transport_conflation_iff`,
  `TauCeti.ExactStructure.transport_isInflation_iff` and
  `TauCeti.ExactStructure.transport_isDeflation_iff`: the defining characterizations of its
  conflations, inflations and deflations.
* `TauCeti.ExactStructure.isConflationExact_functor_transport` and
  `TauCeti.ExactStructure.reflectsConflations_functor_transport`: the forward equivalence
  preserves and reflects conflations.
* `TauCeti.ExactStructure.isConflationExact_inverse_iff_reflectsConflations`: for an equivalence
  between two *given* exact structures, conflation-exactness of the inverse is the same
  condition as reflection of conflations by the forward functor.
* `TauCeti.ExactEquiv`: an exact equivalence, namely an equivalence of additive categories
  whose functor and whose inverse are both conflation-exact, with its identity
  (`TauCeti.ExactEquiv.refl`), inverse (`TauCeti.ExactEquiv.symm`), composite
  (`TauCeti.ExactEquiv.trans`) and opposite (`TauCeti.ExactEquiv.op`).
* `TauCeti.ExactEquiv.ofReflectsConflations` and `TauCeti.ExactEquiv.exists_equiv_eq_iff`: an
  additive equivalence is exact as soon as its functor is conflation-exact and reflects
  conflations.
* `TauCeti.ExactEquiv.eq_abelian`: an exact equivalence between abelian categories out of the
  canonical exact structure is one onto the canonical exact structure.
* `TauCeti.ExactStructure.transportExactEquiv`: an additive equivalence is an exact equivalence
  onto the transported exact structure.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>, Section 5.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace ExactStructure

variable {C : Type u₁} {D : Type u₂}

section ConflationClass

variable [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Category.{v₂} D] [Preadditive D]

/-- The conflation class transported along an additive equivalence. A target short complex is
distinguished when applying the inverse equivalence produces a source conflation. -/
private noncomputable def transportConflationClass (E : ExactStructure C) (e : C ≌ D)
    [e.functor.Additive] : ConflationClass D where
  Conflation S := E.Conflation (S.map e.inverse)
  isKernelCokernelPair S hS := by
    have hpair := (E.isKernelCokernelPair (S.map e.inverse) hS).map e.functor
    exact hpair.of_iso (by
      simpa only [ShortComplex.map_comp, ShortComplex.map_id] using
        (S.mapNatIso e.counitIso))
  isClosedUnderIsomorphisms :=
    { of_iso := fun i hS ↦ E.conflation_of_iso (e.inverse.mapShortComplex.mapIso i) hS }

/-- A morphism is an inflation in the transported conflation class exactly when its image under
the inverse equivalence is an inflation. -/
private theorem transportConflationClass_inflations (E : ExactStructure C) (e : C ≌ D)
    [e.functor.Additive] :
    (transportConflationClass E e).inflations = E.inflations.inverseImage e.inverse := by
  ext X Y i
  constructor
  · intro hi
    obtain ⟨Z, p, zero, hS⟩ :=
      (ConflationClass.isInflation_iff (transportConflationClass E e) i).mp hi
    rw [MorphismProperty.inverseImage_iff]
    exact (ConflationClass.isInflation_iff E.toConflationClass _).mpr
      ⟨e.inverse.obj Z, e.inverse.map p, by
        rw [← e.inverse.map_comp, zero, e.inverse.map_zero], hS⟩
  · intro hi
    rw [MorphismProperty.inverseImage_iff] at hi
    obtain ⟨Z, p, zero, hS⟩ :=
      (ConflationClass.isInflation_iff E.toConflationClass _).mp hi
    let S := ShortComplex.mk (e.inverse.map i) p zero
    have hmap : (transportConflationClass E e).IsInflation
        (e.functor.map (e.inverse.map i)) := by
      have hmapS : (transportConflationClass E e).Conflation (S.map e.functor) :=
        E.conflation_of_iso (by
          simpa only [ShortComplex.map_comp, ShortComplex.map_id] using
            (S.mapNatIso e.unitIso)) hS
      exact ConflationClass.isInflation_f (transportConflationClass E e) hmapS
    exact ((transportConflationClass E e).inflations.arrow_mk_iso_iff
      (((Functor.mapArrowFunctor D D).mapIso e.counitIso).app (Arrow.mk i))).mp hmap

/-- A morphism is a deflation in the transported conflation class exactly when its image under
the inverse equivalence is a deflation. -/
private theorem transportConflationClass_deflations (E : ExactStructure C) (e : C ≌ D)
    [e.functor.Additive] :
    (transportConflationClass E e).deflations = E.deflations.inverseImage e.inverse := by
  ext Y Z p
  constructor
  · intro hp
    obtain ⟨X, i, zero, hS⟩ :=
      (ConflationClass.isDeflation_iff (transportConflationClass E e) p).mp hp
    rw [MorphismProperty.inverseImage_iff]
    exact (ConflationClass.isDeflation_iff E.toConflationClass _).mpr
      ⟨e.inverse.obj X, e.inverse.map i, by
        rw [← e.inverse.map_comp, zero, e.inverse.map_zero], hS⟩
  · intro hp
    rw [MorphismProperty.inverseImage_iff] at hp
    obtain ⟨X, i, zero, hS⟩ :=
      (ConflationClass.isDeflation_iff E.toConflationClass _).mp hp
    let S := ShortComplex.mk i (e.inverse.map p) zero
    have hmap : (transportConflationClass E e).IsDeflation
        (e.functor.map (e.inverse.map p)) := by
      have hmapS : (transportConflationClass E e).Conflation (S.map e.functor) :=
        E.conflation_of_iso (by
          simpa only [ShortComplex.map_comp, ShortComplex.map_id] using
            (S.mapNatIso e.unitIso)) hS
      exact ConflationClass.isDeflation_g (transportConflationClass E e) hmapS
    exact ((transportConflationClass E e).deflations.arrow_mk_iso_iff
      (((Functor.mapArrowFunctor D D).mapIso e.counitIso).app (Arrow.mk p))).mp hmap

/-- A morphism is an inflation in the transported conflation class exactly when its image under
the inverse equivalence is an inflation. -/
private theorem transportConflationClass_isInflation_iff (E : ExactStructure C) (e : C ≌ D)
    [e.functor.Additive] {X Y : D} (i : X ⟶ Y) :
    (transportConflationClass E e).IsInflation i ↔ E.IsInflation (e.inverse.map i) := by
  have h : (transportConflationClass E e).inflations i ↔
      E.inflations.inverseImage e.inverse i := by
    rw [transportConflationClass_inflations]
  exact h

/-- A morphism is a deflation in the transported conflation class exactly when its image under
the inverse equivalence is a deflation. -/
private theorem transportConflationClass_isDeflation_iff (E : ExactStructure C) (e : C ≌ D)
    [e.functor.Additive] {Y Z : D} (p : Y ⟶ Z) :
    (transportConflationClass E e).IsDeflation p ↔ E.IsDeflation (e.inverse.map p) := by
  have h : (transportConflationClass E e).deflations p ↔
      E.deflations.inverseImage e.inverse p := by
    rw [transportConflationClass_deflations]
  exact h

end ConflationClass

section MorphismProperty

variable [Category.{v₁} C] [Category.{v₂} D]

private theorem inverseImageHasPushouts (P : MorphismProperty C) [P.HasPushouts]
    (e : C ≌ D) : (P.inverseImage e.inverse).HasPushouts := by
  constructor
  intro X Y S f g hf
  let _ : HasPushout (e.inverse.map f) (e.inverse.map g) :=
    MorphismProperty.HasPushouts.hasPushout (e.inverse.map g) hf
  let _ : HasColimit (span f g ⋙ e.inverse) :=
    hasColimit_of_iso (spanCompIso e.inverse f g)
  exact CategoryTheory.Adjunction.hasColimit_of_comp_equivalence (span f g) e.inverse

private theorem inverseImageIsStableUnderCobaseChange (P : MorphismProperty C)
    [P.IsStableUnderCobaseChange] (e : C ≌ D) :
    (P.inverseImage e.inverse).IsStableUnderCobaseChange := by
  constructor
  intro A A' B B' f g f' g' sq hf
  exact MorphismProperty.IsStableUnderCobaseChange.of_isPushout (P := P)
    (sq.map e.inverse) hf

private theorem inverseImageHasPullbacks (P : MorphismProperty C) [P.HasPullbacks]
    (e : C ≌ D) : (P.inverseImage e.inverse).HasPullbacks := by
  constructor
  intro X Y S f g hf
  let _ : HasPullback (e.inverse.map f) (e.inverse.map g) :=
    MorphismProperty.HasPullbacks.hasPullback (e.inverse.map g) hf
  let _ : HasLimit (cospan f g ⋙ e.inverse) :=
    hasLimit_of_iso (cospanCompIso e.inverse f g).symm
  exact CategoryTheory.Adjunction.hasLimit_of_comp_equivalence (cospan f g) e.inverse

end MorphismProperty

variable [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]

/-- Transport an exact structure along an additive equivalence. The distinguished short
complexes in the target are those whose images under the inverse equivalence are distinguished
in the source. -/
noncomputable def transport (E : ExactStructure C) (e : C ≌ D) [e.functor.Additive] :
    ExactStructure D where
  toConflationClass := transportConflationClass E e
  isInflation_id X := by
    rw [transportConflationClass_isInflation_iff]
    simpa using E.isInflation_id (e.inverse.obj X)
  isDeflation_id X := by
    rw [transportConflationClass_isDeflation_iff]
    simpa using E.isDeflation_id (e.inverse.obj X)
  isInflation_comp i j hi hj := by
    rw [transportConflationClass_isInflation_iff] at hi hj ⊢
    simpa only [e.inverse.map_comp] using E.isInflation_comp _ _ hi hj
  isDeflation_comp p q hp hq := by
    rw [transportConflationClass_isDeflation_iff] at hp hq ⊢
    simpa only [e.inverse.map_comp] using E.isDeflation_comp _ _ hp hq
  hasPushouts_inflations := by
    rw [transportConflationClass_inflations]
    exact inverseImageHasPushouts E.inflations e
  isStableUnderCobaseChange_inflations := by
    rw [transportConflationClass_inflations]
    exact inverseImageIsStableUnderCobaseChange E.inflations e
  hasPullbacks_deflations := by
    rw [transportConflationClass_deflations]
    exact inverseImageHasPullbacks E.deflations e
  isStableUnderBaseChange_deflations := by
    rw [transportConflationClass_deflations]
    infer_instance

/-- A short complex is a conflation in the transported exact structure exactly when its image
under the inverse equivalence is a conflation in the source. -/
@[simp]
theorem transport_conflation_iff (E : ExactStructure C) (e : C ≌ D)
    [e.functor.Additive] (S : ShortComplex D) :
    (transport E e).Conflation S ↔ E.Conflation (S.map e.inverse) :=
  Iff.rfl

/-- The inflations of the transported exact structure are the morphisms whose images under the
inverse equivalence are inflations. -/
theorem transport_inflations (E : ExactStructure C) (e : C ≌ D) [e.functor.Additive] :
    (transport E e).inflations = E.inflations.inverseImage e.inverse :=
  transportConflationClass_inflations E e

/-- The deflations of the transported exact structure are the morphisms whose images under the
inverse equivalence are deflations. -/
theorem transport_deflations (E : ExactStructure C) (e : C ≌ D) [e.functor.Additive] :
    (transport E e).deflations = E.deflations.inverseImage e.inverse :=
  transportConflationClass_deflations E e

/-- A morphism is an inflation for the transported exact structure exactly when its image under
the inverse equivalence is an inflation. -/
@[simp]
theorem transport_isInflation_iff (E : ExactStructure C) (e : C ≌ D) [e.functor.Additive]
    {X Y : D} (i : X ⟶ Y) :
    (transport E e).IsInflation i ↔ E.IsInflation (e.inverse.map i) :=
  transportConflationClass_isInflation_iff E e i

/-- A morphism is a deflation for the transported exact structure exactly when its image under
the inverse equivalence is a deflation. -/
@[simp]
theorem transport_isDeflation_iff (E : ExactStructure C) (e : C ≌ D) [e.functor.Additive]
    {Y Z : D} (p : Y ⟶ Z) :
    (transport E e).IsDeflation p ↔ E.IsDeflation (e.inverse.map p) :=
  transportConflationClass_isDeflation_iff E e p

/-- The forward functor of an additive equivalence is conflation-exact from an exact structure
to its transport. -/
theorem isConflationExact_functor_transport (E : ExactStructure C) (e : C ≌ D)
    [e.functor.Additive] : E.IsConflationExact (transport E e) e.functor where
  map_conflation {S} hS := by
    rw [transport_conflation_iff]
    exact E.conflation_of_iso (by
      simpa only [ShortComplex.map_comp, ShortComplex.map_id] using
        (S.mapNatIso e.unitIso)) hS

/-- The forward functor of an additive equivalence reflects the conflations of a transported
exact structure. -/
theorem reflectsConflations_functor_transport (E : ExactStructure C) (e : C ≌ D)
    [e.functor.Additive] : E.ReflectsConflations (transport E e) e.functor where
  reflects_conflation {S} hS := by
    rw [transport_conflation_iff] at hS
    exact E.conflation_of_iso (by
      simpa only [ShortComplex.map_comp, ShortComplex.map_id] using
        (S.mapNatIso e.unitIso).symm) hS

/-- The inverse functor of an additive equivalence is conflation-exact from the transported
exact structure back to the source. -/
theorem isConflationExact_inverse_transport (E : ExactStructure C) (e : C ≌ D)
    [e.functor.Additive] : (transport E e).IsConflationExact E e.inverse where
  map_conflation {S} hS := (transport_conflation_iff E e S).mp hS

/-- The inverse functor of an additive equivalence reflects source conflations back to the
transported exact structure. -/
theorem reflectsConflations_inverse_transport (E : ExactStructure C) (e : C ≌ D)
    [e.functor.Additive] : (transport E e).ReflectsConflations E e.inverse where
  reflects_conflation {S} hS := (transport_conflation_iff E e S).mpr hS

/-- Transporting an exact structure along an equivalence and then along its inverse recovers the
original exact structure. -/
@[simp]
theorem transport_symm (E : ExactStructure C) (e : C ≌ D) [e.functor.Additive] :
    @transport D C _ _ _ _ _ _ _ _ (transport E e) e.symm
      (inferInstanceAs e.inverse.Additive) = E := by
  apply ExactStructure.ext
  intro S
  rw [transport_conflation_iff, transport_conflation_iff]
  have i : S ≅ (S.map e.functor).map e.inverse := by
    simpa only [ShortComplex.map_comp, ShortComplex.map_id] using
      (S.mapNatIso e.unitIso)
  exact (E.conflation_iff_of_iso i).symm

section InverseExactness

variable {E : ExactStructure C} {E' : ExactStructure D}

/-- An additive equivalence whose inverse is conflation-exact reflects conflations. -/
theorem reflectsConflations_of_isConflationExact_inverse (e : C ≌ D) [e.functor.Additive]
    (hG : E'.IsConflationExact E e.inverse) : E.ReflectsConflations E' e.functor where
  reflects_conflation {S} hS := by
    have h := hG.map_conflation hS
    rw [← ShortComplex.map_comp] at h
    simpa using E.conflation_of_iso (S.mapNatIso e.unitIso.symm) h

/-- An additive equivalence which reflects conflations has a conflation-exact inverse.  No
exactness of the equivalence itself is used. -/
theorem isConflationExact_inverse_of_reflectsConflations (e : C ≌ D) [e.functor.Additive]
    (hR : E.ReflectsConflations E' e.functor) : E'.IsConflationExact E e.inverse where
  map_conflation {S} hS := by
    apply hR.reflects_conflation
    rw [← ShortComplex.map_comp]
    exact E'.conflation_of_iso (S.mapNatIso e.counitIso.symm) (by simpa using hS)

/-- For an additive equivalence, conflation-exactness of the inverse and reflection of
conflations are the same condition. -/
theorem isConflationExact_inverse_iff_reflectsConflations (e : C ≌ D) [e.functor.Additive] :
    E'.IsConflationExact E e.inverse ↔ E.ReflectsConflations E' e.functor :=
  ⟨reflectsConflations_of_isConflationExact_inverse e,
    isConflationExact_inverse_of_reflectsConflations e⟩

end InverseExactness

end ExactStructure

variable {K : Type u₃}
variable [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
variable [Category.{v₃} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]

/-- An **exact equivalence** between exact categories: an equivalence of the underlying additive
categories whose functor and whose inverse are both conflation-exact.

Conflation-exactness of the inverse is not implied by that of the functor: an equivalence can
carry the source conflations into a strictly larger class of target conflations. By
`TauCeti.ExactStructure.isConflationExact_inverse_iff_reflectsConflations` it is the same
condition as reflection of conflations by the functor, which is how
`TauCeti.ExactEquiv.ofReflectsConflations` builds exact equivalences. -/
structure ExactEquiv (E : ExactStructure C) (E' : ExactStructure D) where
  /-- The underlying equivalence of the additive categories. -/
  equiv : C ≌ D
  /-- The underlying equivalence is additive. -/
  [functor_additive : equiv.functor.Additive]
  /-- The functor of the equivalence is conflation-exact. -/
  isConflationExact : E.IsConflationExact E' equiv.functor
  /-- The inverse of the equivalence is conflation-exact. -/
  inverse_isConflationExact : E'.IsConflationExact E equiv.inverse

attribute [instance] ExactEquiv.functor_additive

namespace ExactEquiv

variable {E : ExactStructure C} {E' : ExactStructure D} {E'' : ExactStructure K}

/-- Two exact equivalences with the same underlying equivalence are equal: the remaining fields
are propositions. -/
@[ext]
theorem ext {h h' : ExactEquiv E E'} (heq : h.equiv = h'.equiv) : h = h' := by
  cases h
  cases h'
  cases heq
  rfl

/-- The functor of an exact equivalence reflects conflations. -/
theorem reflectsConflations (h : ExactEquiv E E') : E.ReflectsConflations E' h.equiv.functor :=
  ExactStructure.reflectsConflations_of_isConflationExact_inverse h.equiv
    h.inverse_isConflationExact

/-- A short complex is a conflation exactly when its image under an exact equivalence is. -/
theorem conflation_map_iff (h : ExactEquiv E E') (S : ShortComplex C) :
    E'.Conflation (S.map h.equiv.functor) ↔ E.Conflation S :=
  ExactStructure.conflation_map_iff h.isConflationExact h.reflectsConflations S

/-- An additive equivalence whose functor is conflation-exact and reflects conflations is an
exact equivalence. -/
def ofReflectsConflations (e : C ≌ D) [e.functor.Additive]
    (hF : E.IsConflationExact E' e.functor) (hR : E.ReflectsConflations E' e.functor) :
    ExactEquiv E E' where
  equiv := e
  isConflationExact := hF
  inverse_isConflationExact := ExactStructure.isConflationExact_inverse_of_reflectsConflations e hR

/-- The equivalence underlying `TauCeti.ExactEquiv.ofReflectsConflations`. -/
@[simp]
theorem ofReflectsConflations_equiv (e : C ≌ D) [e.functor.Additive]
    (hF : E.IsConflationExact E' e.functor) (hR : E.ReflectsConflations E' e.functor) :
    (ofReflectsConflations e hF hR).equiv = e :=
  (rfl)

/-- An additive equivalence is an exact equivalence exactly when its functor is conflation-exact
and reflects conflations. -/
theorem exists_equiv_eq_iff (e : C ≌ D) [e.functor.Additive] :
    (∃ h : ExactEquiv E E', h.equiv = e) ↔
      E.IsConflationExact E' e.functor ∧ E.ReflectsConflations E' e.functor := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.isConflationExact, h.reflectsConflations⟩
  · rintro ⟨hF, hR⟩
    exact ⟨ofReflectsConflations e hF hR, rfl⟩

/-- The identity equivalence is an exact equivalence. -/
@[expose] protected def refl (E : ExactStructure C) : ExactEquiv E E :=
  haveI : (CategoryTheory.Equivalence.refl (C := C)).functor.Additive :=
    inferInstanceAs (𝟭 C).Additive
  { equiv := CategoryTheory.Equivalence.refl
    isConflationExact := ExactStructure.IsConflationExact.id
    inverse_isConflationExact := ExactStructure.IsConflationExact.id }

/-- The equivalence underlying the identity exact equivalence. -/
@[simp]
theorem refl_equiv (E : ExactStructure C) :
    (ExactEquiv.refl E).equiv = CategoryTheory.Equivalence.refl :=
  (rfl)

/-- The inverse of an exact equivalence is an exact equivalence. -/
@[expose] protected def symm (h : ExactEquiv E E') : ExactEquiv E' E :=
  haveI : h.equiv.symm.functor.Additive := inferInstanceAs h.equiv.inverse.Additive
  { equiv := h.equiv.symm
    isConflationExact := h.inverse_isConflationExact
    inverse_isConflationExact := h.isConflationExact }

/-- The equivalence underlying the inverse of an exact equivalence. -/
@[simp]
theorem symm_equiv (h : ExactEquiv E E') : h.symm.equiv = h.equiv.symm :=
  (rfl)

/-- Inverting an exact equivalence twice gives it back. -/
@[simp]
theorem symm_symm (h : ExactEquiv E E') : h.symm.symm = h :=
  ext (rfl)

/-- The inverse functor of an exact equivalence reflects conflations. -/
theorem inverse_reflectsConflations (h : ExactEquiv E E') :
    E'.ReflectsConflations E h.equiv.inverse :=
  h.symm.reflectsConflations

/-- A short complex is a conflation exactly when its image under the inverse of an exact
equivalence is. -/
theorem conflation_map_inverse_iff (h : ExactEquiv E E') (S : ShortComplex D) :
    E.Conflation (S.map h.equiv.inverse) ↔ E'.Conflation S :=
  h.symm.conflation_map_iff S

/-- If an exact equivalence from an abelian category with its canonical exact structure has an
abelian target, then the exact structure of the target is the canonical one. -/
theorem eq_abelian {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    {E : ExactStructure B} (h : ExactEquiv (.abelian A) E) : E = .abelian B :=
  ExactStructure.ext _ _ fun S ↦ by
    rw [← h.conflation_map_inverse_iff, ExactStructure.abelian_conflation,
      ExactStructure.abelian_conflation, ShortExact.shortExact_map_iff]

/-- A composite of exact equivalences is an exact equivalence. -/
@[expose] protected def trans (h : ExactEquiv E E') (h' : ExactEquiv E' E'') : ExactEquiv E E'' :=
  haveI : (h.equiv.trans h'.equiv).functor.Additive :=
    inferInstanceAs (h.equiv.functor ⋙ h'.equiv.functor).Additive
  { equiv := h.equiv.trans h'.equiv
    isConflationExact := h.isConflationExact.comp h'.isConflationExact
    inverse_isConflationExact := h'.inverse_isConflationExact.comp h.inverse_isConflationExact }

/-- The equivalence underlying a composite of exact equivalences. -/
@[simp]
theorem trans_equiv (h : ExactEquiv E E') (h' : ExactEquiv E' E'') :
    (h.trans h').equiv = h.equiv.trans h'.equiv :=
  (rfl)

/-- **Conjugating by exact equivalences.** If `e : E ≃ E₁` and `f : E' ≃ E₁'` are exact
equivalences and `F` is conflation-exact from `E` to `E'`, then the conjugate functor
`e.equiv.inverse ⋙ F ⋙ f.equiv.functor` is conflation-exact from `E₁` to `E₁'`. -/
theorem isConflationExact_conj {C₁ : Type*} {D₁ : Type*} [Category C₁] [Preadditive C₁]
    [HasZeroObject C₁] [HasBinaryBiproducts C₁] [Category D₁] [Preadditive D₁] [HasZeroObject D₁]
    [HasBinaryBiproducts D₁] {E₁ : ExactStructure C₁} {E₁' : ExactStructure D₁} {F : C ⥤ D}
    [F.Additive] (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁') (hF : E.IsConflationExact E' F) :
    E₁.IsConflationExact E₁' (e.equiv.inverse ⋙ F ⋙ f.equiv.functor) :=
  e.inverse_isConflationExact.comp (hF.comp f.isConflationExact)

/-- An exact equivalence induces an exact equivalence between the opposite exact structures. -/
protected def op (h : ExactEquiv E E') : ExactEquiv E.op E'.op :=
  haveI : h.equiv.op.functor.Additive := inferInstanceAs h.equiv.functor.op.Additive
  { equiv := h.equiv.op
    isConflationExact := h.isConflationExact.op
    inverse_isConflationExact := h.inverse_isConflationExact.op }

/-- The equivalence underlying the opposite of an exact equivalence. -/
@[simp]
theorem op_equiv (h : ExactEquiv E E') : h.op.equiv = h.equiv.op :=
  (rfl)

end ExactEquiv

namespace ExactStructure

/-- An additive equivalence is an exact equivalence onto the exact structure transported along
it. -/
noncomputable def transportExactEquiv (E : ExactStructure C) (e : C ≌ D) [e.functor.Additive] :
    ExactEquiv E (E.transport e) where
  equiv := e
  isConflationExact := isConflationExact_functor_transport E e
  inverse_isConflationExact := isConflationExact_inverse_transport E e

/-- The equivalence underlying `TauCeti.ExactStructure.transportExactEquiv`. -/
@[simp]
theorem transportExactEquiv_equiv (E : ExactStructure C) (e : C ≌ D) [e.functor.Additive] :
    (E.transportExactEquiv e).equiv = e :=
  (rfl)

end ExactStructure

end TauCeti
