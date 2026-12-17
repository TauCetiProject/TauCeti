/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Shift.Basic
public import TauCeti.Algebra.Category.Grp.Products

import TauCeti.CategoryTheory.Adjunction.Additive

/-!
# Objects compact for coproducts

An object is compact for coproducts if its additive Hom functor preserves coproducts indexed by
types in the morphism universe. The canonical map from the direct sum of the Hom groups to the
Hom group into the coproduct is then an additive equivalence. Compactness is invariant under
isomorphism and additive equivalences in the same morphism universe, and more generally an
additive left adjoint whose right adjoint preserves coproducts carries compact objects to compact
objects. It is closed under finite coproducts, retracts and additive shifts.

A small coproduct with infinitely many nonzero summands cannot be compact, since its identity
has infinitely many nonzero projections.

## References

* Stefan Schwede, [Symmetric spectra](https://www.math.uni-bonn.de/~schwede/SymSpec-v3.pdf),
  Chapter II, Definition 5.1.
* The formulation and comparison follow
  [the compactness development by chrisflav](https://github.com/TauCetiProject/TauCeti/pull/43034).
-/

public section

open CategoryTheory Limits Opposite ZeroObject
open scoped DirectSum

universe v u u' w

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An object is compact for coproducts if additive Hom from it preserves all coproducts indexed
by types in the morphism universe. -/
def IsCompactForCoproducts (G : C) : Prop :=
  ∀ J : Type v, PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op G))

/-- The characterization of compactness by preservation of discrete colimits. -/
theorem isCompactForCoproducts_iff_preservesColimitsOfShape (G : C) :
    IsCompactForCoproducts G ↔
      ∀ J : Type v, PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op G)) :=
  (Iff.rfl)

/-- An isomorphism transports compactness of its source to its target. -/
theorem IsCompactForCoproducts.of_iso {G G' : C} (hG : IsCompactForCoproducts G)
    (e : G ≅ G') : IsCompactForCoproducts G' := fun J ↦
  have := hG J
  preservesColimitsOfShape_of_natIso (preadditiveCoyoneda.mapIso e.symm.op)

/-- Isomorphic objects have equivalent compactness predicates. -/
theorem isCompactForCoproducts_iff_of_iso {G G' : C} (e : G ≅ G') :
    IsCompactForCoproducts G ↔ IsCompactForCoproducts G' :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

section Comparison

variable {J : Type w} (G : C) (X : J → C) [HasCoproduct X]

/-- The canonical additive comparison from the direct sum of the Hom groups to the Hom group
into the coproduct. -/
noncomputable def sigmaComparisonAddHom : (⨁ j, (G ⟶ X j)) →+ (G ⟶ ∐ X) := by
  classical
  exact DirectSum.toAddMonoid fun j ↦ Preadditive.rightComp G (Sigma.ι X j)

/-- On each summand, the comparison postcomposes by the coproduct inclusion. -/
@[simp]
theorem sigmaComparisonAddHom_of [dec : DecidableEq J] (j : J) (g : G ⟶ X j) :
    sigmaComparisonAddHom G X (DirectSum.of (fun j ↦ G ⟶ X j) j g) = g ≫ Sigma.ι X j := by
  -- The canonical comparison uses classical decidability internally.
  have h : dec = Classical.decEq J := Subsingleton.elim _ _
  subst dec
  simp [sigmaComparisonAddHom, Preadditive.rightComp]

/-- Postcomposing the comparison with the coproduct projection reads the corresponding
coordinate. -/
@[simp]
theorem sigmaComparisonAddHom_comp_π [DecidableEq J] (a : ⨁ j, (G ⟶ X j)) (j : J) :
    sigmaComparisonAddHom G X a ≫ Sigma.π X j = a j := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of i g =>
    by_cases h : i = j
    · subst i
      simp
    · simp [Sigma.ι_π_of_ne X h, DirectSum.of_apply, h]
  | add a b ha hb => simp [Preadditive.add_comp, ha, hb]

/-- The comparison is injective because its coordinates recover the original family. -/
theorem sigmaComparisonAddHom_injective : Function.Injective (sigmaComparisonAddHom G X) := by
  classical
  intro a b h
  exact DFinsupp.ext fun j ↦ by simpa using congrArg (· ≫ Sigma.π X j) h

/-- The comparison commutes with precomposition in the source object. -/
theorem sigmaComparisonAddHom_precomp {G' : C} (f : G' ⟶ G) (a : ⨁ j, (G ⟶ X j)) :
    sigmaComparisonAddHom G' X (DirectSum.map (fun j ↦ Preadditive.leftComp (X j) f) a) =
      f ≫ sigmaComparisonAddHom G X a := by
  classical
  induction a using DirectSum.induction_on with
  | zero => simp
  | of j g => simp [Preadditive.leftComp]
  | add a b ha hb => simp [Preadditive.comp_add, ha, hb]

end Comparison

/-- Additive Hom preserves a coproduct exactly when its additive comparison is surjective. -/
theorem preservesColimit_preadditiveCoyoneda_obj_iff {J : Type v}
    (G : C) (X : J → C) [HasCoproduct X] :
    PreservesColimit (Discrete.functor X) (preadditiveCoyoneda.obj (op G)) ↔
      Function.Surjective (sigmaComparisonAddHom G X) := by
  classical
  let F := preadditiveCoyoneda.obj (op G)
  let c := Cofan.mk (F.obj (∐ X)) (fun j ↦ F.map (Sigma.ι X j))
  let hc := AddCommGrpCat.directSumCofanIsColimit (fun j ↦ F.obj (X j))
  have hdesc : hc.desc c = AddCommGrpCat.ofHom (sigmaComparisonAddHom G X) := by
    rw [AddCommGrpCat.directSumCofanIsColimit_desc]
    ext1
    refine DirectSum.addHom_ext fun j g ↦ ?_
    simp only [c, F, ConcreteCategory.hom_ofHom, DirectSum.toAddMonoid_of, Cofan.inj,
      Cofan.mk_ι_app]
    -- Mathlib has no simp lemma for the action of `preadditiveCoyoneda.obj (op G)` on maps; by
    -- definition it sends `g` to `g ≫ Sigma.ι X j`, which is the summand formula.
    exact (sigmaComparisonAddHom_of G X j g).symm
  constructor
  · intro h
    have : PreservesColimit (Discrete.functor X) F := h
    let e := hc.coconePointUniqueUpToIso (isColimitOfHasCoproductOfPreservesColimit F X)
    have he : e.hom = hc.desc c :=
      hc.hom_ext fun j ↦ by
        -- Both sides are the inclusions of the mapped coproduct cocone, which are those of `c`.
        rw [IsColimit.comp_coconePointUniqueUpToIso_hom, hc.fac]
    have hs : Function.Surjective e.hom := fun y ↦ ⟨e.inv y, by simp⟩
    rw [he, hdesc] at hs
    -- Definitional: the Hom groups `F.obj (X j)` and `F.obj (∐ X)` unfold to `G ⟶ X j` and
    -- `G ⟶ ∐ X`, and `AddCommGrpCat.ofHom` is undone by `ConcreteCategory.hom`.
    exact hs
  · intro h
    let e : (AddCommGrpCat.directSumCofan (fun j ↦ F.obj (X j))).pt ≅ c.pt :=
      (AddEquiv.ofBijective (sigmaComparisonAddHom G X)
        ⟨sigmaComparisonAddHom_injective G X, h⟩).toAddCommGrpIso
    -- Definitional: `toAddCommGrpIso` has hom `AddCommGrpCat.ofHom` of the underlying additive
    -- map of the equivalence, and `AddEquiv.ofBijective` has underlying map the comparison.
    -- The cofan points are the Hom groups only up to unfolding, so a rewrite does not apply.
    have he : hc.desc c = e.hom := hdesc
    have : IsIso (hc.desc c) := he.symm ▸ (inferInstance : IsIso e.hom)
    exact preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct X)
      ((isColimitMapCoconeCofanMkEquiv F X _).symm hc.ofPointIso)

/-- An object is compact exactly when every map from it into an existing small coproduct
is a finite sum of maps through the summands. -/
theorem isCompactForCoproducts_iff_surjective (G : C) :
    IsCompactForCoproducts G ↔
      ∀ (J : Type v) (X : J → C) [HasCoproduct X],
        Function.Surjective (sigmaComparisonAddHom G X) := by
  constructor
  · intro h J X _
    have := h J
    exact (preservesColimit_preadditiveCoyoneda_obj_iff G X).1 inferInstance
  · intro h J
    refine { preservesColimit {K} := ?_ }
    by_cases hK : HasColimit K
    · let X : J → C := K.obj ∘ Discrete.mk
      let e : Discrete.functor X ≅ K := Discrete.natIsoFunctor.symm
      have : HasCoproduct X := hasColimit_of_iso e
      have := (preservesColimit_preadditiveCoyoneda_obj_iff G X).2 (h J X)
      exact preservesColimit_of_iso_diagram _ e
    · exact ⟨fun hc ↦ (hK ⟨⟨_, hc⟩⟩).elim⟩

/-- The canonical direct-sum comparison for a compact object, as an additive equivalence. -/
noncomputable def IsCompactForCoproducts.sigmaComparisonAddEquiv {G : C}
    (hG : IsCompactForCoproducts G) {J : Type v} (X : J → C) [HasCoproduct X] :
    (⨁ j, (G ⟶ X j)) ≃+ (G ⟶ ∐ X) :=
  AddEquiv.ofBijective (sigmaComparisonAddHom G X)
    ⟨sigmaComparisonAddHom_injective G X, (isCompactForCoproducts_iff_surjective G).1 hG J X⟩

/-- The compactness equivalence is the canonical direct-sum comparison. -/
@[simp]
theorem IsCompactForCoproducts.sigmaComparisonAddEquiv_apply {G : C}
    (hG : IsCompactForCoproducts G) {J : Type v} (X : J → C) [HasCoproduct X]
    (a : ⨁ j, (G ⟶ X j)) :
    hG.sigmaComparisonAddEquiv X a = sigmaComparisonAddHom G X a :=
  (rfl)

/-- The compactness equivalence sends each summand to composition with its inclusion. -/
theorem IsCompactForCoproducts.sigmaComparisonAddEquiv_of {G : C}
    (hG : IsCompactForCoproducts G) {J : Type v} [DecidableEq J] (X : J → C) [HasCoproduct X]
    (j : J) (g : G ⟶ X j) :
    hG.sigmaComparisonAddEquiv X (DirectSum.of (fun j ↦ G ⟶ X j) j g) = g ≫ Sigma.ι X j := by
  simp

/-- The inverse compactness equivalence sends a map to its family of coproduct projections. -/
@[simp]
theorem IsCompactForCoproducts.sigmaComparisonAddEquiv_symm_apply {G : C}
    (hG : IsCompactForCoproducts G) {J : Type v} [DecidableEq J] (X : J → C) [HasCoproduct X]
    (g : G ⟶ ∐ X) (j : J) :
    (hG.sigmaComparisonAddEquiv X).symm g j = g ≫ Sigma.π X j := by
  have h : sigmaComparisonAddHom G X ((hG.sigmaComparisonAddEquiv X).symm g) = g :=
    (hG.sigmaComparisonAddEquiv X).apply_symm_apply g
  exact (sigmaComparisonAddHom_comp_π G X _ j).symm.trans (congrArg (· ≫ Sigma.π X j) h)

/-- A retract of a compact object is compact. -/
theorem IsCompactForCoproducts.of_retract {G G' : C} (h : Retract G G')
    (hG' : IsCompactForCoproducts G') : IsCompactForCoproducts G := by
  classical
  rw [isCompactForCoproducts_iff_surjective] at hG' ⊢
  intro J X _ g
  obtain ⟨a, ha⟩ := hG' J X (h.r ≫ g)
  refine ⟨DirectSum.map (fun j ↦ Preadditive.leftComp (X j) h.i) a, ?_⟩
  rw [sigmaComparisonAddHom_precomp, ha, h.retract_assoc]

/-- A zero object is compact for coproducts. -/
theorem isCompactForCoproducts_of_isZero {G : C} (hG : IsZero G) : IsCompactForCoproducts G := by
  rw [isCompactForCoproducts_iff_surjective]
  intro J X _ g
  exact ⟨0, hG.eq_of_src _ g⟩

/-- The chosen zero object is compact for coproducts. -/
@[simp]
theorem isCompactForCoproducts_zero [HasZeroObject C] :
    IsCompactForCoproducts (0 : C) :=
  isCompactForCoproducts_of_isZero (isZero_zero C)

/-- A finite coproduct of compact objects is compact. -/
theorem isCompactForCoproducts_sigma_of_finite {K : Type w} [Finite K] (Y : K → C)
    [HasCoproduct Y] (hY : ∀ k, IsCompactForCoproducts (Y k)) : IsCompactForCoproducts (∐ Y) := by
  classical
  let := Fintype.ofFinite K
  rw [isCompactForCoproducts_iff_surjective]
  intro J X _ g
  choose a ha using fun k ↦
    (isCompactForCoproducts_iff_surjective (Y k)).1 (hY k) J X (Sigma.ι Y k ≫ g)
  refine ⟨∑ k, DirectSum.map (fun j ↦ Preadditive.leftComp (X j) (Sigma.π Y k)) (a k), ?_⟩
  simp only [map_sum, sigmaComparisonAddHom_precomp, ha]
  apply Sigma.hom_ext
  intro k
  rw [Preadditive.comp_sum, Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [← Category.assoc, Sigma.ι_π_of_ne Y hi.symm]
  · simp

/-- A small coproduct with infinitely many nonzero summands is noncompact. -/
theorem not_isCompactForCoproducts_sigma {J : Type v} (X : J → C) [HasCoproduct X]
    (hX : Set.Infinite { j | ¬ IsZero (X j) }) : ¬ IsCompactForCoproducts (∐ X) := by
  classical
  intro h
  let a := (h.sigmaComparisonAddEquiv X).symm (𝟙 (∐ X))
  obtain ⟨j, hj, hsupport⟩ := hX.exists_notMem_finset a.support
  apply hj
  apply (IsZero.iff_id_eq_zero (X j)).2
  have hzero : a j = 0 := DFinsupp.notMem_support_iff.1 hsupport
  simp only [a, IsCompactForCoproducts.sigmaComparisonAddEquiv_symm_apply,
    Category.id_comp] at hzero
  simpa using congrArg (Sigma.ι X j ≫ ·) hzero

end TauCeti

namespace TauCeti.IsCompactForCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D] {G : C}

/-- An additive left adjoint whose right adjoint preserves coproducts carries compact objects to
compact objects. -/
theorem map_of_adjunction (hG : IsCompactForCoproducts G) {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [L.Additive] [∀ J : Type v, PreservesColimitsOfShape (Discrete J) R] :
    IsCompactForCoproducts (L.obj G) := fun J ↦
  have := hG J
  preservesColimitsOfShape_of_natIso (adj.compPreadditiveCoyonedaObjIso G)

/-- An additive equivalence carries compact objects to compact objects. -/
theorem map_equivalence (hG : IsCompactForCoproducts G) (e : C ≌ D) [e.functor.Additive] :
    IsCompactForCoproducts (e.functor.obj G) :=
  hG.map_of_adjunction e.toAdjunction

/-- An additive shift of a compact object is compact. -/
theorem shift {A : Type*} [AddGroup A] [HasShift C A] (hG : IsCompactForCoproducts G) (a : A)
    [(shiftFunctor C a).Additive] : IsCompactForCoproducts (G⟦a⟧) :=
  have : (shiftEquiv C a).functor.Additive := inferInstanceAs (shiftFunctor C a).Additive
  hG.map_equivalence (shiftEquiv C a)

end TauCeti.IsCompactForCoproducts

namespace CategoryTheory.Equivalence

open TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D]

/-- An additive equivalence preserves and reflects compactness for coproducts. -/
@[simp]
theorem isCompactForCoproducts_functor_obj_iff (e : C ≌ D) [e.functor.Additive] (G : C) :
    IsCompactForCoproducts (e.functor.obj G) ↔ IsCompactForCoproducts G := by
  have : e.symm.functor.Additive := e.toAdjunction.right_adjoint_additive
  exact ⟨fun h ↦ (h.map_equivalence e.symm).of_iso (e.unitIso.symm.app G),
    fun h ↦ h.map_equivalence e⟩

end CategoryTheory.Equivalence

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Compactness is invariant under an additive shift. -/
@[simp]
theorem isCompactForCoproducts_shift_iff {A : Type*} [AddGroup A] [HasShift C A] (G : C) (a : A)
    [(shiftFunctor C a).Additive] : IsCompactForCoproducts (G⟦a⟧) ↔ IsCompactForCoproducts G :=
  have : (shiftEquiv C a).functor.Additive := inferInstanceAs (shiftFunctor C a).Additive
  (shiftEquiv C a).isCompactForCoproducts_functor_obj_iff G

end TauCeti
