/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Shift.Basic
public import TauCeti.Algebra.Category.Grp.Products
public import TauCeti.CategoryTheory.Preadditive.Telescope

import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
import TauCeti.CategoryTheory.Adjunction.Additive
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Objects compact for coproducts

An object is compact for coproducts if its additive Hom functor preserves coproducts indexed by
types in the morphism universe. The canonical map from the direct sum of the Hom groups to the
Hom group into the coproduct is then an additive equivalence. Compactness is invariant under
isomorphism and equivalences in the same morphism universe, and more generally a left adjoint whose
right adjoint preserves coproducts carries compact objects to compact objects. Conversely, if an
additive left adjoint carries a detecting class of compact objects to compact objects, then its
right adjoint preserves coproducts. An additive faithful functor that preserves coproducts reflects
compactness. Compactness is closed under finite coproducts, retracts and shifts.

The objects right orthogonal to a class of compact objects are closed under small coproducts.

A coproduct is compact precisely when all summands are compact and only finitely many
are nonzero (`TauCeti.isCompactForCoproducts_sigma_iff`).

In an `R`-linear category, power torsion of maps from a compact object passes to coproducts:
if every map from `G` to each summand is killed by a power of `f`, so is every map from `G` into
the coproduct. Moreover, let `N` be an object and `s` the shift of the countable coproduct
`∐ N` of copies of `N`, which sends the copy indexed by `i` to the copy indexed by `i + 1`.
If `𝟙 - f • s` is an isomorphism, then every map from a compact object to `N` is killed by a power
of `f`: the inverse sends the copy of a map `φ` in the first summand to the family of the
`f ^ n • φ`, which has finite support.

The index type of a coproduct can also be in another universe if it is equivalent to a type in the
morphism universe. An example is `ℕ`. A morphism from a compact object to such a coproduct is a
finite sum of morphisms through the summands, and it is zero if its components are zero. For a
sequential diagram `D` and a morphism `p : ∐ D.obj ⟶ H` that is zero after the telescope map, a
finite sum of morphisms through the stages has the same image in `H` as one morphism to a stage.

## References

* Stefan Schwede, [Symmetric spectra](https://www.math.uni-bonn.de/~schwede/SymSpec-v3.pdf),
  Chapter II, Definition 5.1.
* The formulation and comparison follow
  [the compactness development by chrisflav](https://github.com/TauCetiProject/TauCeti/pull/43034).
-/

public section

open CategoryTheory Limits Opposite ZeroObject
open scoped DirectSum

universe v v' u u' w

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

/-- The class of compact objects is closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_isCompactForCoproducts :
    ObjectProperty.IsClosedUnderIsomorphisms (IsCompactForCoproducts (C := C)) where
  of_iso e h := h.of_iso e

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

/-- The comparison for the additive Hom functor is postcomposition on each summand. -/
private theorem preadditiveCoyoneda_comparison [DecidableEq J] :
    (DirectSum.toAddMonoid fun j ↦
      ((preadditiveCoyoneda.obj (op G)).map (Sigma.ι X j)).hom) = sigmaComparisonAddHom G X :=
  DirectSum.addHom_ext fun j g ↦ by
    rw [DirectSum.toAddMonoid_of]
    -- The additive Hom functor acts on maps by postcomposition by definition.
    exact (sigmaComparisonAddHom_of G X j g).symm

/-- Postcomposing the comparison with the coproduct projection reads the corresponding
coordinate. -/
@[simp]
theorem sigmaComparisonAddHom_comp_π [DecidableEq J] (a : ⨁ j, (G ⟶ X j)) (j : J) :
    sigmaComparisonAddHom G X a ≫ Sigma.π X j = a j := by
  have h := AddCommGrpCat.map_π_toAddMonoid X (preadditiveCoyoneda.obj (op G)) j a
  rw [preadditiveCoyoneda_comparison] at h
  -- The additive Hom functor acts on maps by postcomposition by definition.
  exact h

/-- The comparison is injective because its coordinates recover the original family. -/
theorem sigmaComparisonAddHom_injective : Function.Injective (sigmaComparisonAddHom G X) := by
  classical
  rw [← preadditiveCoyoneda_comparison]
  exact AddCommGrpCat.toAddMonoid_map_sigmaι_injective X (preadditiveCoyoneda.obj (op G))

/-- The comparison commutes with precomposition in the source object. -/
theorem sigmaComparisonAddHom_precomp {G' : C} (f : G' ⟶ G) (a : ⨁ j, (G ⟶ X j)) :
    sigmaComparisonAddHom G' X (DirectSum.map (fun j ↦ Preadditive.leftComp (X j) f) a) =
      f ≫ sigmaComparisonAddHom G X a := by
  classical
  induction a using DirectSum.induction_on with
  | zero => simp
  | of j g => simp [Preadditive.leftComp]
  | add a b ha hb => simp [Preadditive.comp_add, ha, hb]

/-- The additive comparison map is natural with respect to maps of families. -/
theorem sigmaComparisonAddHom_postcomp {Y : J → C} [HasCoproduct Y] (φ : ∀ j, X j ⟶ Y j)
    (a : ⨁ j, (G ⟶ X j)) :
    sigmaComparisonAddHom G Y (DirectSum.map (fun j ↦ Preadditive.rightComp G (φ j)) a) =
      sigmaComparisonAddHom G X a ≫ Limits.Sigma.map φ := by
  classical
  induction a using DirectSum.induction_on with
  | zero => simp
  | of j g => simp [Preadditive.rightComp]
  | add a b ha hb => simp [Preadditive.add_comp, ha, hb]

end Comparison

/-- Additive Hom preserves a coproduct exactly when its additive comparison is surjective. -/
theorem preservesColimit_preadditiveCoyoneda_obj_iff {J : Type v}
    (G : C) (X : J → C) [HasCoproduct X] :
    PreservesColimit (Discrete.functor X) (preadditiveCoyoneda.obj (op G)) ↔
      Function.Surjective (sigmaComparisonAddHom G X) := by
  classical
  have hcomp := preadditiveCoyoneda_comparison G X
  -- Definitional again: the Hom groups `(preadditiveCoyoneda.obj (op G)).obj (X j)` and
  -- `(preadditiveCoyoneda.obj (op G)).obj (∐ X)` unfold to `G ⟶ X j` and `G ⟶ ∐ X`, so the
  -- rewrite by `hcomp` applies to the comparison of the general criterion.
  rw [AddCommGrpCat.preservesColimit_discreteFunctor_iff_bijective, hcomp]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨sigmaComparisonAddHom_injective G X, h⟩⟩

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
    (hG' : IsCompactForCoproducts G') : IsCompactForCoproducts G :=
  (isCompactForCoproducts_iff_preservesColimitsOfShape G).2 fun J ↦
    -- `ObjectProperty.preservesColimitsOfShape` holds of a functor exactly when it is
    -- `PreservesColimitsOfShape`, and `h.op.map preadditiveCoyoneda` is a retract of Hom functors.
    ObjectProperty.prop_of_retract (P := ObjectProperty.preservesColimitsOfShape (Discrete J))
      (h.op.map preadditiveCoyoneda)
      ((isCompactForCoproducts_iff_preservesColimitsOfShape G').1 hG' J)

/-- The compact objects are closed under direct summands. -/
instance isStableUnderRetracts_isCompactForCoproducts :
    ObjectProperty.IsStableUnderRetracts (IsCompactForCoproducts (C := C)) where
  of_retract h hG' := .of_retract h hG'

/-- A morphism from a compact object to a coproduct is a finite sum of morphisms through the
summands. The index type can be in any universe if it is equivalent to a type in the universe of the
morphisms. An example is `ℕ`. -/
theorem IsCompactForCoproducts.sigmaComparisonAddHom_surjective {G : C}
    (hG : IsCompactForCoproducts G) {J : Type w} [Small.{v} J] (X : J → C) [HasCoproduct X] :
    Function.Surjective (sigmaComparisonAddHom G X) := by
  classical
  intro u
  let h := equivShrink.{v} J
  have : HasCoproduct (X ∘ h.symm) :=
    hasCoproduct_of_equiv_of_iso _ _ h.symm fun _ ↦ Iso.refl _
  let r := DirectSum.equivCongrLeft (β := fun j ↦ (G ⟶ X j)) h
  -- Reindexing the summands corresponds to reindexing the coproduct.
  have key : (Preadditive.rightComp G (Sigma.reindex h.symm X).inv).comp
      (sigmaComparisonAddHom G X) =
      (sigmaComparisonAddHom G (X ∘ h.symm)).comp r.toAddMonoidHom := by
    refine DirectSum.addHom_ext fun j g ↦ ?_
    obtain ⟨k, rfl⟩ := h.symm.surjective j
    have hr : r (DirectSum.of (fun j ↦ (G ⟶ X j)) (h.symm k) g) =
        DirectSum.of (fun k ↦ (G ⟶ (X ∘ h.symm) k)) k g :=
      DirectSum.equivCongrLeft_of (β := fun j ↦ (G ⟶ X j)) h k g
    simpa [Preadditive.rightComp, hr] using (sigmaComparisonAddHom_of G (X ∘ h.symm) k g).symm
  obtain ⟨a, ha⟩ := (isCompactForCoproducts_iff_surjective G).1 hG _ (X ∘ h.symm)
    (u ≫ (Sigma.reindex h.symm X).inv)
  refine ⟨r.symm a, (cancel_mono (Sigma.reindex h.symm X).inv).1 ?_⟩
  have hk := DFunLike.congr_fun key (r.symm a)
  simpa [Preadditive.rightComp, ha] using hk

/-- A morphism from a compact object to a coproduct is zero if its components are zero. -/
theorem IsCompactForCoproducts.eq_zero_of_comp_π {G : C} (hG : IsCompactForCoproducts G)
    {J : Type w} [Small.{v} J] [DecidableEq J] {X : J → C} [HasCoproduct X] {u : G ⟶ ∐ X}
    (h : ∀ j, u ≫ Sigma.π X j = 0) : u = 0 := by
  obtain ⟨a, rfl⟩ := hG.sigmaComparisonAddHom_surjective X u
  have ha : a = 0 := DFinsupp.ext fun j ↦ (sigmaComparisonAddHom_comp_π G X a j).symm.trans (h j)
  rw [ha, _root_.map_zero]

/-- The right orthogonal of a class of compact objects is closed under small coproducts. -/
theorem isClosedUnderColimitsOfShape_rightOrthogonal_of_le_isCompactForCoproducts
    {P : ObjectProperty C} (hP : P ≤ IsCompactForCoproducts) (J : Type w) [Small.{v} J] :
    P.rightOrthogonal.IsClosedUnderColimitsOfShape (Discrete J) := by
  classical
  refine .mk' ?_
  rintro _ ⟨F, hF⟩ G f hG
  have : HasColimit (Discrete.functor (F.obj ∘ Discrete.mk)) :=
    hasColimit_of_iso Discrete.natIsoFunctor.symm
  let e := HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := F))
  rw [← cancel_mono e.hom, zero_comp]
  exact (hP G hG).eq_zero_of_comp_π fun j ↦ hF ⟨j⟩ _ hG

/-- Let `p` be a morphism from the coproduct of the stages of a sequential diagram `D` that is zero
after the telescope map. Then a finite sum of morphisms through the stages has the same image under
`p` as one morphism to a stage. -/
theorem exists_sigmaComparisonAddHom_comp_eq_comp_ι_comp {G : C} {D : ℕ ⥤ C} [HasCoproduct D.obj]
    {H : C} {p : ∐ D.obj ⟶ H} (hp : D.telescopeMap ≫ p = 0) (a : ⨁ n, (G ⟶ D.obj n)) :
    ∃ (n : ℕ) (h : G ⟶ D.obj n),
      sigmaComparisonAddHom G D.obj a ≫ p = h ≫ Sigma.ι D.obj n ≫ p := by
  induction a using DirectSum.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | of n h => exact ⟨n, h, by simp⟩
  | add a b ha hb =>
    obtain ⟨n, h, hn⟩ := ha
    obtain ⟨m, k, hm⟩ := hb
    refine ⟨max n m, h ≫ D.map (homOfLE (le_max_left n m)) +
      k ≫ D.map (homOfLE (le_max_right n m)), ?_⟩
    simp only [_root_.map_add, Preadditive.add_comp, hn, hm, Category.assoc,
      Functor.map_comp_ι_comp_of_telescopeMap_comp_eq_zero hp]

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

/-- A coproduct of compact objects is compact if only finitely many summands are nonzero.
Only the given coproduct needs to exist, even if the category lacks finite coproducts. -/
theorem isCompactForCoproducts_sigma_of_finite_setOf_not_isZero {K : Type w} (Y : K → C)
    [HasCoproduct Y] (hs : {k | ¬ IsZero (Y k)}.Finite) (hY : ∀ k, IsCompactForCoproducts (Y k)) :
    IsCompactForCoproducts (∐ Y) := by
  classical
  rw [isCompactForCoproducts_iff_surjective]
  intro J X _ g
  choose a ha using fun k ↦
    (isCompactForCoproducts_iff_surjective (Y k)).1 (hY k) J X (Sigma.ι Y k ≫ g)
  refine ⟨∑ k ∈ hs.toFinset,
    DirectSum.map (fun j ↦ Preadditive.leftComp (X j) (Sigma.π Y k)) (a k), ?_⟩
  simp only [map_sum, sigmaComparisonAddHom_precomp, ha]
  simp only [← Category.assoc, ← Preadditive.sum_comp]
  apply Sigma.hom_ext
  intro k
  by_cases hk : IsZero (Y k)
  · exact hk.eq_of_src _ _
  exact Sigma.ι_comp_sum_π_comp_ι_assoc Y (by simpa using hk) g

/-- A finite coproduct of compact objects is compact. -/
theorem isCompactForCoproducts_sigma_of_finite {K : Type w} [Finite K] (Y : K → C)
    [HasCoproduct Y] (hY : ∀ k, IsCompactForCoproducts (Y k)) : IsCompactForCoproducts (∐ Y) :=
  isCompactForCoproducts_sigma_of_finite_setOf_not_isZero Y (Set.toFinite _) hY

/-- A coproduct with infinitely many nonzero summands is noncompact. -/
theorem not_isCompactForCoproducts_sigma {J : Type w} (X : J → C) [HasCoproduct X]
    (hX : Set.Infinite { j | ¬ IsZero (X j) }) : ¬ IsCompactForCoproducts (∐ X) := by
  classical
  intro h
  let s := {j | ¬ IsZero (X j)}
  let Y := fun j : s ↦ X j.val
  have hs : Infinite s := Set.infinite_coe_iff.mpr hX
  have : Small.{v} s := small_setOf_not_isZero_of_hasCoproduct X
  have hz : ∀ j, j ∉ s → IsInitial (X j) := fun _ hj ↦
    (show IsZero _ from not_not.mp hj).isInitial
  have : HasCoproduct Y :=
    ⟨_, Cofan.isColimitRestrictOfIsInitial _ (coproductIsCoproduct X) s hz⟩
  have hY : IsCompactForCoproducts (∐ Y) :=
    h.of_iso (Sigma.subtypeIsoOfIsInitial X (· ∈ s) hz).symm
  obtain ⟨a, ha⟩ := hY.sigmaComparisonAddHom_surjective Y (𝟙 (∐ Y))
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset a.support
  apply j.property
  apply (IsZero.iff_id_eq_zero (Y j)).2
  have hzero : a j = 0 := DFinsupp.notMem_support_iff.1 hj
  rw [← sigmaComparisonAddHom_comp_π, ha, Category.id_comp] at hzero
  simpa using congrArg (Sigma.ι Y j ≫ ·) hzero

/-- A coproduct is compact exactly when its summands are compact and only finitely
many of them are nonzero. -/
theorem isCompactForCoproducts_sigma_iff {J : Type w} (X : J → C)
    [HasCoproduct X] :
    IsCompactForCoproducts (∐ X) ↔
      {j | ¬ IsZero (X j)}.Finite ∧ ∀ j, IsCompactForCoproducts (X j) := by
  classical
  refine ⟨fun h ↦ ⟨?_, fun j ↦ ?_⟩,
    fun ⟨hs, hX⟩ ↦ isCompactForCoproducts_sigma_of_finite_setOf_not_isZero X hs hX⟩
  · by_contra hs
    exact not_isCompactForCoproducts_sigma X hs h
  · exact IsCompactForCoproducts.of_retract ⟨Sigma.ι X j, Sigma.π X j, by simp⟩ h

section Torsion

variable {R : Type*} [Semiring R] [Linear R C] {G : C}

/-- If every map from a compact object `G` to each summand of a coproduct is killed by a power of
`f`, then so is every map from `G` into the coproduct. -/
theorem IsCompactForCoproducts.exists_pow_smul_eq_zero_sigma (hG : IsCompactForCoproducts G)
    {J : Type v} {X : J → C} [HasCoproduct X] (f : R)
    (hX : ∀ j (a : G ⟶ X j), ∃ n : ℕ, f ^ n • a = 0) (a : G ⟶ ∐ X) :
    ∃ n : ℕ, f ^ n • a = 0 := by
  classical
  obtain ⟨b, rfl⟩ := (hG.sigmaComparisonAddEquiv X).surjective a
  induction b using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of j g =>
    obtain ⟨n, hn⟩ := hX j g
    exact ⟨n, by rw [hG.sigmaComparisonAddEquiv_of, ← Linear.smul_comp, hn, zero_comp]⟩
  | add b c hb hc =>
    obtain ⟨m, hm⟩ := hb
    obtain ⟨n, hn⟩ := hc
    refine ⟨m + n, ?_⟩
    rw [map_add, smul_add, pow_add, mul_smul (f ^ m) (f ^ n) (hG.sigmaComparisonAddEquiv X c), hn,
      smul_zero, add_zero, pow_mul_comm, mul_smul, hm, smul_zero]

/-- Let `s` be the shift of the countable coproduct of copies of `N`, sending the copy indexed by
`i` to the copy indexed by `i + 1`. If `𝟙 - f • s` is an isomorphism, then every map from a compact
object to `N` is killed by a power of `f`. -/
theorem IsCompactForCoproducts.exists_pow_smul_eq_zero_of_isIso (hG : IsCompactForCoproducts G)
    {N : C} [HasCoproduct fun _ : ULift.{v} ℕ ↦ N] (f : R)
    [IsIso (𝟙 (∐ fun _ : ULift.{v} ℕ ↦ N) -
      f • Sigma.desc fun i : ULift.{v} ℕ ↦ Sigma.ι (fun _ : ULift.{v} ℕ ↦ N) ⟨i.down + 1⟩)]
    (φ : G ⟶ N) : ∃ n : ℕ, f ^ n • φ = 0 := by
  classical
  let X : ULift.{v} ℕ → C := fun _ ↦ N
  let s : ∐ X ⟶ ∐ X := Sigma.desc fun i ↦ Sigma.ι X ⟨i.down + 1⟩
  -- `ψ` solves `ψ - f • (ψ ≫ s) = φ ≫ ι₀`, so its coordinates are the maps `f ^ j • φ`.
  let ψ : G ⟶ ∐ X := φ ≫ Sigma.ι X ⟨0⟩ ≫ inv (𝟙 (∐ X) - f • s)
  have hψ : ψ = φ ≫ Sigma.ι X ⟨0⟩ + f • (ψ ≫ s) := by
    have h : ψ ≫ (𝟙 (∐ X) - f • s) = φ ≫ Sigma.ι X ⟨0⟩ := by
      simp only [ψ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [Preadditive.comp_sub, Category.comp_id, Linear.comp_smul] at h
    rw [← h, sub_add_cancel]
  have hs₀ : s ≫ Sigma.π X ⟨0⟩ = 0 := Sigma.hom_ext _ _ fun i ↦ by
    simp [s, Sigma.ι_π_of_ne X (b := ⟨i.down + 1⟩) (c := ⟨0⟩) (by simp)]
  have hs : ∀ j : ℕ, s ≫ Sigma.π X ⟨j + 1⟩ = Sigma.π X ⟨j⟩ := fun j ↦
    Sigma.hom_ext _ _ fun i ↦ by
      by_cases h : i.down = j
      · obtain ⟨i⟩ := i
        subst h
        simp [s, X]
      · rw [Sigma.ι_comp_desc_assoc, Sigma.ι_π_of_ne X (b := ⟨i.down + 1⟩) (c := ⟨j + 1⟩)
          (by simpa using h), Sigma.ι_π_of_ne X (b := i) (c := ⟨j⟩)
          (fun h' ↦ h (congrArg ULift.down h'))]
  have hcoord : ∀ j : ℕ, ψ ≫ Sigma.π X ⟨j⟩ = f ^ j • φ := by
    intro j
    induction j with
    | zero =>
      rw [hψ, Preadditive.add_comp, Linear.smul_comp, Category.assoc, Category.assoc, hs₀]
      simp [X]
    | succ j ih =>
      rw [hψ, Preadditive.add_comp, Linear.smul_comp, Category.assoc, Category.assoc, hs, ih,
        Sigma.ι_π_of_ne X (b := ⟨0⟩) (c := ⟨j + 1⟩) (by simp), comp_zero, zero_add, pow_succ',
        mul_smul]
  -- By compactness, only finitely many coordinates of `ψ` are nonzero.
  obtain ⟨⟨j⟩, hj⟩ :=
    Infinite.exists_notMem_finset ((hG.sigmaComparisonAddEquiv X).symm ψ).support
  refine ⟨j, ?_⟩
  rw [← hcoord, ← hG.sigmaComparisonAddEquiv_symm_apply X]
  exact DFinsupp.notMem_support_iff.1 hj

end Torsion

end TauCeti

namespace TauCeti.IsCompactForCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D] {G : C}

/-- A left adjoint whose right adjoint preserves coproducts carries compact objects to compact
objects. The adjoints need not be additive. -/
theorem map_of_adjunction (hG : IsCompactForCoproducts G) {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [∀ J : Type v, PreservesColimitsOfShape (Discrete J) R] :
    IsCompactForCoproducts (L.obj G) := by
  classical
  rw [isCompactForCoproducts_iff_surjective]
  intro J X _ u
  have : HasCoproduct fun j ↦ R.obj (X j) :=
    ⟨⟨_, isColimitOfHasCoproductOfPreservesColimit R X⟩⟩
  -- The adjunct of `u` is a finite sum of morphisms through the summands `R.obj (X j)`.
  obtain ⟨a, ha⟩ := (isCompactForCoproducts_iff_surjective G).1 hG J (fun j ↦ R.obj (X j))
    (adj.homEquiv G _ u ≫ (PreservesCoproduct.iso R X).hom)
  have hu : adj.homEquiv G _ u = ∑ j ∈ a.support, a j ≫ R.map (Sigma.ι X j) := by
    have hs := congrArg (sigmaComparisonAddHom G fun j ↦ R.obj (X j)) (DirectSum.sum_support_of a)
    rw [(Iso.eq_comp_inv _).2 ha.symm, ← hs, map_sum, Preadditive.sum_comp]
    simp
  -- So `u` is fixed by the projection `e` onto the finitely many summands that occur.
  let e : ∐ X ⟶ ∐ X := ∑ j ∈ a.support, Sigma.π X j ≫ Sigma.ι X j
  have he (j : J) (hj : j ∈ a.support) : Sigma.ι X j ≫ e = Sigma.ι X j := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro i _ hi
      simp [← Category.assoc, Sigma.ι_π_of_ne X hi.symm]
  have hue : u ≫ e = u := by
    apply (adj.homEquiv G _).injective
    rw [adj.homEquiv_naturality_right, hu, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Category.assoc, ← R.map_comp, he j hj]
  refine ⟨∑ j ∈ a.support, DirectSum.of (fun j ↦ L.obj G ⟶ X j) j (u ≫ Sigma.π X j), ?_⟩
  simpa [e, Preadditive.comp_sum] using hue

/-- An equivalence carries compact objects to compact objects. -/
theorem map_equivalence (hG : IsCompactForCoproducts G) (e : C ≌ D) :
    IsCompactForCoproducts (e.functor.obj G) :=
  hG.map_of_adjunction e.toAdjunction

/-- A shift of a compact object is compact. -/
theorem shift {A : Type*} [AddGroup A] [HasShift C A] (hG : IsCompactForCoproducts G) (a : A) :
    IsCompactForCoproducts (G⟦a⟧) :=
  hG.map_equivalence (shiftEquiv C a)

end TauCeti.IsCompactForCoproducts

namespace CategoryTheory.Adjunction

open TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v} D]
  [Preadditive D] {F : C ⥤ D} {G : D ⥤ C}

/-- Let `F ⊣ G` be an adjunction between preadditive categories with `F` additive, and let `Q` be a
detecting class of compact objects of the source of `F`. If `F` sends the objects of `Q`
to compact objects, then `G` preserves the coproducts indexed by `J`, if the source of `F` has
them. -/
theorem preservesColimitsOfShape_discrete_of_isDetecting [F.Additive] (adj : F ⊣ G)
    {Q : ObjectProperty C} (hd : Q.IsDetecting) (hQ : Q ≤ IsCompactForCoproducts)
    (hF : ∀ K, Q K → IsCompactForCoproducts (F.obj K)) (J : Type v)
    [HasColimitsOfShape (Discrete J) C] : PreservesColimitsOfShape (Discrete J) G := by
  refine preservesColimitsOfShape_discrete_of_hasCoproduct G fun Y _ ↦ ?_
  suffices IsIso (sigmaComparison G Y) from PreservesCoproduct.of_iso_comparison G Y
  refine hd _ fun K hK ↦ (Function.bijective_iff_existsUnique _).1 ?_
  have := (isCompactForCoproducts_iff_preservesColimitsOfShape K).1 (hQ K hK) J
  have := (isCompactForCoproducts_iff_preservesColimitsOfShape (F.obj K)).1 (hF K hK) J
  -- So `H = Hom(K, -)` and `G ⋙ H ≅ Hom(F K, -)` preserve the coproducts.
  let H := preadditiveCoyoneda.obj (op K)
  have : PreservesColimitsOfShape (Discrete J) (G ⋙ H) :=
    preservesColimitsOfShape_of_natIso (adj.compPreadditiveCoyonedaObjIso K).symm
  have : IsIso (sigmaComparison H (fun j ↦ G.obj (Y j)) ≫ H.map (sigmaComparison G Y)) := by
    rw [← sigmaComparison_comp G H Y]
    infer_instance
  have : IsIso (H.map (sigmaComparison G Y)) :=
    IsIso.of_isIso_comp_left (sigmaComparison H fun j ↦ G.obj (Y j)) _
  -- By definition of `preadditiveCoyoneda`, `H.map f` is composition with `f`.
  have hH : ⇑(H.map (sigmaComparison G Y)).hom =
      fun g : K ⟶ ∐ fun j ↦ G.obj (Y j) ↦ g ≫ sigmaComparison G Y := rfl
  rw [← hH]
  exact ConcreteCategory.bijective_of_isIso (H.map (sigmaComparison G Y))

end CategoryTheory.Adjunction

namespace CategoryTheory.Functor

open TauCeti

section Comparison

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] (G : C ⥤ D) [G.Additive]

/-- An additive functor is compatible with the comparison from the direct sum of the Hom groups to
the Hom group into the coproduct. -/
theorem map_sigmaComparisonAddHom {J : Type w} (X : C) (Y : J → C) [HasCoproduct Y]
    [HasCoproduct fun j ↦ G.obj (Y j)] (a : DirectSum J fun j ↦ (X ⟶ Y j)) :
    G.map (sigmaComparisonAddHom X Y a) =
      sigmaComparisonAddHom (G.obj X) (fun j ↦ G.obj (Y j))
        (DirectSum.map (fun j ↦ (G.mapAddHom : (X ⟶ Y j) →+ _)) a) ≫ sigmaComparison G Y := by
  classical
  induction a using DirectSum.induction_on with
  | zero => simp
  | of j f => simp
  | add a b ha hb =>
    rw [_root_.map_add, G.map_add, ha, hb, _root_.map_add, _root_.map_add, Preadditive.add_comp]

/-- **Faithful functors that preserve coproducts reflect compactness.** If `G.obj X` is compact for
an additive faithful functor `G` that preserves coproducts, then `X` is compact. The morphisms of
the two categories can be in different universes, if the index types for the source are equivalent
to index types for the target. -/
theorem isCompactForCoproducts_of_obj [UnivLE.{v, v'}] [G.Faithful]
    [∀ J : Type v, PreservesColimitsOfShape (Discrete J) G] {X : C}
    (hX : IsCompactForCoproducts (G.obj X)) : IsCompactForCoproducts X := by
  classical
  rw [isCompactForCoproducts_iff_surjective]
  intro J Y _ u
  have : HasCoproduct fun j ↦ G.obj (Y j) :=
    ⟨⟨_, isColimitCofanMkObjOfIsColimit G Y _ (coproductIsCoproduct Y)⟩⟩
  obtain ⟨a, ha⟩ := hX.sigmaComparisonAddHom_surjective (fun j ↦ G.obj (Y j))
    (G.map u ≫ CategoryTheory.inv (sigmaComparison G Y))
  -- The components of `u` in the finite support of `a` form the required finite sum.
  let b : ⨁ j, (X ⟶ Y j) := DirectSum.mk _ a.support fun j ↦ u ≫ Sigma.π Y j
  refine ⟨b, G.map_injective ?_⟩
  have hπ (j : J) : CategoryTheory.inv (sigmaComparison G Y) ≫ Sigma.π (fun j ↦ G.obj (Y j)) j =
      G.map (Sigma.π Y j) := by
    rw [IsIso.inv_comp_eq]
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    by_cases h : i = j
    · subst h
      simp [← G.map_comp]
    · simp [← G.map_comp, Sigma.ι_π_of_ne _ h]
  have hb : DirectSum.map (fun j ↦ (G.mapAddHom : (X ⟶ Y j) →+ _)) b = a := by
    refine DFinsupp.ext fun j ↦ ?_
    have haj : a j = G.map (u ≫ Sigma.π Y j) := by
      rw [← sigmaComparisonAddHom_comp_π, ha, Category.assoc, hπ, G.map_comp]
    rw [DirectSum.map_apply]
    by_cases hj : j ∈ a.support
    · rw [DirectSum.mk_apply_of_mem hj, haj, coe_mapAddHom]
    · rw [DirectSum.mk_apply_of_notMem hj, _root_.map_zero, DFinsupp.notMem_support_iff.1 hj]
  rw [map_sigmaComparisonAddHom, hb, ha, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end Comparison

end CategoryTheory.Functor

namespace CategoryTheory.Equivalence

open TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D]

/-- An equivalence preserves and reflects compactness for coproducts. -/
@[simp]
theorem isCompactForCoproducts_functor_obj_iff (e : C ≌ D) (G : C) :
    IsCompactForCoproducts (e.functor.obj G) ↔ IsCompactForCoproducts G :=
  ⟨fun h ↦ (h.map_equivalence e.symm).of_iso (e.unitIso.symm.app G), fun h ↦ h.map_equivalence e⟩

end CategoryTheory.Equivalence

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Compactness is invariant under shifts. -/
@[simp]
theorem isCompactForCoproducts_shift_iff {A : Type*} [AddGroup A] [HasShift C A] (G : C) (a : A) :
    IsCompactForCoproducts (G⟦a⟧) ↔ IsCompactForCoproducts G :=
  (shiftEquiv C a).isCompactForCoproducts_functor_obj_iff G

end TauCeti
