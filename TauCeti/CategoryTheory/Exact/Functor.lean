/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.Opposite
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.Opposite
public import TauCeti.CategoryTheory.Exact.Split
public import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.ShortExact
import TauCeti.CategoryTheory.Exact.Biproduct

/-!
# Functors between exact categories

An additive functor between categories with chosen exact structures is *conflation-exact* when it
maps every distinguished kernel--cokernel pair to a distinguished kernel--cokernel pair. The name
distinguishes this relative notion from Mathlib's `CategoryTheory.exactFunctor`, which means
preservation of finite limits and finite colimits.

This file develops the functorial interface needed by exact Grothendieck groups. Conflation-exact
functors preserve inflations and deflations, compose, and are invariant under natural isomorphism.
Every additive functor is conflation-exact for the split exact structures. For the canonical exact
structures on abelian categories, conflation-exactness is equivalent to Mathlib's finite-limit and
finite-colimit exactness.

## Main definitions and results

* `TauCeti.ExactStructure.IsConflationExact`: an additive functor preserves the distinguished
  conflations.
* `TauCeti.ExactStructure.IsConflationExact.map_isInflation` and
  `TauCeti.ExactStructure.IsConflationExact.map_isDeflation`: the induced preservation results for
  admissible morphisms.
* `TauCeti.ExactStructure.IsConflationExact.exists_map_eq_of_comp_map_eq`: a faithful
  conflation-exact functor reflects factorizations through inflations.
* `TauCeti.ExactStructure.IsConflationExact.id`, `.comp`, and `.of_iso`: identity, composition,
  and natural-isomorphism invariance.
* `TauCeti.ExactStructure.IsConflationExact.biprod`: the biproduct of two conflation-exact functors
  is conflation-exact.
* `TauCeti.ExactStructure.IsConflationExact.op`: opposite-category duality.
* `TauCeti.ExactStructure.ReflectsConflations`: a functor detects the distinguished
  conflations among short complexes, with the corresponding composition, natural-isomorphism and
  duality API (`TauCeti.ExactStructure.ReflectsConflations.op`).
* `TauCeti.ExactStructure.isConflationExact_comp_iff`: conflation-exactness of a functor is
  detected after composing with a functor that preserves and reflects conflations.
* `TauCeti.ExactStructure.ReflectsConflations.isDeflation_of_isDeflation_map`: a fully faithful
  functor which reflects conflations reflects the deflations whose kernels lie in its essential
  image; `TauCeti.ExactStructure.ReflectsConflations.isInflation_of_isInflation_map` is the dual.
* `TauCeti.ExactStructure.isConflationExact_op_iff` and
  `TauCeti.ExactStructure.reflectsConflations_op_iff`: both properties hold for a functor exactly
  when they hold for its opposite between the opposite exact structures.
* `TauCeti.ExactStructure.essSurj_of_lift_conflation`: a functor along which every conflation
  lifts, up to isomorphism of the middle term, is essentially surjective.
* `TauCeti.ExactStructure.isConflationExact_split`: every additive functor preserves split
  conflations.
* `TauCeti.ExactStructure.isConflationExact_of_isZero`: a functor whose values are zero objects is
  conflation-exact.
* `TauCeti.ExactStructure.isConflationExact_id_split` and
  `TauCeti.ExactStructure.reflectsConflations_id_split_iff`: the identity functor from the split
  structure to an exact structure `E` is conflation-exact, and reflects conflations exactly when
  `E` is the split structure.
* `TauCeti.ExactStructure.isConflationExact_abelian_iff`: for canonical abelian exact structures,
  conflation-exactness agrees with Mathlib's exact-functor predicate.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>, Section 5.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, Section 7.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace ExactStructure

variable {C : Type u₁} {D : Type u₂} {K : Type u₃}
variable [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
variable [Category.{v₃} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]

/-- An additive functor is **conflation-exact** when it maps every conflation of the source exact
structure to a conflation of the target exact structure.

This is exactness relative to two chosen Quillen exact structures. It is deliberately distinct
from `CategoryTheory.exactFunctor`, the property of preserving finite limits and finite colimits. -/
structure IsConflationExact (E : ExactStructure C) (E' : ExactStructure D) (F : C ⥤ D)
    [F.Additive] : Prop where
  /-- The image under `F` of a distinguished conflation is distinguished. -/
  map_conflation : ∀ {S : ShortComplex C}, E.Conflation S → E'.Conflation (S.map F)

namespace IsConflationExact

variable {E : ExactStructure C} {E' : ExactStructure D} {E'' : ExactStructure K}
variable {F G : C ⥤ D} {H : D ⥤ K}

/-- A conflation-exact functor sends a conflation to a kernel--cokernel pair. -/
theorem map_isKernelCokernelPair [F.Additive] (hF : E.IsConflationExact E' F)
    {S : ShortComplex C} (hS : E.Conflation S) : IsKernelCokernelPair (S.map F) :=
  E'.isKernelCokernelPair _ (hF.map_conflation hS)

/-- A conflation-exact functor preserves inflations. -/
theorem map_isInflation [F.Additive] (hF : E.IsConflationExact E' F) {X Y : C}
    {i : X ⟶ Y} (hi : E.IsInflation i) : E'.IsInflation (F.map i) := by
  obtain ⟨Z, p, zero, hS⟩ := (ConflationClass.isInflation_iff E.toConflationClass i).mp hi
  exact (ConflationClass.isInflation_iff E'.toConflationClass (F.map i)).mpr
    ⟨F.obj Z, F.map p, by rw [← F.map_comp, zero, F.map_zero], hF.map_conflation hS⟩

/-- A conflation-exact functor preserves deflations. -/
theorem map_isDeflation [F.Additive] (hF : E.IsConflationExact E' F) {Y Z : C}
    {p : Y ⟶ Z} (hp : E.IsDeflation p) : E'.IsDeflation (F.map p) := by
  obtain ⟨X, i, zero, hS⟩ := (ConflationClass.isDeflation_iff E.toConflationClass p).mp hp
  exact (ConflationClass.isDeflation_iff E'.toConflationClass (F.map p)).mpr
    ⟨F.obj X, F.map i, by rw [← F.map_comp, zero, F.map_zero], hF.map_conflation hS⟩

/-- If `F` is faithful and conflation-exact and `j` is an inflation, a morphism `e` which factors
`F.map i` through `F.map j` comes from a factorization of `i` through `j`. -/
theorem exists_map_eq_of_comp_map_eq [F.Additive] [F.Faithful]
    (hF : E.IsConflationExact E' F) {M N Y : C} {i : M ⟶ Y} {j : N ⟶ Y}
    (hj : E.IsInflation j) {e : F.obj M ⟶ F.obj N}
    (h : e ≫ F.map j = F.map i) : ∃ u : M ⟶ N, F.map u = e ∧ u ≫ j = i := by
  obtain ⟨Z, q, w, hS⟩ := (ConflationClass.isInflation_iff E.toConflationClass _).1 hj
  -- `j` is the kernel of `q`, and `i ≫ q` vanishes because its image under `F` does.
  have hi : i ≫ q = 0 := F.map_injective (by simp [← h, ← F.map_comp, w])
  have hu := (E.isKernelCokernelPair _ hS).lift_f i hi
  have := (hF.map_isInflation hj).mono
  exact ⟨_, (cancel_mono (F.map j)).1 (by rw [← F.map_comp, hu, h]), hu⟩

/-- The identity functor is conflation-exact. -/
protected theorem id : E.IsConflationExact E (𝟭 C) where
  map_conflation hS := by simpa using hS

/-- A composite of conflation-exact functors is conflation-exact. -/
protected theorem comp [F.Additive] [H.Additive] (hF : E.IsConflationExact E' F)
    (hH : E'.IsConflationExact E'' H) : E.IsConflationExact E'' (F ⋙ H) where
  map_conflation {S} hS := by
    simpa only [ShortComplex.map_comp] using hH.map_conflation (hF.map_conflation hS)

/-- Conflation-exactness is preserved by replacing a functor with a naturally isomorphic additive
functor. -/
theorem of_iso [F.Additive] [G.Additive] (hF : E.IsConflationExact E' F) (e : F ≅ G) :
    E.IsConflationExact E' G where
  map_conflation {S} hS :=
    E'.conflation_of_iso (S.mapNatIso e) (hF.map_conflation hS)

/-- Naturally isomorphic additive functors are conflation-exact together. -/
theorem iff_of_iso [F.Additive] [G.Additive] (e : F ≅ G) :
    E.IsConflationExact E' F ↔ E.IsConflationExact E' G :=
  ⟨fun hF ↦ hF.of_iso e, fun hG ↦ hG.of_iso e.symm⟩

/-- **The biproduct of two conflation-exact functors is conflation-exact**, since a direct sum of
two conflations is a conflation. -/
theorem biprod [F.Additive] [G.Additive] (hF : E.IsConflationExact E' F)
    (hG : E.IsConflationExact E' G) : E.IsConflationExact E' (F ⊞ G) :=
  .of_iso (F := (pointwiseBinaryBicone F G).pt)
    -- The image of `S` under the pointwise biproduct is `(S.map F).biprod (S.map G)` by definition.
    ⟨fun hS ↦ E'.conflation_biprod (hF.map_conflation hS) (hG.map_conflation hS)⟩
    (biprod.uniqueUpToIso F G (pointwiseBinaryBicone.isBilimit F G))

/-- Passing to opposite categories preserves conflation-exactness. -/
theorem op [F.Additive] (hF : E.IsConflationExact E' F) :
    E.op.IsConflationExact E'.op F.op where
  map_conflation {S} hS := by
    have h := hF.map_conflation ((E.op_conflation S).mp hS)
    exact (E'.op_conflation (S.map F.op)).mpr (by
      rw [ShortComplex.unop_map_op]
      exact h)

end IsConflationExact

/-- An additive functor **reflects conflations** when a short complex is a source conflation
whenever its image is a target conflation. Together with `IsConflationExact`, this says that a
short complex is a source conflation exactly when its image is a target conflation.

Bühler, Definition 5.1, asks this of every composable pair of morphisms, not only of the pairs with
composite zero. His condition is this one together with faithfulness of `F`: a functor that is not
faithful can send a composable pair with nonzero composite to a conflation. -/
structure ReflectsConflations (E : ExactStructure C) (E' : ExactStructure D) (F : C ⥤ D)
    [F.Additive] : Prop where
  /-- A short complex whose image is a conflation was already a conflation. -/
  reflects_conflation : ∀ {S : ShortComplex C}, E'.Conflation (S.map F) → E.Conflation S

namespace ReflectsConflations

variable {E : ExactStructure C} {E' : ExactStructure D} {E'' : ExactStructure K}
variable {F G : C ⥤ D} {H : D ⥤ K}

/-- The identity functor reflects conflations. -/
protected theorem id : E.ReflectsConflations E (𝟭 C) where
  reflects_conflation hS := by simpa using hS

/-- A composite of functors which reflect conflations reflects conflations. -/
protected theorem comp [F.Additive] [H.Additive] (hF : E.ReflectsConflations E' F)
    (hH : E'.ReflectsConflations E'' H) : E.ReflectsConflations E'' (F ⋙ H) where
  reflects_conflation {S} hS := by
    apply hF.reflects_conflation
    apply hH.reflects_conflation
    simpa only [ShortComplex.map_comp] using hS

/-- Reflection of conflations is preserved by replacing a functor with a naturally isomorphic
additive functor. -/
theorem of_iso [F.Additive] [G.Additive] (hF : E.ReflectsConflations E' F) (e : F ≅ G) :
    E.ReflectsConflations E' G where
  reflects_conflation {S} hS := by
    apply hF.reflects_conflation
    exact E'.conflation_of_iso (S.mapNatIso e).symm hS

/-- Naturally isomorphic additive functors reflect conflations together. -/
theorem iff_of_iso [F.Additive] [G.Additive] (e : F ≅ G) :
    E.ReflectsConflations E' F ↔ E.ReflectsConflations E' G :=
  ⟨fun hF ↦ hF.of_iso e, fun hG ↦ hG.of_iso e.symm⟩

/-- Passing to opposite categories preserves reflection of conflations. -/
theorem op [F.Additive] (hF : E.ReflectsConflations E' F) :
    E.op.ReflectsConflations E'.op F.op where
  reflects_conflation {S} hS := by
    rw [op_conflation, ShortComplex.unop_map_op] at hS
    exact (E.op_conflation S).mpr (hF.reflects_conflation hS)

/-- **Reflecting deflations.** A fully faithful functor `F` which reflects conflations reflects
every deflation `F X ↠ F Y` whose kernel lies in the essential image of `F`. -/
theorem isDeflation_of_isDeflation_map [F.Additive] [F.Full] [F.Faithful]
    (hF : E.ReflectsConflations E' F) {X Y : C} {p : X ⟶ Y} (hp : E'.IsDeflation (F.map p))
    (hker : ∀ {K : D} {i : K ⟶ F.obj X} (w : i ≫ F.map p = 0),
      E'.Conflation (ShortComplex.mk i (F.map p) w) → F.essImage K) : E.IsDeflation p := by
  obtain ⟨K, i, w, hS⟩ := (ConflationClass.isDeflation_iff E'.toConflationClass _).1 hp
  obtain ⟨K', ⟨e⟩⟩ := hker w hS
  have w' : F.preimage (e.hom ≫ i) ≫ p = 0 := F.map_injective (by simp [w])
  exact E.isDeflation_g (S := ShortComplex.mk _ p w') (hF.reflects_conflation
    (E'.conflation_of_iso (S := ShortComplex.mk i (F.map p) w)
      (ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)) hS))

/-- **Reflecting inflations.** A fully faithful functor `F` which reflects conflations reflects
every inflation `F X ↣ F Y` whose cokernel lies in the essential image of `F`. -/
theorem isInflation_of_isInflation_map [F.Additive] [F.Full] [F.Faithful]
    (hF : E.ReflectsConflations E' F) {X Y : C} {i : X ⟶ Y} (hi : E'.IsInflation (F.map i))
    (hcoker : ∀ {K : D} {p : F.obj Y ⟶ K} (w : F.map i ≫ p = 0),
      E'.Conflation (ShortComplex.mk (F.map i) p w) → F.essImage K) : E.IsInflation i := by
  obtain ⟨K, p, w, hS⟩ := (ConflationClass.isInflation_iff E'.toConflationClass _).1 hi
  obtain ⟨K', ⟨e⟩⟩ := hcoker w hS
  have w' : i ≫ F.preimage (p ≫ e.inv) = 0 := F.map_injective (by simp [reassoc_of% w])
  exact E.isInflation_f (S := ShortComplex.mk i _ w') (hF.reflects_conflation
    (E'.conflation_of_iso (S := ShortComplex.mk (F.map i) p w)
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp)) hS))

end ReflectsConflations

/-- **Conflation-exactness is self-dual**: the opposite functor is conflation-exact for the
opposite exact structures exactly when the functor is conflation-exact. -/
@[simp]
theorem isConflationExact_op_iff {E : ExactStructure C} {E' : ExactStructure D} {F : C ⥤ D}
    [F.Additive] : E.op.IsConflationExact E'.op F.op ↔ E.IsConflationExact E' F := by
  refine ⟨fun hF ↦ ⟨fun {S} hS ↦ ?_⟩, IsConflationExact.op⟩
  have h := hF.map_conflation ((E.op_conflation_op_iff S).mpr hS)
  rwa [op_conflation, ShortComplex.unop_map_op] at h

/-- **Reflection of conflations is self-dual**: the opposite functor reflects the conflations of
the opposite exact structures exactly when the functor reflects conflations. -/
@[simp]
theorem reflectsConflations_op_iff {E : ExactStructure C} {E' : ExactStructure D} {F : C ⥤ D}
    [F.Additive] : E.op.ReflectsConflations E'.op F.op ↔ E.ReflectsConflations E' F := by
  refine ⟨fun hF ↦ ⟨fun {S} hS ↦ ?_⟩, ReflectsConflations.op⟩
  refine (E.op_conflation_op_iff S).mp (hF.reflects_conflation ?_)
  rwa [op_conflation, ShortComplex.unop_map_op]

/-- If a functor both preserves and reflects conflations, a short complex is distinguished exactly
when its image is distinguished. -/
theorem conflation_map_iff {E : ExactStructure C} {E' : ExactStructure D} {F : C ⥤ D}
    [F.Additive] (hF : E.IsConflationExact E' F)
    (hF' : E.ReflectsConflations E' F) (S : ShortComplex C) :
    E'.Conflation (S.map F) ↔ E.Conflation S :=
  ⟨hF'.reflects_conflation, hF.map_conflation⟩

/-- If a functor `H` both preserves and reflects conflations, a functor `F` into its source is
conflation-exact exactly when `F ⋙ H` is. -/
theorem isConflationExact_comp_iff {E : ExactStructure C} {E' : ExactStructure D}
    {E'' : ExactStructure K} {F : C ⥤ D} {H : D ⥤ K} [F.Additive] [H.Additive]
    (hH : E'.IsConflationExact E'' H) (hH' : E'.ReflectsConflations E'' H) :
    E.IsConflationExact E'' (F ⋙ H) ↔ E.IsConflationExact E' F := by
  refine ⟨fun h ↦ ⟨fun hS ↦ hH'.reflects_conflation ?_⟩, fun hF ↦ hF.comp hH⟩
  simpa only [ShortComplex.map_comp] using h.map_conflation hS

/-- Every additive functor preserves split conflations. -/
theorem isConflationExact_split (F : C ⥤ D) [F.Additive] :
    (split C).IsConflationExact (split D) F where
  map_conflation {S} hS := by
    obtain ⟨s⟩ := (split_conflation S).mp hS
    exact (split_conflation (S.map F)).mpr ⟨s.map F⟩

/-- An additive functor whose values are zero objects is conflation-exact, for any two exact
structures. -/
theorem isConflationExact_of_isZero {E : ExactStructure C} {E' : ExactStructure D} {F : C ⥤ D}
    [F.Additive] (h : ∀ X, IsZero (F.obj X)) : E.IsConflationExact E' F where
  map_conflation _ := E'.conflation_of_splitting
    { r := 0
      s := 0
      f_r := (h _).eq_of_src _ _
      s_g := (h _).eq_of_src _ _
      id := (h _).eq_of_src _ _ }

/-- **The identity functor from the split exact structure to any exact structure `E` is
conflation-exact**: a split short complex is a conflation of every exact structure. -/
theorem isConflationExact_id_split (E : ExactStructure C) :
    (split C).IsConflationExact E (𝟭 C) where
  map_conflation {S} hS := by
    simpa only [ShortComplex.map_id] using E.conflation_of_split_conflation hS

/-- **The identity functor from the split exact structure to `E` reflects conflations exactly
when `E` is the split structure.** -/
theorem reflectsConflations_id_split_iff (E : ExactStructure C) :
    (split C).ReflectsConflations E (𝟭 C) ↔ E = split C := by
  refine ⟨fun h ↦ E.eq_split_iff.mpr fun {S} hS ↦ (split_conflation S).mp ?_, ?_⟩
  · exact h.reflects_conflation (by simpa only [ShortComplex.map_id] using hS)
  · rintro rfl
    exact ReflectsConflations.id

omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
/-- A functor is essentially surjective when the middle term of every target conflation has a
preimage up to isomorphism. -/
theorem essSurj_of_lift_conflation {E' : ExactStructure D} {F : C ⥤ D}
    (hlift : ∀ S : ShortComplex D, E'.Conflation S →
      ∃ X : C, Nonempty (F.obj X ≅ S.X₂)) :
    F.EssSurj where
  mem_essImage Y :=
    hlift _ (E'.conflation_zero_id Y)

section Abelian

variable {A : Type u₁} {B : Type u₂}
variable [Category.{v₁} A] [Abelian A] [Category.{v₂} B] [Abelian B]

/-- For the canonical exact structures on abelian categories, conflation-exactness is precisely
Mathlib's exactness condition: preservation of finite limits and finite colimits. -/
theorem isConflationExact_abelian_iff (F : A ⥤ B) [F.Additive] :
    (abelian A).IsConflationExact (abelian B) F ↔
      PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  constructor
  · intro hF
    apply ((CategoryTheory.Functor.exact_tfae F).out 1 4).mp
    intro S hS
    exact (abelian_conflation (S.map F)).mp
      (hF.map_conflation ((abelian_conflation S).mpr hS))
  · intro hF
    have hmap := ((CategoryTheory.Functor.exact_tfae F).out 1 4).mpr hF
    exact ⟨fun {S} hS ↦ (abelian_conflation (S.map F)).mpr
      (hmap S ((abelian_conflation S).mp hS))⟩

/-- An additive functor which is exact in Mathlib's finite-limit and finite-colimit sense is
conflation-exact for the canonical exact structures. -/
theorem isConflationExact_abelian (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (abelian A).IsConflationExact (abelian B) F :=
  (isConflationExact_abelian_iff F).mpr ⟨inferInstance, inferInstance⟩

/-- A faithful additive functor between abelian categories reflects conflations of the canonical
exact structures. No exactness assumption is needed for this direction. -/
theorem reflectsConflations_abelian_of_faithful (F : A ⥤ B) [F.Additive] [F.Faithful] :
    (abelian A).ReflectsConflations (abelian B) F where
  reflects_conflation {S} hS := by
    apply (abelian_conflation S).mpr
    exact CategoryTheory.ShortExact.reflects_shortExact_of_faithful F
      ((abelian_conflation (S.map F)).mp hS)

end Abelian

end ExactStructure

end TauCeti
