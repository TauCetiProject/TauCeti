/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CW.Complex
public import TauCeti.CategoryTheory.MorphismProperty.Quotient
public import TauCeti.Topology.Category.BasedTopologicalSpace.WeakEquivalence
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import Mathlib.CategoryTheory.Localization.Bousfield
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# Weak homotopy equivalences in the pointed homotopy category

Whether a based map is a weak homotopy equivalence depends only on its pointed homotopy class, so
the weak homotopy equivalences form a class `TauCeti.PointedHomotopyCat.weakEquivalences` of
morphisms of the pointed homotopy category, with the two out of three property.

Pointed CW complexes see a weak homotopy equivalence `f : X → Y` as an isomorphism: for a pointed
CW complex `K`, composition with `f` is a bijection `[K, X]_* → [K, Y]_*` of pointed homotopy
classes (`TauCeti.PointedHomotopyCat.bijective_comp_of_weakEquivalences`). This is the pointed form
of Hatcher's Proposition 4.22. No connectedness is assumed. It does not follow formally from the
statement about free homotopy classes: that statement turns a pointed homotopy `f ∘ g₀ ≃ f ∘ g₁`
into some free homotopy `g₀ ≃ g₁`, which need not lift the given one, and whose trace at the
basepoint can be a loop that is not null-homotopic. So the given homotopy has to be lifted relative
to the basepoint (`ContinuousMap.homotopicRel_of_comp_homotopicRel_subcomplex`).

Consequently a based map of pointed CW complexes is a weak homotopy equivalence exactly when
it is an isomorphism of `TauCeti.PointedCWHomotopyCat`, that is a pointed homotopy equivalence
(`TauCeti.PointedCWHomotopyCat.isIso_iff_weakEquivalences`): **Whitehead's theorem** for pointed CW
complexes.

## Main definitions

* `TauCeti.PointedHomotopyCat.weakEquivalences`: the pointed homotopy classes of weak homotopy
  equivalences.

## Main results

* `TauCeti.PointedHomotopyCat.bijective_comp_of_weakEquivalences`: composition with a weak homotopy
  equivalence is bijective on pointed homotopy classes of maps out of a pointed CW complex.
* `TauCeti.PointedCWHomotopyCat.isIso_iff_weakEquivalences`: Whitehead's theorem.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, Theorem 4.5 and
  Proposition 4.22.
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti

namespace BasedTopologicalSpace

variable {K X Y : BasedTopologicalSpace.{u}}

/-- Whether a based map is a weak homotopy equivalence depends only on its pointed homotopy
class. -/
instance : weakEquivalences.{u}.HasQuotient homotopicRel where
  iff _ _ _ _ h := by
    have h' := (homotopicRel_iff.1 h).homotopic
    simp only [weakEquivalences_iff]
    exact ⟨fun hf ↦ hf.of_homotopic h', fun hg ↦ hg.of_homotopic h'.symm⟩

/-- **Based maps out of a pointed CW complex lift through a weak homotopy equivalence** `f`, up to
homotopy relative to the basepoint. -/
theorem isPointedCW.exists_comp_homotopicRel (hK : isPointedCW K) {f : X ⟶ Y}
    (hf : f.toContinuousMap.IsWeakHomotopyEquivalence) (g : K ⟶ Y) :
    ∃ g' : K ⟶ X,
      (f.toContinuousMap.comp g'.toContinuousMap).HomotopicRel g.toContinuousMap
        {K.basepoint} := by
  obtain ⟨_, _, h⟩ := (isPointedCW_iff K).1 hK
  obtain ⟨g', hg', H⟩ := ContinuousMap.exists_extension_comp_homotopicRel_subcomplex
    (singletonSubcomplex h) (fun n _ ↦ hf.isNConnected n) g.toContinuousMap
    (.const _ X.basepoint) fun a ↦ by
      rw [show (a : K.carrier) = K.basepoint by simpa using a.property]
      exact f.map_basepoint.trans g.map_basepoint.symm
  exact ⟨⟨g', hg' ⟨_, by simp⟩⟩, by simpa using H⟩

/-- **Based lifts through a weak homotopy equivalence are unique**, up to homotopy relative to the
basepoint: two based maps out of a pointed CW complex are pointed homotopic as soon as their
composites with a weak homotopy equivalence are. -/
theorem isPointedCW.homotopicRel_of_comp (hK : isPointedCW K) {f : X ⟶ Y}
    (hf : f.toContinuousMap.IsWeakHomotopyEquivalence) {g₀ g₁ : K ⟶ X}
    (h : (f.toContinuousMap.comp g₀.toContinuousMap).HomotopicRel
      (f.toContinuousMap.comp g₁.toContinuousMap) {K.basepoint}) :
    g₀.toContinuousMap.HomotopicRel g₁.toContinuousMap {K.basepoint} := by
  obtain ⟨_, _, hb⟩ := (isPointedCW_iff K).1 hK
  have H := ContinuousMap.homotopicRel_of_comp_homotopicRel_subcomplex (singletonSubcomplex hb)
    (fun n _ ↦ hf.isNConnected (n + 1)) (g₀ := g₀.toContinuousMap) (g₁ := g₁.toContinuousMap)
    (by simp) (by simpa using h)
  simpa using H

end BasedTopologicalSpace

namespace PointedHomotopyCat

/-- The **weak homotopy equivalences of the pointed homotopy category**: the pointed homotopy
classes of the based maps which are weak homotopy equivalences. By
`TauCeti.PointedHomotopyCat.weakEquivalences_quotient_map_iff`, any representative can be used to
test this. -/
def weakEquivalences : MorphismProperty PointedHomotopyCat.{u} :=
  BasedTopologicalSpace.weakEquivalences.quotient BasedTopologicalSpace.homotopicRel

/-- The pointed homotopy class of a based map `f` is a weak equivalence exactly when `f` is a weak
homotopy equivalence. -/
@[simp]
theorem weakEquivalences_quotient_map_iff {X Y : BasedTopologicalSpace.{u}} {f : X ⟶ Y} :
    weakEquivalences (quotient.map f) ↔ f.toContinuousMap.IsWeakHomotopyEquivalence :=
  (MorphismProperty.quotient_iff _ _ f).trans BasedTopologicalSpace.weakEquivalences_iff

lemma weakEquivalences_iff {X Y : PointedHomotopyCat.{u}} {φ : X ⟶ Y} :
    weakEquivalences φ ↔
      ∃ f : X.as ⟶ Y.as, quotient.map f = φ ∧ f.toContinuousMap.IsWeakHomotopyEquivalence := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨f, rfl⟩ := quotient.map_surjective φ
    exact ⟨f, rfl, weakEquivalences_quotient_map_iff.1 h⟩
  · rintro ⟨f, rfl, hf⟩
    exact weakEquivalences_quotient_map_iff.2 hf

instance : weakEquivalences.{u}.HasTwoOutOfThreeProperty :=
  inferInstanceAs (MorphismProperty.quotient _ _).HasTwoOutOfThreeProperty

instance : weakEquivalences.{u}.IsMultiplicative :=
  inferInstanceAs (MorphismProperty.quotient _ _).IsMultiplicative

/-- An isomorphism of the pointed homotopy category is a weak homotopy equivalence. -/
theorem weakEquivalences_of_isIso {X Y : PointedHomotopyCat.{u}} (φ : X ⟶ Y) [IsIso φ] :
    weakEquivalences φ := by
  obtain ⟨f, rfl⟩ := quotient.map_surjective φ
  -- `X` is `quotient.obj X.as` by definition, and likewise for `Y`.
  have : IsIso (quotient.map f) := ‹_›
  obtain ⟨g, hg⟩ := quotient.map_surjective (inv (quotient.map f))
  exact weakEquivalences_iff.2 ⟨f, rfl, ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence
    ⟨f.toContinuousMap, g.toContinuousMap,
      ((quotient_map_comp_eq_id_iff f g).1 (by rw [hg, IsIso.hom_inv_id])).homotopic,
      ((quotient_map_comp_eq_id_iff g f).1 (by rw [hg, IsIso.inv_hom_id])).homotopic⟩⟩

instance : weakEquivalences.{u}.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition
    fun _ _ φ (_ : IsIso φ) ↦ weakEquivalences_of_isIso φ

/-- **Pointed CW complexes see weak homotopy equivalences as isomorphisms** (the pointed form of
Hatcher, Proposition 4.22): for a pointed CW complex `K`, composition with a weak homotopy
equivalence `φ : X → Y` is a bijection `[K, X]_* → [K, Y]_*` of pointed homotopy classes. -/
theorem bijective_comp_of_weakEquivalences {K X Y : PointedHomotopyCat.{u}} (hK : isPointedCW K)
    {φ : X ⟶ Y} (hφ : weakEquivalences φ) :
    Function.Bijective fun ψ : K ⟶ X ↦ ψ ≫ φ := by
  obtain ⟨f, rfl, hf⟩ := weakEquivalences_iff.1 hφ
  -- `K` is `quotient.obj K.as` by definition, so `quotient.map_comp` applies to maps out of `K`.
  refine ⟨fun ψ₀ ψ₁ h ↦ ?_, fun ψ ↦ ?_⟩
  · obtain ⟨g₀, rfl⟩ := quotient.map_surjective ψ₀
    obtain ⟨g₁, rfl⟩ := quotient.map_surjective ψ₁
    have h' : quotient.map (g₀ ≫ f) = quotient.map (g₁ ≫ f) :=
      (quotient.map_comp g₀ f).trans (h.trans (quotient.map_comp g₁ f).symm)
    exact (quotient_map_eq_iff _ _).2 (BasedTopologicalSpace.isPointedCW.homotopicRel_of_comp hK hf
      (by simpa using (quotient_map_eq_iff _ _).1 h'))
  · obtain ⟨g, rfl⟩ := quotient.map_surjective ψ
    obtain ⟨g', hg'⟩ := BasedTopologicalSpace.isPointedCW.exists_comp_homotopicRel hK hf g
    exact ⟨quotient.map g', (quotient.map_comp _ _).symm.trans
      ((quotient_map_eq_iff _ _).2 (by simpa using hg'))⟩

end PointedHomotopyCat

namespace PointedCWHomotopyCat

open PointedHomotopyCat

/-- **Whitehead's theorem for pointed CW complexes** (Hatcher, Theorem 4.5): a morphism of
`TauCeti.PointedCWHomotopyCat` is an isomorphism, that is the class of a pointed homotopy
equivalence, exactly when it is a weak homotopy equivalence. -/
theorem isIso_iff_weakEquivalences {X Y : PointedCWHomotopyCat.{u}} (φ : X ⟶ Y) :
    IsIso φ ↔ weakEquivalences φ.hom := by
  rw [← ObjectProperty.isIso_hom_iff]
  exact ⟨fun _ ↦ weakEquivalences_of_isIso _, fun h ↦
    (PointedHomotopyCat.isPointedCW.isColocal_iff_isIso φ.hom X.property Y.property).1
      fun _ hK ↦ bijective_comp_of_weakEquivalences hK h⟩

end PointedCWHomotopyCat

end TauCeti
