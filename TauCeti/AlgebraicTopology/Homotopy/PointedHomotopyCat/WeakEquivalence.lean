/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CWComplex
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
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
statement about free homotopy classes: the trace at the basepoint of a free homotopy lifting a
pointed one is a loop that need not be null-homotopic, so the homotopy has to be lifted relative to
the basepoint (`ContinuousMap.IsWeakHomotopyEquivalence.homotopicRel_of_comp_homotopicRel`).

By the Yoneda lemma, a based map of pointed CW complexes is a weak homotopy equivalence exactly when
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

/-- **Based maps out of a pointed CW complex lift through a weak homotopy equivalence** `f`, up to
homotopy relative to the basepoint. -/
theorem isPointedCW.exists_comp_homotopicRel (hK : isPointedCW K) {f : X ⟶ Y}
    (hf : f.toContinuousMap.IsWeakHomotopyEquivalence) (g : K ⟶ Y) :
    ∃ g' : K ⟶ X,
      (f.toContinuousMap.comp g'.toContinuousMap).HomotopicRel g.toContinuousMap
        {K.basepoint} := by
  obtain ⟨_, _, h⟩ := (isPointedCW_iff K).1 hK
  obtain ⟨g', hg', H⟩ := hf.exists_extension_comp_homotopicRel_subcomplex (singletonSubcomplex h)
    g.toContinuousMap (.const _ X.basepoint) fun a ↦ by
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
  have H := hf.homotopicRel_of_comp_homotopicRel_subcomplex (singletonSubcomplex hb)
    (g₀ := g₀.toContinuousMap) (g₁ := g₁.toContinuousMap) (by simp)
    (by simpa using h)
  simpa using H

end BasedTopologicalSpace

namespace PointedHomotopyCat

/-- The **weak homotopy equivalences of the pointed homotopy category**: the pointed homotopy
classes of the based maps which are weak homotopy equivalences. By
`TauCeti.PointedHomotopyCat.weakEquivalences_quotient_map_iff`, any representative can be used to
test this. -/
def weakEquivalences : MorphismProperty PointedHomotopyCat.{u} := fun X Y φ ↦
  ∃ f : X.as ⟶ Y.as, quotient.map f = φ ∧ f.toContinuousMap.IsWeakHomotopyEquivalence

lemma weakEquivalences_iff {X Y : PointedHomotopyCat.{u}} {φ : X ⟶ Y} :
    weakEquivalences φ ↔
      ∃ f : X.as ⟶ Y.as, quotient.map f = φ ∧ f.toContinuousMap.IsWeakHomotopyEquivalence :=
  Iff.rfl

/-- The pointed homotopy class of a based map `f` is a weak equivalence exactly when `f` is a weak
homotopy equivalence. -/
@[simp]
theorem weakEquivalences_quotient_map_iff {X Y : BasedTopologicalSpace.{u}} {f : X ⟶ Y} :
    weakEquivalences (quotient.map f) ↔ f.toContinuousMap.IsWeakHomotopyEquivalence :=
  ⟨fun ⟨_, hg, hg'⟩ ↦ hg'.of_homotopic ((quotient_map_eq_iff _ _).1 hg).homotopic,
    fun h ↦ ⟨f, rfl, h⟩⟩

instance : weakEquivalences.{u}.HasTwoOutOfThreeProperty where
  comp_mem φ ψ hφ hψ := by
    obtain ⟨f, rfl, hf⟩ := hφ
    obtain ⟨g, rfl, hg⟩ := hψ
    exact ⟨f ≫ g, quotient.map_comp f g, by simpa using hg.comp hf⟩
  of_postcomp φ ψ hψ h := by
    obtain ⟨f, rfl⟩ := quotient.map_surjective φ
    obtain ⟨g, rfl, hg⟩ := hψ
    have h' : weakEquivalences (quotient.map (f ≫ g)) := by rwa [quotient.map_comp]
    exact ⟨f, rfl, hg.of_postcomp (by simpa using weakEquivalences_quotient_map_iff.1 h')⟩
  of_precomp φ ψ hφ h := by
    obtain ⟨f, rfl, hf⟩ := hφ
    obtain ⟨g, rfl⟩ := quotient.map_surjective ψ
    have h' : weakEquivalences (quotient.map (f ≫ g)) := by rwa [quotient.map_comp]
    exact ⟨g, rfl, hf.of_precomp (by simpa using weakEquivalences_quotient_map_iff.1 h')⟩

instance : weakEquivalences.{u}.IsMultiplicative where
  id_mem X := ⟨𝟙 X.as, quotient.map_id X.as, by simpa using .id⟩

/-- An isomorphism of the pointed homotopy category is a weak homotopy equivalence. -/
theorem weakEquivalences_of_isIso {X Y : PointedHomotopyCat.{u}} (φ : X ⟶ Y) [IsIso φ] :
    weakEquivalences φ := by
  obtain ⟨f, hf⟩ := quotient.map_surjective φ
  obtain ⟨g, hg⟩ := quotient.map_surjective (show Y ⟶ X from inv φ)
  have e₁ : φ ≫ inv φ = 𝟙 X := IsIso.hom_inv_id φ
  have e₂ : inv φ ≫ φ = 𝟙 Y := IsIso.inv_hom_id φ
  have h₁ : quotient.map (f ≫ g) = quotient.map (𝟙 X.as) :=
    (quotient.map_comp f g).trans <| (congr($hf ≫ $hg).trans e₁).trans
      (quotient.map_id X.as).symm
  have h₂ : quotient.map (g ≫ f) = quotient.map (𝟙 Y.as) :=
    (quotient.map_comp g f).trans <| (congr($hg ≫ $hf).trans e₂).trans
      (quotient.map_id Y.as).symm
  refine ⟨f, hf, ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence
    ⟨f.toContinuousMap, g.toContinuousMap,
      by simpa using ((quotient_map_eq_iff _ _).1 h₁).homotopic,
      by simpa using ((quotient_map_eq_iff _ _).1 h₂).homotopic⟩⟩

/-- **Pointed CW complexes see weak homotopy equivalences as isomorphisms** (the pointed form of
Hatcher, Proposition 4.22): for a pointed CW complex `K`, composition with a weak homotopy
equivalence `φ : X → Y` is a bijection `[K, X]_* → [K, Y]_*` of pointed homotopy classes. -/
theorem bijective_comp_of_weakEquivalences {K X Y : PointedHomotopyCat.{u}} (hK : isPointedCW K)
    {φ : X ⟶ Y} (hφ : weakEquivalences φ) :
    Function.Bijective fun ψ : K ⟶ X ↦ ψ ≫ φ := by
  obtain ⟨f, rfl, hf⟩ := hφ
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
  refine ⟨fun _ ↦ weakEquivalences_of_isIso
    ((PointedHomotopyCat.isPointedCW.ι).map φ), fun h ↦ ?_⟩
  refine isIso_iff_yoneda_map_bijective φ |>.2 fun K ↦ ?_
  have hb := bijective_comp_of_weakEquivalences K.property h
  refine ⟨fun ψ₀ ψ₁ h' ↦ ObjectProperty.hom_ext _ (hb.1 congr(($h').hom)), fun ψ ↦ ?_⟩
  obtain ⟨χ, hχ⟩ := hb.2 ψ.hom
  exact ⟨ObjectProperty.homMk χ, ObjectProperty.hom_ext _ hχ⟩

end PointedCWHomotopyCat

end TauCeti
