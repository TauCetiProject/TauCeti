/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.Topology.ContinuousMap.CodRestrict
public import TauCeti.Topology.Homotopy.Extension.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.Pushout
import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Topology.Homotopy.Extension.Pushout

/-!
# Cofibrations and weak equivalences on a union of two closed subspaces

Let `A` be a closed subset of a space `X` and `j : W → X` a closed embedding. Then `A ∪ j(W)` is
the pushout of `A` and `W` along `j⁻¹(A)` (`TauCeti.isPushout_union_range`). If `j⁻¹(A) ⊆ W` has
the homotopy extension property, the facts about attaching along a cofibration therefore apply to
subspaces of `X`:

* the inclusion of `A` into `A ∪ j(W)` is a cofibration, so `A` has the homotopy extension property
  in `X` as soon as `A ∪ j(W)` does (`TauCeti.HasHomotopyExtensionProperty.of_union_range`);
* a map of such unions is a weak homotopy equivalence if it is one on `A`, on `W` and on `j⁻¹(A)`
  (`ContinuousMap.isWeakHomotopyEquivalence_mapsToRestrict_union_range`). This is the gluing lemma
  `CategoryTheory.IsPushout.isWeakHomotopyEquivalence_of_commSq`.

These are the forms in which one climbs a finite union of closed subspaces one member at a time.

## References

* R. Brown, *Topology and Groupoids*, 2006, Sections 7.4 and 7.5.
-/

public section

open CategoryTheory Set Topology

universe u

namespace TauCeti

variable {W X : Type u} [TopologicalSpace W] [TopologicalSpace X] {A : Set X} {j : C(W, X)}

/-- **A union of two closed subspaces is a pushout.** If `A ⊆ X` is closed and `j : W → X` is a
closed embedding, then `A ∪ j(W)` is obtained from `A` by attaching `W` along `j⁻¹(A)`. -/
theorem isPushout_union_range (hA : IsClosed A) (hj : IsClosedEmbedding j) :
    IsPushout (TopCat.ofHom ⟨((↑) : j ⁻¹' A → W), continuous_subtypeVal⟩)
      (TopCat.ofHom (j.mapsToRestrict (mapsTo_preimage j A)))
      (TopCat.ofHom (j.codRestrict (A ∪ range j) fun w ↦ .inr ⟨w, rfl⟩))
      (TopCat.ofHom (ContinuousMap.inclusion (subset_union_left (s := A) (t := range j)))) := by
  have hval (w : W) : (j.codRestrict (A ∪ range j) (fun w ↦ .inr ⟨w, rfl⟩) w : X) = j w :=
    j.coe_codRestrict_apply _ _ w
  refine .of_isClosedEmbedding_of_range_union_range ?_ ?_ ?_ ?_ ?_
  · ext w
    simpa using hval w
  · refine .of_continuous_injective_isClosedMap (ContinuousMap.continuous _)
      (fun w w' h ↦ hj.injective ((hval w).symm.trans ((congrArg Subtype.val h).trans (hval w'))))
      fun s hs ↦ ?_
    convert (hj.isClosedMap s hs).preimage (continuous_subtypeVal (p := (· ∈ A ∪ range j))) using 1
    rw [← preimage_image_eq (_ '' s) Subtype.val_injective, image_image]
    exact congrArg _ (image_congr fun w _ ↦ hval w)
  · exact .inclusion subset_union_left (hA.preimage continuous_subtypeVal)
  · refine eq_univ_of_forall ?_
    rintro ⟨x, hx | ⟨w, rfl⟩⟩
    exacts [.inr ⟨⟨x, hx⟩, rfl⟩, .inl ⟨w, Subtype.ext (hval w)⟩]
  · rintro w ⟨a, ha⟩ h
    have h' : j w = a := (hval w).symm.trans (congrArg Subtype.val h)
    subst h'
    exact ⟨⟨w, ha⟩, rfl, Subtype.ext (j.coe_mapsToRestrict_apply _ _)⟩

/-- **The first member of a union is a cofibration.** Let `A ⊆ X` be closed and `j : W → X` a closed
embedding such that `j⁻¹(A) ⊆ W` has the homotopy extension property. If `A ∪ j(W)` has the
homotopy extension property in `X`, then so does `A`. -/
theorem HasHomotopyExtensionProperty.of_union_range
    (h : HasHomotopyExtensionProperty (A ∪ range j)) (hA : IsClosed A) (hj : IsClosedEmbedding j)
    (hW : HasHomotopyExtensionProperty (j ⁻¹' A)) : HasHomotopyExtensionProperty A := by
  have hk := (isPushout_union_range hA hj).hasHomotopyExtensionProperty_range_inr
    IsEmbedding.subtypeVal (Subtype.range_coe.symm ▸ hW)
  have := hk.image_of_isEmbedding (IsEmbedding.subtypeVal (p := (· ∈ A ∪ range j)))
    (Subtype.range_coe.symm ▸ h)
  convert this using 1
  ext x
  constructor
  · exact fun hx ↦ ⟨⟨x, .inl hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact a.property

end TauCeti

namespace ContinuousMap

open TauCeti

variable {W X W' X' : Type u} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace W']
  [TopologicalSpace X'] {A : Set X} {A' : Set X'} {j : C(W, X)} {j' : C(W', X')}

/-- **The gluing lemma for a union of two closed subspaces.** Let `A ⊆ X` and `A' ⊆ X'` be closed,
and let `j : W → X` and `j' : W' → X'` be closed embeddings such that `j⁻¹(A)` and `j'⁻¹(A')` have
the homotopy extension property. Let `f : X → X'` and `g : W → W'` satisfy `f ∘ j = j' ∘ g`, and
suppose that `f` maps `A` to `A'`. If `g`, the restriction `A → A'` of `f` and the restriction
`j⁻¹(A) → j'⁻¹(A')` of `g` are weak homotopy equivalences, then so is the restriction
`A ∪ j(W) → A' ∪ j'(W')` of `f`. -/
theorem isWeakHomotopyEquivalence_mapsToRestrict_union_range {f : C(X, X')} {g : C(W, W')}
    (hA : IsClosed A) (hA' : IsClosed A') (hj : IsClosedEmbedding j) (hj' : IsClosedEmbedding j')
    (hW : HasHomotopyExtensionProperty (j ⁻¹' A)) (hW' : HasHomotopyExtensionProperty (j' ⁻¹' A'))
    (hfg : f.comp j = j'.comp g) {hf : MapsTo f A A'} {hg : MapsTo g (j ⁻¹' A) (j' ⁻¹' A')}
    (wg : g.IsWeakHomotopyEquivalence) (wf : (f.mapsToRestrict hf).IsWeakHomotopyEquivalence)
    (wI : (g.mapsToRestrict hg).IsWeakHomotopyEquivalence)
    (h : MapsTo f (A ∪ range j) (A' ∪ range j')) :
    (f.mapsToRestrict h).IsWeakHomotopyEquivalence :=
  (isPushout_union_range hA hj).isWeakHomotopyEquivalence_of_commSq
    (isPushout_union_range hA' hj') .subtypeVal .subtypeVal (Subtype.range_coe.symm ▸ hW)
    (Subtype.range_coe.symm ▸ hW') (γ := TopCat.ofHom (g.mapsToRestrict hg))
    (α := TopCat.ofHom (f.mapsToRestrict hf)) (β := TopCat.ofHom g)
    (π := TopCat.ofHom (f.mapsToRestrict h))
    ⟨by ext w; exact (g.coe_mapsToRestrict_apply hg w).symm⟩
    ⟨by
      ext w
      simpa using (DFunLike.congr_fun hfg w.val)⟩
    ⟨by
      ext w
      have h₁ := j.coe_codRestrict_apply (A ∪ range j) (fun w ↦ .inr ⟨w, rfl⟩) w
      have h₂ := j'.coe_codRestrict_apply (A' ∪ range j') (fun w ↦ .inr ⟨w, rfl⟩) (g w)
      exact (f.coe_mapsToRestrict_apply h _).trans
        ((congrArg f h₁).trans ((DFunLike.congr_fun hfg w).trans h₂.symm))⟩
    ⟨by
      ext a
      simp⟩ wI wg wf

end ContinuousMap
