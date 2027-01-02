/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergSteenrod
public import TauCeti.AlgebraicTopology.Singular.DiskSphere
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# Comparing cell pairs with punctured disks in extraordinary homology

The relative map of a homology pretheory on a map of pairs is an
isomorphism when the two absolute maps are homotopy equivalences.
The disk relative to its boundary thus has the homology of the disk
relative to the complement of the center in every degree.
-/

public section

open CategoryTheory Limits ComposableArrows TauCeti

universe u

namespace TopPair.HomologyPretheory

section Absolute

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}
  (H : HomologyPretheory.{u} C c) [H.IsHomotopyInvariant] {X Y : TopCat.{u}}

/-- Homotopy invariance for pairs implies absolute homotopy invariance. -/
theorem H_map_eq_of_homotopy {f g : X ⟶ Y} (h : TopCat.Homotopy f g) (i : ι) :
    (H.H i).map f = (H.H i).map g := by
  have ht : Homotopy (incl.map f) (incl.map g) := by
    refine ⟨h, TopCat.Homotopy.refl (𝟙 _), ?_⟩
    ext x
    exact PEmpty.elim x.1
  apply (cancel_mono ((H.iso i).hom.app Y)).1
  rw [(H.iso i).hom.naturality, (H.iso i).hom.naturality,
    Functor.comp_map, Functor.comp_map, H.map_eq_of_homotopy ht]

/-- Every homotopy equivalence of spaces induces an isomorphism on absolute homology. -/
theorem isIso_H_map_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (i : ι) :
    IsIso ((H.H i).map (TopCat.ofHom e.toFun)) := by
  obtain ⟨hl⟩ := e.left_inv
  obtain ⟨hr⟩ := e.right_inv
  refine ⟨(H.H i).map (TopCat.ofHom e.invFun), ?_, ?_⟩
  · rw [← Functor.map_comp, ← (H.H i).map_id]
    exact H.H_map_eq_of_homotopy hl i
  · rw [← Functor.map_comp, ← (H.H i).map_id]
    exact H.H_map_eq_of_homotopy hr i

end Absolute

section Relative

variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
  (H : HomologyPretheory.{u} C c) [H.HasPairSequence] {P Q : TopPair.{u}}

/-- Compare relative groups by the ambient and subspace maps in two adjacent degrees. -/
theorem isIso_Hₚ_map_of_isIso (f : P ⟶ Q) (i j : ι) (hij : c.Rel i j)
    [h₀ : Epi ((H.H i).map (Hom.snd f))] [h₁ : IsIso ((H.H i).map (Hom.fst f))]
    [h₃ : IsIso ((H.H j).map (Hom.snd f))] [h₄ : Mono ((H.H j).map (Hom.fst f))] :
    IsIso ((H.Hₚ i).map f) := by
  have hw (k : ι) : (H.H k).map P.map ≫ (H.H k).map (Hom.fst f) =
      (H.H k).map (Hom.snd f) ≫ (H.H k).map Q.map := by
    rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w]
  have h := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (H.exact_pair_sequence P i j hij) (H.exact_pair_sequence Q i j hij)
    (homMk₄ ((H.H i).map (Hom.snd f)) ((H.H i).map (Hom.fst f)) ((H.Hₚ i).map f)
      ((H.H j).map (Hom.snd f)) ((H.H j).map (Hom.fst f)) (hw i) (H.hFstToHₚ_naturality f i)
      ((H.δ i j).naturality f).symm (hw j))
  simp only [app', Fin.mk_zero, Fin.mk_one, homMk₄_app_zero, homMk₄_app_one,
    homMk₄_app_two, homMk₄_app_three, homMk₄_app_four] at h
  exact h h₀ h₁ h₃ h₄

end Relative

/-- The natural comparison with the punctured disk is an isomorphism in every
degree of a homotopy-invariant pretheory with exact pair sequences. -/
theorem isIso_Hₚ_map_diskBoundaryPairToComplDiskCenter
    {C : Type*} [Category* C] [Abelian C] (H : HomologyPretheory.{u} C (ComplexShape.down ℤ))
    [H.HasPairSequence] [H.IsHomotopyInvariant] (n : ℕ) (k : ℤ) :
    IsIso ((H.Hₚ k).map (diskBoundaryPairToComplDiskCenter.{u} n)) := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_diskBoundaryPairToComplDiskCenter.{u} n
  have hs (i : ℤ) : IsIso ((H.H i).map
      (TopPair.Hom.snd (diskBoundaryPairToComplDiskCenter.{u} n))) := by
    rw [← he]
    exact H.isIso_H_map_of_homotopyEquiv (X := TopCat.diskBoundary.{u} n)
      (Y := TopCat.of ({diskCenter n}ᶜ : Set (TopCat.disk.{u} n))) e i
  have hf (i : ℤ) : IsIso ((H.H i).map
      (TopPair.Hom.fst (diskBoundaryPairToComplDiskCenter.{u} n))) := by
    rw [diskBoundaryPairToComplDiskCenter_fst]
    infer_instance
  exact H.isIso_Hₚ_map_of_isIso _ k (k - 1) (show k - 1 + 1 = k by simp)

end TopPair.HomologyPretheory
end
