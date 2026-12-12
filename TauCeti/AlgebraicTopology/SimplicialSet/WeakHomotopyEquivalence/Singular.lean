/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization

/-!
# Detecting homotopy equivalences of realizations by singular test objects

For any simplicial map, being a homotopy equivalence after realization is detected by
precomposition on homotopy classes with values in singular complexes. When the source and
target split off singular complexes this yields a simplicial homotopy inverse.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace SSet

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/-- The homotopy classes of maps into a singular complex are invariant under a homotopy
equivalence of the realizations. -/
theorem singular_homotopy_test {T : TopCat.{u}} (e : ContinuousMap.HomotopyEquiv |X| |Y|)
    (he : e.toFun = (toTop.map f).hom) :
    (∀ g : X ⟶ TopCat.toSSet.obj T,
      ∃ h : Y ⟶ TopCat.toSSet.obj T, Nonempty (Homotopy (f ≫ h) g)) ∧
    ∀ h h' : Y ⟶ TopCat.toSSet.obj T, Nonempty (Homotopy (f ≫ h) (f ≫ h')) →
      Nonempty (Homotopy h h') := by
  constructor
  · intro g
    let a := (sSetTopAdj.homEquiv X T).symm g
    let b : |Y| ⟶ T := TopCat.ofHom (a.hom.comp e.invFun)
    refine ⟨sSetTopAdj.homEquiv Y T b, ?_⟩
    rw [nonempty_homotopy_iff_homotopic_homEquiv_symm,
      Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, TopCat.hom_comp, ← he]
    exact (ContinuousMap.Homotopic.refl a.hom).comp e.left_inv
  · intro h h' H
    rw [nonempty_homotopy_iff_homotopic_homEquiv_symm,
      Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
      TopCat.hom_comp, TopCat.hom_comp, ← he] at H
    rw [nonempty_homotopy_iff_homotopic_homEquiv_symm]
    have R (k : Y ⟶ TopCat.toSSet.obj T) :=
      (ContinuousMap.Homotopic.refl ((sSetTopAdj.homEquiv Y T).symm k).hom).comp e.right_inv
    exact (R h).symm.trans ((H.comp (.refl e.invFun)).trans (R h'))

/-- Only two singular tests are needed for homotopy equivalence of the realization.
The unit on the source must extend up to homotopy, and precomposition must reflect
homotopy to the unit on the target. -/
theorem exists_toTop_homotopyEquiv_iff_units :
    (∃ e : ContinuousMap.HomotopyEquiv |X| |Y|, e.toFun = (toTop.map f).hom) ↔
    (∃ g : Y ⟶ TopCat.toSSet.obj |X|,
      Nonempty (Homotopy (f ≫ g) (sSetTopAdj.unit.app X))) ∧
    ∀ h : Y ⟶ TopCat.toSSet.obj |Y|,
      Nonempty (Homotopy (f ≫ h) (f ≫ sSetTopAdj.unit.app Y)) →
        Nonempty (Homotopy h (sSetTopAdj.unit.app Y)) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨(singular_homotopy_test f e he).1 _, fun h ↦
      (singular_homotopy_test f e he).2 h _⟩
  rintro ⟨⟨g, ⟨H⟩⟩, h⟩
  let k := (sSetTopAdj.homEquiv Y |X|).symm g
  have E : Nonempty (Homotopy (g ≫ TopCat.toSSet.map (toTop.map f))
      (sSetTopAdj.unit.app Y)) := by
    apply h
    simpa only [Category.assoc, sSetTopAdj.unit_naturality] using
      Nonempty.intro (H.postcomp (TopCat.toSSet.map (toTop.map f)))
  refine ⟨⟨(toTop.map f).hom, k.hom, ?_, ?_⟩, rfl⟩
  · have L := (nonempty_homotopy_iff_homotopic_homEquiv_symm _ _).1 ⟨H⟩
    simpa only [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_symm_unit,
      TopCat.hom_comp, TopCat.hom_id] using L
  · rw [nonempty_homotopy_iff_homotopic_homEquiv_symm,
      Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_symm_unit,
      TopCat.hom_comp, TopCat.hom_id] at E
    exact E

/-- Compute a simplicial homotopy inverse from a homotopy equivalence of realizations and
chosen retractions from singular complexes. For split adjunction units take the singular
complexes of the realizations themselves. -/
noncomputable def homotopyInverseOfSingularRetracts {S T : TopCat.{u}}
    (rX : Retract X (TopCat.toSSet.obj S)) (rY : Retract Y (TopCat.toSSet.obj T))
    (e : ContinuousMap.HomotopyEquiv |X| |Y|) (he : e.toFun = (toTop.map f).hom) :
    Σ g : Y ⟶ X, Homotopy (f ≫ g) (𝟙 X) × Homotopy (g ≫ f) (𝟙 Y) := by
  let d := (singular_homotopy_test f e he).1 rX.i
  let g := d.choose ≫ rX.r
  have H : Homotopy (f ≫ g) (𝟙 X) := by
    have H := d.choose_spec.some.postcomp rX.r
    rw [Category.assoc, rX.retract] at H
    exact H
  refine ⟨g, H, ?_⟩
  have L : Nonempty (Homotopy (g ≫ f ≫ rY.i) rY.i) := by
    apply (singular_homotopy_test f e he).2
    simpa only [Category.assoc, Category.id_comp] using
      Nonempty.intro (H.postcomp (f ≫ rY.i))
  have R := L.some.postcomp rY.r
  simpa only [Category.assoc, rY.retract, Category.comp_id] using R

/-- For an arbitrary simplicial map between singular complexes, the simplicial weak homotopy
equivalence test is exactly homotopy equivalence after realization. -/
theorem isWeakHomotopyEquivalence_singular_iff {S T : TopCat.{u}}
    (p : TopCat.toSSet.obj S ⟶ TopCat.toSSet.obj T) :
    IsWeakHomotopyEquivalence p ↔
      ∃ e : ContinuousMap.HomotopyEquiv |TopCat.toSSet.obj S| |TopCat.toSSet.obj T|,
        e.toFun = (toTop.map p).hom := by
  refine ⟨fun _ ↦ ⟨IsWeakHomotopyEquivalence.toTopHomotopyEquiv p,
    IsWeakHomotopyEquivalence.toTopHomotopyEquiv_toFun p⟩, ?_⟩
  rintro ⟨e, he⟩
  let r (A : TopCat.{u}) : Retract (TopCat.toSSet.obj A)
      (TopCat.toSSet.obj |TopCat.toSSet.obj A|) :=
    ⟨_, _, sSetTopAdj.right_triangle_components A⟩
  obtain ⟨g, H, K⟩ := homotopyInverseOfSingularRetracts p (r S) (r T) e he
  exact .of_homotopy p H K

end SSet
