/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Pullbacks
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join

/-!
# Pullbacks along right fibrations and full slice setups

For a diagram whose shape has an anodyne vertex, a right fibration induces a trivial
fibration on cones. In particular it preserves and reflects pullback squares, and lifts
pullback cones. This gives the full geometric setup on slices of the wide subcategory.
-/

public section

universe u

open CategoryTheory MonoidalCategory Simplicial MorphismProperty

namespace SSet

variable {X Y K : SSet.{u}}

namespace RightFibration

variable (p : X ⟶ Y) [RightFibration p] {v : Δ[0] ⟶ K}

/-- If the shape has an anodyne vertex, postcomposition induces a trivial fibration
on the simplicial sets of cones. -/
lemma rlp_map_slice (hv : anodyneExtensions v) (q : K ⟶ X) :
    (monomorphisms SSet.{u}).rlp (slice.map (𝟙 K) p (Category.id_comp _) :
      slice q ⟶ slice (q ≫ p)) := by
  intro A B i hi
  have : Mono i := hi
  have h := join.rightAnodyneExtensions_map_id i hv
  rw [rightAnodyneExtensions_eq_llp] at h
  exact (slice.forall_hasLiftingProperty_map_id_iff i p).mpr (h p (mem_rightFibrations p)) q

/-- Right fibrations preserve and reflect limits of diagrams with an anodyne vertex. -/
lemma isLimit_map_iff (hv : anodyneExtensions v) (q : K ⟶ X) (c : (slice q) _⦋0⦌) :
    slice.IsLimit (q ≫ p) ((slice.map (𝟙 K) p (Category.id_comp _)).app _ c) ↔
      slice.IsLimit q c := by
  rw [slice.isLimit_iff, slice.isLimit_iff]
  exact isTerminalVertex_iff_of_rlp_monomorphisms (rlp_map_slice p hv q) c

/-- A prescribed limiting cone on the image diagram lifts to a limiting cone. -/
lemma exists_isLimit (hv : anodyneExtensions v) (q : K ⟶ X) {d : (slice (q ≫ p)) _⦋0⦌}
    (hd : slice.IsLimit (q ≫ p) d) :
    ∃ c, (slice.map (𝟙 K) p (Category.id_comp _)).app _ c = d ∧ slice.IsLimit q c := by
  obtain ⟨c, rfl⟩ := app_surjective_of_rlp_monomorphisms (rlp_map_slice p hv q) _ d
  exact ⟨c, rfl, (isLimit_map_iff p hv q c).mp hd⟩

private lemma anodyne_cospan : anodyneExtensions
    (join.inr (∂Δ[1] : SSet.{u}) Δ[0] ≫ square.cospanIso.hom) := by
  rw [cancel_right_of_respectsIso anodyneExtensions]
  exact rightAnodyneExtensions_le_anodyneExtensions _ (join.rightAnodyneExtensions_inr _)

/-- Right fibrations preserve and reflect pullbacks. -/
lemma isPullbackSquare_map_iff (s : Δ[1] ⊗ Δ[1] ⟶ X) :
    IsPullbackSquare (s ≫ p) ↔ IsPullbackSquare s := by
  rw [isPullbackSquare_comp_iff_isLimit, isPullbackSquare_iff s]
  exact isLimit_map_iff p anodyne_cospan _ _

include p

/-- A right fibration over a full geometric setup has a full geometric setup
on its total space. -/
theorem isGeometricSetup (h : Y.IsGeometricSetup Set.univ) : X.IsGeometricSetup Set.univ := by
  apply isGeometricSetup_univ_iff.mpr
  intro q
  obtain ⟨s, hs, H⟩ := isGeometricSetup_univ_iff.mp h (q ≫ p)
  obtain ⟨_, _, hc⟩ := exists_isLimit p anodyne_cospan q ((isPullbackSquare_iff_isLimit hs).mp H)
  exact exists_isPullbackSquare_of_isLimit hc

/-- A right fibration is a morphism between the full setups. -/
lemma isGeometricSetupHom : IsGeometricSetupHom Set.univ Set.univ p :=
  (isGeometricSetupHom_univ_iff _).mpr fun s ↦ (isPullbackSquare_map_iff p s).mpr

end RightFibration

namespace IsGeometricSetup

variable [Quasicategory X] {E : Set (X _⦋1⦌)} (hE : IsGeometricSetup X E)
  (q : K ⟶ (wideSubcategory X E : SSet))

include hE

/-- The slice of the wide category over any diagram, in particular over any object,
is a full geometric setup. -/
theorem slice : IsGeometricSetup (SSet.slice q) Set.univ := by
  have := hE.quasicategory_wideSubcategory
  exact RightFibration.isGeometricSetup (slice.π q) hE.isGeometricSetup_wideSubcategory

/-- The forgetful map from this slice into the original setup preserves admissible
edges and pullback squares. -/
lemma isGeometricSetupHom_slice_π :
    IsGeometricSetupHom Set.univ E (slice.π q ≫ (wideSubcategory X E).ι) := by
  have := hE.quasicategory_wideSubcategory
  exact (RightFibration.isGeometricSetupHom _).comp hE.isGeometricSetupHom_ι

end IsGeometricSetup

end SSet
