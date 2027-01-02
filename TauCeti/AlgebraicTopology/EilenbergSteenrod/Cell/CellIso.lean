/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergSteenrod.Cell.GradedSuspension
public import TauCeti.AlgebraicTopology.EilenbergSteenrod.Cell.DiskComparison

/-!
# Comparing extraordinary homology on a single relative cell

The map on the relative group of the standard n-cell in integer degree k
is conjugate to the coefficient map in degree k − n. This includes the
zero-cell, all negative degrees and pretheories without additivity.
-/

public noncomputable section

open CategoryTheory Limits TauCeti Metric Set

universe u

namespace TopPair.HomologyPretheory

variable {C : Type*} [Category* C] [Abelian C]
  (H K : HomologyPretheory.{u} C (ComplexShape.down ℤ))
  [H.HasPairSequence] [H.IsHomotopyInvariant] [H.HasExcisionIso]
  [K.HasPairSequence] [K.IsHomotopyInvariant] [K.HasExcisionIso]

/-- In every integer degree, the two relative cell groups admit coefficient
coordinates intertwining all morphisms between the two pretheories. -/
theorem exists_diskCoefficientIso (n : ℕ) (k : ℤ) :
    ∃ (e : (H.Hₚ k).obj (diskBoundaryPair.{u} n) ≅
        (H.H (k - n)).obj (TopCat.of PUnit.{u + 1}))
      (e' : (K.Hₚ k).obj (diskBoundaryPair.{u} n) ≅
        (K.H (k - n)).obj (TopCat.of PUnit.{u + 1})),
      ∀ f : H ⟶ K, e.hom ≫ (f.hom (k - n)).app _ = (f.homₚ k).app _ ≫ e'.hom := by
  let E := EuclideanSpace ℝ (ULift.{u} (Fin n))
  let s : ℕ → ℤ := fun i ↦ k - n + i
  have hs : ∀ i < n, (ComplexShape.down ℤ).Rel (s (i + 1)) (s i) :=
    fun i _ ↦ ComplexShape.down_mk _ _ (by simp [s, add_assoc])
  have he := H.exists_punctureIso K s hs (E := E) (by simp [E])
  rw [show s n = k by simp [s], show s 0 = k - n by simp [s]] at he
  obtain ⟨a, b, hab⟩ := he
  let d : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift
  let p : ofSubset ({diskCenter n}ᶜ : Set (TopCat.disk.{u} n)) ≅
      interPair (X := TopCat.of E) (closedBall 0 1) {0}ᶜ :=
    ofSubsetIso d.closedBallHomeomorphDisk.symm fun x ↦ by
      change x ≠ diskCenter n ↔ (d.closedBallHomeomorphDisk.symm x : E) ≠ 0
      erw [LinearIsometryEquiv.coe_closedBallHomeomorphDisk_symm_apply, d.symm.map_ne_zero_iff]
      exact not_congr ⟨fun h ↦ h.symm ▸ coe_diskCenter_down n,
        fun h ↦ ULift.ext (Subtype.ext (h.trans (coe_diskCenter_down n).symm))⟩
  let j := excisionMap (X := TopCat.of E) (closedBall 0 1) {0}ᶜ
  have : IsExcisive j := by
    refine (isExcisive_excisionMap_iff _ _).mpr ?_
    rw [isOpen_compl_singleton.interior_eq, closure_compl]
    apply compl_subset_compl.mpr
    exact singleton_subset_iff.mpr
      ((interior_maximal ball_subset_closedBall isOpen_ball) (mem_ball_self one_pos))
  have := H.isIso_Hₚ_map_diskBoundaryPairToComplDiskCenter n k
  have := K.isIso_Hₚ_map_diskBoundaryPairToComplDiskCenter n k
  let l := diskBoundaryPairToComplDiskCenter.{u} n
  refine ⟨asIso ((H.Hₚ k).map l) ≪≫ (H.Hₚ k).mapIso p ≪≫ asIso ((H.Hₚ k).map j) ≪≫ a,
    asIso ((K.Hₚ k).map l) ≪≫ (K.Hₚ k).mapIso p ≪≫ asIso ((K.Hₚ k).map j) ≪≫ b, fun f ↦ ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc]
  rw [hab f, (f.homₚ k).naturality_assoc, (f.homₚ k).naturality_assoc,
    (f.homₚ k).naturality_assoc]

variable {H K}

/-- The coefficient comparison on a single cell, in all dimensions and degrees.
Only one coefficient isomorphism is needed for each dimension and degree. -/
theorem Hom.isIso_diskBoundaryPair_iff_point (f : H ⟶ K) (n : ℕ) (k : ℤ) :
    IsIso ((f.homₚ k).app (diskBoundaryPair.{u} n)) ↔
      IsIso ((f.hom (k - n)).app (TopCat.of PUnit.{u + 1})) := by
  obtain ⟨a, b, hab⟩ := H.exists_diskCoefficientIso K n k
  rw [← isIso_comp_right_iff _ b.hom, ← hab f, isIso_comp_left_iff]

end TopPair.HomologyPretheory
end
