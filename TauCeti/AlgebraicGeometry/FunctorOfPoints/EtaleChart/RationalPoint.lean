/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart.PointMap
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart.Prod
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.OffPoints

/-!
# Étale charts near a rational point

Let `F` be a presheaf on the affine site of a commutative ring `k`, and let `c` be an étale chart
of `F`. This file restricts `c` to a basic open of its algebra on which the coordinates, shifted by
constants, cut out a given rational point. These are the charts on which the class of a rational
point is computed.

## Main results

* `TauCeti.FunctorOfPoints.EtaleChart.exists_cutsOutLocus_comesFromPoints`: a rational point `z` of
  the locus of `c` has a chart `c'` inside `c` with coordinates `xᵢ` and constants `aᵢ ∈ k` such
  that the functions `xᵢ - aᵢ` cut out `z` on `c'`.
* `TauCeti.FunctorOfPoints.EtaleChart.preimage_offPoints_le`: functions cutting out `z ∈ s` on a
  chart are unimodular on the part of the chart off `s`.
-/

public section

open CategoryTheory Opposite TensorProduct

universe u

namespace TauCeti.FunctorOfPoints.EtaleChart

open _root_.CommAlgCat

variable {k : Type u} [CommRing k] {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
  (c : EtaleChart F d)

/-- Near a rational point `z` of its locus, a chart `c` restricts to a chart `c'` through `z` on
which `z` is cut out by the coordinates shifted by constants. -/
theorem exists_cutsOutLocus_comesFromPoints {z : F.obj (op (op (of k k)))}
    (hz : z ∈ c.locus.obj (op (op (of k k)))) :
    ∃ c' : EtaleChart F d, c'.locus ≤ c.locus ∧ z ∈ c'.locus.obj (op (op (of k k))) ∧
      ∃ a : Fin d → k, (opOp _ ⋙ F).CutsOutLocus (ComesFromPoints {z}) c'.pt
        fun i ↦ c'.coord i - algebraMap k c'.R (a i) := by
  obtain ⟨ζ, hζ⟩ := c.mem_locus_obj_iff.1 hz
  obtain ⟨e, he⟩ := c.exists_map_tensorInl_pt_eq_iff
  -- `ρ` restricts functions on `c × c` to the slice `c × {z}`
  let κ : c.R ⟶ c.R := ζ ≫ ofHom (Algebra.ofId k c.R)
  let ρ : CommAlgCat.of k (c.R ⊗[k] c.R) ⟶ c.R :=
    ofHom (Algebra.TensorProduct.lift (AlgHom.id k c.R) κ.hom fun _ _ ↦ .all _ _)
  have hl : tensorInl c c ≫ ρ = 𝟙 _ := by
    ext; simp [ρ]
  have hr : tensorInr c c ≫ ρ = κ := by
    ext; simp [ρ]
  -- a point `φ` of `c` is the constant point `z` if and only if `(φ, z)` lies on the diagonal
  have key {C : CommAlgCat.{u} k} (φ : c.R ⟶ C) : constPt z C = F.map φ.op.op c.pt ↔
      IsUnit (φ (ρ e)) ∧ ∀ i, φ (c.coord i - algebraMap k c.R (ζ (c.coord i))) = 0 := by
    have h := he (ρ ≫ φ)
    rw [← Category.assoc, ← Category.assoc, hl, hr, Category.id_comp] at h
    have hz' : F.map (κ ≫ φ).op.op c.pt = constPt z C := by
      rw [← map_constPt z φ, constPt_def, ← hζ]
      simp only [κ, op_comp, Functor.map_comp_apply]
    rw [hz', eq_comm] at h
    refine h.trans (and_congr (by simp) (forall_congr' fun i ↦ ?_))
    simp [ρ, κ, Algebra.ofId_apply]
  refine ⟨c.away (ρ e) _ (c.etale_aeval_away _), c.locus_away_le _ _ _,
    (c.mem_locus_away_obj_iff _ _ _).2 ⟨ζ, ((key ζ).1 (by rw [constPt_self, hζ])).1, hζ⟩,
    fun i ↦ ζ (c.coord i), ?_⟩
  let l := principalLocalizationMap c.R (ρ e)
  refine Functor.cutsOutLocus_iff.2 fun C (α : of k (Localization.Away (ρ e)) ⟶ C) ↦ ?_
  have hα : (opOp _ ⋙ F).map α (c.away (ρ e) _ (c.etale_aeval_away _)).pt =
      F.map (l ≫ α).op.op c.pt := by
    rw [op_comp, op_comp, Functor.map_comp_apply]
    exact congrArg (F.map α.op.op) (c.away_pt _ _ _)
  have hz' : ComesFromPoints {z} C (F.map (l ≫ α).op.op c.pt) ↔
      ∀ i, (l ≫ α) (c.coord i - algebraMap k c.R (ζ (c.coord i))) = 0 :=
    comesFromPoints_singleton_iff.trans
      ((key _).trans (and_iff_right (isUnit_principalLocalizationMap_comp_apply _ α)))
  refine Iff.trans (forall_congr' fun i ↦ iff_of_eq (congrArg (· = 0) ?_))
    (hz'.symm.trans (iff_of_eq (congrArg (ComesFromPoints {z} C) hα.symm)))
  have hl' : l (c.coord i - algebraMap k c.R (ζ (c.coord i))) =
      algebraMap c.R (Localization.Away (ρ e)) (c.coord i) -
        algebraMap k (Localization.Away (ρ e)) (ζ (c.coord i)) := by
    rw [principalLocalizationMap_apply, map_sub, ← IsScalarTower.algebraMap_apply]
  exact ((CommAlgCat.comp_apply l α _).trans (congrArg α hl')).symm

/-- If functions `g` cut out the rational point `z` on the chart `c`, and `z ∈ s`, then `g` is
unimodular on the part of `c` off `s`. -/
lemma preimage_offPoints_le {s : Set (F.obj (op (op (of k k))))} {z : F.obj (op (op (of k k)))}
    {g : Fin d → c.R} (hz : z ∈ s)
    (hg : (opOp _ ⋙ F).CutsOutLocus (ComesFromPoints {z}) c.pt g) :
    ((offPoints s).whiskerLeft (opOp _)).preimage c.pointMap ≤
      (CommAlgCat.unimodular.{u, 0, u} k (Fin d)).preimage (uliftCoyonedaEquiv.{0} (X := op c.R)
        (F := opOp _ ⋙ affineSpaceFunctor k (Fin d)).symm g) := by
  rw [← hg.preimage_fieldLocus_not, ← whiskerLeft_offPoints, pointMap_def]
  exact Subfunctor.preimage_mono _
    (Subfunctor.whiskerLeft_mono _ (offPoints_anti (Set.singleton_subset_iff.2 hz))) _

end TauCeti.FunctorOfPoints.EtaleChart
