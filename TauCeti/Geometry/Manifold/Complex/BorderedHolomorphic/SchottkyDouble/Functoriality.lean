/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.SchottkyDouble.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.MaximalAtlas

/-!
# Biholomorphisms of Schottky doubles

A bordered holomorphic structomorphism takes the original boundary onto the boundary and
induces a biholomorphism of the Schottky doubles. Its chart reading is the Schwarz double of
the original bordered chart reading. The induced map acts on both sheets by the given map,
commutes with their swaps, and preserves identities and composition.
-/

public noncomputable section

open Set OpenPartialHomeomorph
open scoped Manifold ContDiff ComplexConjugate

namespace TauCeti.SchottkyDouble

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ClosedUpperHalfPlane M] [ChartedSpace ClosedUpperHalfPlane N]
  [HasGroupoid M borderedHolomorphicGroupoid] [HasGroupoid N borderedHolomorphicGroupoid]

local notation "S" X => (borderedInterior X : Set X)ᶜ
local notation "G" => borderedHolomorphicGroupoid
local notation "H" => ClosedUpperHalfPlane
local notation "D" X => SchottkyDouble X
local notation "Iℂ" => 𝓘(ℂ)

variable (f : Structomorph G M N)

/-- A bordered biholomorphism takes the original seam onto the original seam. -/
theorem image_compl_borderedInterior : f.toHomeomorph '' (S M) = (S N) := by
  have hM : (borderedInterior M : Set M) = closedUpperHalfPlaneModel.interior M :=
    Set.ext fun _ ↦ mem_borderedInterior
  have hN : (borderedInterior N : Set N) = closedUpperHalfPlaneModel.interior N :=
    Set.ext fun _ ↦ mem_borderedInterior
  rw [hM, hN, closedUpperHalfPlaneModel.compl_interior, closedUpperHalfPlaneModel.compl_interior]
  let e := f.toDiffeomorph (borderedHolomorphicGroupoid_le_contDiffGroupoid.trans
    (contDiffGroupoid_le (show 1 ≤ ∞ by simp)))
  simpa only [e, Structomorph.coe_toDiffeomorph] using e.image_boundary one_ne_zero

/-- The homeomorphism of the actual Schottky doubles induced by a bordered biholomorphism. -/
abbrev congrHomeomorph : (D M) ≃ₜ (D N) :=
  DoubleAlong.congr f.toHomeomorph (image_compl_borderedInterior f)

private theorem congr_trans_doubleChart_eqOnSource
    {c : OpenPartialHomeomorph N H}
    (hc : c ∈ IsManifold.maximalAtlas closedUpperHalfPlaneModel 1 N)
    (hfc : f.toHomeomorph.toOpenPartialHomeomorph ≫ₕ c ∈
      IsManifold.maximalAtlas closedUpperHalfPlaneModel 1 M) :
    (congrHomeomorph f).toOpenPartialHomeomorph ≫ₕ doubleChart c hc ≈
      doubleChart (f.toHomeomorph.toOpenPartialHomeomorph ≫ₕ c) hfc := by
  refine (OpenPartialHomeomorph.eqOnSource_iff _ _).2 ⟨?_, fun w hw ↦ ?_⟩
  · ext w
    simp [congrHomeomorph]
  · induction w using DoubleAlong.induction_on with
    | hl x => simp [congrHomeomorph]
    | hr x =>
      have hx : f.toHomeomorph x ∈ c.source := by simpa [congrHomeomorph] using hw
      simp only [OpenPartialHomeomorph.coe_toPartialEquiv]
      rw [OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
        DoubleAlong.congr_inr, doubleChart_inr hc hx, doubleChart_inr hfc (by simpa using hx)]
      rfl

/-- The change between doubled charts of an induced homeomorphism is the Schwarz double of
the original bordered chart reading. -/
theorem congrHomeomorph_eqOnSource_schwarzDouble
    {c : OpenPartialHomeomorph M H} {c' : OpenPartialHomeomorph N H}
    (hc : c ∈ atlas H M) (hc' : c' ∈ atlas H N) :
    let t := c.symm ≫ₕ f.toHomeomorph.toOpenPartialHomeomorph ≫ₕ c'
    let h := ClosedUpperHalfPlane.preservesRealAxis_of_mem_borderedHolomorphicGroupoid
      (f.mem_groupoid c c' hc hc')
    (doubleChart c (IsManifold.subset_maximalAtlas hc)).symm ≫ₕ
      (congrHomeomorph f).toOpenPartialHomeomorph ≫ₕ
      doubleChart c' (IsManifold.subset_maximalAtlas hc') ≈
      ClosedUpperHalfPlane.schwarzDouble t h := by
  let fc' := f.toHomeomorph.toOpenPartialHomeomorph ≫ₕ c'
  have hfc' : fc' ∈ IsManifold.maximalAtlas closedUpperHalfPlaneModel 1 M :=
    borderedHolomorphicGroupoid_maximalAtlas_subset ENat.LEInfty.out
      (f.trans_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ hc'))
  exact Setoid.trans
    (EqOnSource.trans' (_root_.refl _) (congr_trans_doubleChart_eqOnSource f
      (IsManifold.subset_maximalAtlas hc') hfc'))
    (doubleChart_symm_trans_eqOnSource _ hfc' _)

/-- A bordered biholomorphism extends to a biholomorphism of the actual Schottky doubles. -/
def congrStructomorph : Structomorph (contDiffGroupoid ω Iℂ) (D M) (D N) where
  toHomeomorph := congrHomeomorph f
  mem_groupoid := by
    intro e e' he he'
    obtain ⟨c, hc, rfl⟩ := (mem_atlas_iff.1 he)
    obtain ⟨c', hc', rfl⟩ := (mem_atlas_iff.1 he')
    have hm := f.mem_groupoid c c' hc hc'
    have h := ClosedUpperHalfPlane.preservesRealAxis_of_mem_borderedHolomorphicGroupoid hm
    exact (contDiffGroupoid ω Iℂ).mem_of_eqOnSource
      (ClosedUpperHalfPlane.schwarzDouble_mem_contDiffGroupoid h hm)
      (congrHomeomorph_eqOnSource_schwarzDouble f hc hc')

/-- The analytic diffeomorphism of doubles induced by a bordered biholomorphism. -/
def congrDiffeomorph : (D M) ≃ₘ^ω⟮Iℂ, Iℂ⟯ (D N) :=
  (congrStructomorph f).toDiffeomorph le_rfl

/-- The doubled analytic diffeomorphism has the underlying homeomorphism of quotient doubles. -/
@[simp]
theorem coe_congrDiffeomorph : ⇑(congrDiffeomorph f) = congrHomeomorph f := by
  rw [congrDiffeomorph, Structomorph.coe_toDiffeomorph, congrStructomorph]

/-- The doubled biholomorphism acts as the original map on the first sheet. -/
@[simp]
theorem congrDiffeomorph_inl (x : M) :
    congrDiffeomorph f (DoubleAlong.inl (S M) x) = DoubleAlong.inl (S N) (f.toHomeomorph x) := by
  rw [coe_congrDiffeomorph, DoubleAlong.congr_inl]

/-- The doubled biholomorphism acts as the original map on the second sheet. -/
@[simp]
theorem congrDiffeomorph_inr (x : M) :
    congrDiffeomorph f (DoubleAlong.inr (S M) x) = DoubleAlong.inr (S N) (f.toHomeomorph x) := by
  rw [coe_congrDiffeomorph, DoubleAlong.congr_inr]

/-- The doubled biholomorphism intertwines the antiholomorphic sheet involutions. -/
@[simp]
theorem congrDiffeomorph_swap (z : D M) :
    congrDiffeomorph f (DoubleAlong.swap (S M) z) =
      DoubleAlong.swap (S N) (congrDiffeomorph f z) := by
  rw [coe_congrDiffeomorph, DoubleAlong.congr_swap]

/-- The doubled biholomorphism sends the fixed point set of the original swap onto that of
the target swap. -/
theorem image_congrDiffeomorph_fixed :
    congrDiffeomorph f '' {z : D M | DoubleAlong.swap (S M) z = z} =
      {z : D N | DoubleAlong.swap (S N) z = z} := by
  rw [coe_congrDiffeomorph]
  exact DoubleAlong.image_congr_fixed f.toHomeomorph (image_compl_borderedInterior f)

/-- Doubling the identity on the bordered surface gives the identity on its double. -/
@[simp]
theorem congrDiffeomorph_refl :
    congrDiffeomorph (Structomorph.refl M : Structomorph G M M) = Diffeomorph.refl Iℂ (D M) ω := by
  ext z : 1
  induction z using DoubleAlong.induction_on <;> simp <;> rfl

variable {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [HasGroupoid P G]

/-- Doubling preserves composition of bordered biholomorphisms. -/
@[simp]
theorem congrDiffeomorph_trans (g : Structomorph G N P) :
    congrDiffeomorph (f.trans g) = (congrDiffeomorph f).trans (congrDiffeomorph g) := by
  ext z : 1
  induction z using DoubleAlong.induction_on <;> simp <;> rfl

end TauCeti.SchottkyDouble
