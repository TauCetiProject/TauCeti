/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.Column
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.SubmoduleFiltration

/-!
# The associated graded of the filtered complex of smooth forms

The column filtration on the complex de Rham complex has graded piece in column `p`
the Dolbeault complex of holomorphic degree `p`, placed in total degrees `p + q`.
The identification `TauCeti.Frolicher.gradedEquiv` is projection to type `(p,q)`.
It intertwines the quotient differential and `delBar` without a shift sign.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open Submodule Module

namespace TauCeti.Frolicher

open SmoothAlmostComplexStructure

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "J" => ofComplexManifold E M
local notation "A" => SmoothForm 𝓘(ℝ, E) M ℂ
local notation "K" => complexDeRhamComplex 𝓘(ℝ, E) M

/-- Coordinates on the total complex in degree `k`, in terms of smooth forms. -/
abbrev formEquiv (k : ℕ) : (K).X k ≃ₗ[ℂ] A k :=
  (complexDeRhamComplexXIso 𝓘(ℝ, E) (M := M) k).toLinearEquiv

local notation "e" => formEquiv E M

/-- In form coordinates the total differential is the exterior derivative. -/
theorem formEquiv_d {k : ℕ} (x : (K).X k) :
    e (k + 1) (((K).d k (k + 1)).hom x) = mextDerivₗ 𝓘(ℝ, E) k (e k x) := by
  change e (k + 1) (((K).d k (k + 1)) x) = _
  rw [complexDeRhamComplex_d_apply]
  exact (e (k + 1)).apply_symm_apply _

/-- The decreasing filtration by holomorphic degree on the complex de Rham complex. -/
def filtration : CochainComplex.SubmoduleFiltration K where
  F s n := (column E M s n).comap (e n).toLinearMap
  antitone n _ _ h := Submodule.comap_mono (antitone_column E M n h)
  d_mem s n x hx := by
    change e (n + 1) (((K).d n (n + 1)).hom x) ∈ column E M s (n + 1)
    rw [formEquiv_d]
    exact mextDerivₗ_mem_column (x := e n x) hx

local notation "𝓕" => filtration E M

/-- Membership in the filtered complex in form coordinates. -/
theorem mem_filtration_iff {k : ℕ} {s : ℤ} {x : (K).X k} :
    x ∈ (𝓕).F s k ↔ e k x ∈ column E M s k :=
  Iff.rfl

/-- The filtration is exhaustive from column zero downwards. -/
theorem filtration_eq_top {s : ℤ} (hs : s ≤ 0) (k : ℕ) : (𝓕).F s k = ⊤ := by
  apply top_unique
  intro x _
  rw [mem_filtration_iff, column_eq_top E M hs]
  exact mem_top

/-- The filtration vanishes in a degree in which the corresponding column is zero. -/
theorem filtration_eq_bot {s : ℤ} {k : ℕ} (h : column E M s k = ⊥) : (𝓕).F s k = ⊥ := by
  apply bot_unique
  intro x hx
  rw [mem_filtration_iff, h, mem_bot] at hx
  rw [mem_bot]
  exact (e k).map_eq_zero_iff.mp hx

variable (p q : ℕ)

/-- Projection of a cochain to its leading type in column `p`. -/
def component : (K).X (p + q) →ₗ[ℂ] (J).typeForms (F := ℂ) p q :=
  (((J).typeProjection (F := ℂ) p q).comp (e (p + q)).toLinearMap).codRestrict _ fun x ↦
    ((J).mem_typeForms _ _ _).mpr ((J).isOfType_typeProjection rfl (e (p + q) x))

/-- The underlying smooth form of the projection. -/
theorem component_val (x : (K).X (p + q)) :
    (component E M p q x).val = (J).typeProjection p q (e (p + q) x) :=
  (rfl)

/-- At the next step the leading component vanishes, and conversely. -/
theorem mem_filtration_succ_iff {x : (K).X (p + q)} (hx : x ∈ (𝓕).F p (p + q)) :
    x ∈ (𝓕).F (p + 1) (p + q) ↔ component E M p q x = 0 := by
  rw [mem_filtration_iff, Subtype.ext_iff, component_val]
  exact mem_column_succ_iff ((mem_filtration_iff E M).mp hx)

/-- Projection intertwines the total and vertical differentials on the column. -/
theorem component_d {x : (K).X (p + q)} (hx : x ∈ (𝓕).F p (p + q)) :
    (component E M p (q + 1) (((K).d _ _).hom x)).val =
      (J).delBar (component E M p q x).val := by
  rw [component_val, component_val]
  exact (congrArg ((J).typeProjection p (q + 1)) (formEquiv_d E M x)).trans
    (typeProjection_mextDerivₗ_of_mem_column ((mem_filtration_iff E M).mp hx) q)

/-- Every pure form occurs as the leading component of a form in the column filtration. -/
theorem component_surjective :
    Function.Surjective ((component E M p q).comp ((𝓕).F p (p + q)).subtype) := by
  intro x
  have hx := ((J).mem_typeForms _ _ _).mp x.property
  refine ⟨⟨(e _).symm x.val, ?_⟩, ?_⟩
  · rw [mem_filtration_iff, LinearEquiv.apply_symm_apply]
    exact mem_column_of_isOfType hx
  · apply Subtype.ext
    rw [LinearMap.comp_apply, Submodule.coe_subtype, component_val]
    exact (congrArg ((J).typeProjection p q) ((e _).apply_symm_apply x.val)).trans
      hx.typeProjection_self

/-- The graded piece of the column filtration in total degree `p + q` is the space of
smooth forms of type `(p,q)`. -/
def gradedEquiv :
    (𝓕).QuotientX p (p + 1) (p + q) ≃ₗ[ℂ] (J).typeForms (F := ℂ) p q :=
  (Submodule.quotEquivOfEq _ _ (by
    ext x
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype]
    exact mem_filtration_succ_iff E M p q x.property)).trans
    (((component E M p q).comp ((𝓕).F p (p + q)).subtype).quotKerEquivOfSurjective
      (component_surjective E M p q))

/-- The graded identification sends a class to its leading component. -/
theorem gradedEquiv_mk (x : (𝓕).F p (p + q)) :
    gradedEquiv E M p q (Submodule.Quotient.mk x) = component E M p q x.val :=
  (rfl)

/-- On the graded quotient, the differential is the Dolbeault differential. -/
theorem gradedEquiv_quotientD (x : (𝓕).QuotientX p (p + 1) (p + q)) :
    gradedEquiv E M p (q + 1) ((𝓕).quotientD p (p + 1) (p + q) x) =
      (J).delBarType p q (gradedEquiv E M p q x) := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  apply Subtype.ext
  rw [Submodule.mkQ_apply, CochainComplex.SubmoduleFiltration.quotientD_mk,
    gradedEquiv_mk E M p q, coe_delBarType]
  rw [gradedEquiv_mk E M p (q + 1), CochainComplex.SubmoduleFiltration.coe_restrictD_apply]
  exact component_d E M p q y.property

end TauCeti.Frolicher
