/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.Filtration
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle

/-!
# The first Frölicher page

Projection of an almost cycle in column `p` to its type `(p,q)` gives a Dolbeault cocycle.
The kernel on Dolbeault classes is exactly the denominator of the first page. We use
the representative description of the pages of a filtered cochain complex, so that
the identification computes on individual forms, also when `q = 0`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, IV, (11.4).
* Earlier Lean calculations by raphaelreinauer for Theorem C(ii), project `TheoremCii`,
  modules `Hodge` and `Dolbeault`. The projection and first-page computations adapt
  `TheoremCii.proj_exterior` and `TheoremCii.firstPage_apply` to almost cycles.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open Submodule Module

namespace TauCeti.Frolicher

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "K" => complexDeRhamComplex 𝓘(ℝ, E) M
local notation "𝓕" => filtration E M

variable (p q : ℕ)

/-- The first almost-cycle condition on a cochain in column `p` is precisely that
its leading component be `delBar`-closed. -/
theorem mem_almostCycles_one_iff {x : (K).X (p + q)} :
    x ∈ (𝓕).almostCycles 1 p (p + q) ↔
      x ∈ (𝓕).F p (p + q) ∧ component E M p q x ∈ Dolbeault.closedForms E M ℂ p q := by
  rw [CochainComplex.SubmoduleFiltration.mem_almostCycles_iff]
  apply and_congr_right
  intro hx
  rw [Dolbeault.mem_closedForms, ← component_d E M p q hx]
  exact (mem_filtration_succ_iff E M p (q + 1) ((𝓕).d_mem _ _ hx)).trans
    (Subtype.ext_iff.trans Iff.rfl)

/-- A boundary in a column projects to a Dolbeault boundary. In antiholomorphic degree
zero the preceding filtered term vanishes. -/
theorem component_mem_exactForms {x : (K).X (p + q)}
    (hx : x ∈ (𝓕).almostBoundaries 0 p (p + q)) :
    component E M p q x ∈ Dolbeault.exactForms E M ℂ p q := by
  cases q with
  | zero =>
    rw [Dolbeault.exactForms_zero, mem_bot]
    cases p with
    | zero =>
      rw [CochainComplex.SubmoduleFiltration.almostBoundaries_zero, mem_bot] at hx
      rw [hx, map_zero]
    | succ p =>
      obtain ⟨y, hy, rfl⟩ := ((𝓕).mem_almostBoundaries_succ_iff).mp hx
      rw [(𝓕).almostCycles_eq_F_of_nonpos le_rfl, filtration_eq_bot E M
        (column_eq_bot_of_degree_lt E M (by omega)), mem_bot] at hy
      rw [hy, map_zero, map_zero]
  | succ q =>
    obtain ⟨y, hy, rfl⟩ := ((𝓕).mem_almostBoundaries_succ_iff).mp hx
    rw [(𝓕).almostCycles_eq_F_of_nonpos le_rfl, sub_zero] at hy
    exact (Dolbeault.mem_exactForms_succ _ _ _).mpr
      ⟨component E M p q y, (component_d E M p q hy).symm⟩

private theorem lift_exact {x : (K).X (p + q)}
    (hx : component E M p q x ∈ Dolbeault.exactForms E M ℂ p q) :
    ∃ b ∈ (𝓕).almostBoundaries 0 p (p + q), component E M p q b = component E M p q x := by
  cases q with
  | zero =>
    rw [Dolbeault.exactForms_zero, mem_bot] at hx
    exact ⟨0, zero_mem _, (map_zero _).trans hx.symm⟩
  | succ q =>
    obtain ⟨z, hz⟩ := (Dolbeault.mem_exactForms_succ _ _ _).mp hx
    obtain ⟨y, hy⟩ := component_surjective E M p q z
    rw [LinearMap.comp_apply, Submodule.coe_subtype] at hy
    refine ⟨((K).d _ _).hom y.val, (𝓕).d_mem_almostBoundaries (add_zero (p : ℤ)) ?_, ?_⟩
    · rw [(𝓕).almostCycles_eq_F_of_nonpos le_rfl]
      exact y.property
    · apply Subtype.ext
      rw [component_d E M p q y.property, hy, hz]

/-- A form in the column projects to an exact form precisely when it is a sum of a form
one column deeper and the differential of a form in the same column. -/
theorem component_mem_exactForms_iff {x : (K).X (p + q)} (hx : x ∈ (𝓕).F p (p + q)) :
    component E M p q x ∈ Dolbeault.exactForms E M ℂ p q ↔
      x ∈ (𝓕).F (p + 1) (p + q) ⊔ (𝓕).almostBoundaries 0 p (p + q) := by
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := lift_exact E M p q h
    refine mem_sup.mpr ⟨x - b, ?_, b, hb, sub_add_cancel _ _⟩
    rw [mem_filtration_succ_iff E M p q
      (sub_mem hx ((𝓕).mem_F_of_mem_almostBoundaries hb)), map_sub, he, sub_self]
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp h
    have ha' := (mem_filtration_succ_iff E M p q
      ((𝓕).antitone _ (by omega : (p : ℤ) ≤ p + 1) ha)).mp ha
    rw [map_add, ha', zero_add]
    exact component_mem_exactForms E M p q hb

/-- Send a first almost cycle to its leading Dolbeault cocycle. -/
def leadingCycle :
    (𝓕).almostCycles 1 p (p + q) →ₗ[ℂ] Dolbeault.closedForms E M ℂ p q :=
  ((component E M p q).comp ((𝓕).almostCycles 1 p (p + q)).subtype).codRestrict _
    fun x ↦ ((mem_almostCycles_one_iff E M p q).mp x.property).2

/-- A Dolbeault cocycle can be lifted to a first almost cycle. -/
theorem leadingCycle_surjective : Function.Surjective (leadingCycle E M p q) := by
  intro z
  obtain ⟨x, hx⟩ := component_surjective E M p q z.val
  rw [LinearMap.comp_apply, Submodule.coe_subtype] at hx
  exact ⟨⟨x.val, (mem_almostCycles_one_iff E M p q).mpr
    ⟨x.property, hx.symm ▸ z.property⟩⟩, Subtype.ext hx⟩

private def leadingClass :=
  (dolbeaultCohomology.mk p q).comp (leadingCycle E M p q)

private theorem leadingClass_eq_zero_iff (x : (𝓕).almostCycles 1 p (p + q)) :
    leadingClass E M p q x = 0 ↔
      x.val ∈ (𝓕).almostCycles (1 - 1) (p + 1) (p + q) ⊔
        (𝓕).almostBoundaries (1 - 1) p (p + q) := by
  rw [leadingClass, LinearMap.comp_apply, dolbeaultCohomology.mk_eq_zero_iff, sub_self,
    (𝓕).almostCycles_eq_F_of_nonpos le_rfl]
  exact component_mem_exactForms_iff E M p q ((𝓕).mem_F_of_mem_almostCycles x.property)

/-- The first page in bidegree `(p,q)` is Dolbeault cohomology. Indices of `page` are
page number, filtration degree and total degree, respectively. -/
def firstPageEquiv :
    (𝓕).page 1 p (p + q) ≃ₗ[ℂ] dolbeaultCohomology E M ℂ p q :=
  (Submodule.quotEquivOfEq _ _ (by
    ext x
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker,
      leadingClass_eq_zero_iff])).trans
    ((leadingClass E M p q).quotKerEquivOfSurjective
      ((dolbeaultCohomology.mk_surjective p q).comp (leadingCycle_surjective E M p q)))

/-- On representatives, the page identification takes the class of the leading type. -/
@[simp] theorem firstPageEquiv_mk (x : (𝓕).almostCycles 1 p (p + q)) :
    firstPageEquiv E M p q (Submodule.Quotient.mk x) =
      dolbeaultCohomology.mk p q (leadingCycle E M p q x) := by
  -- The surjectivity witness uses the function composition underlying `leadingClass`.
  erw [firstPageEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, leadingClass, LinearMap.comp_apply]

/-- The type form underlying the leading cocycle. -/
@[simp] theorem leadingCycle_val (x : (𝓕).almostCycles 1 p (p + q)) :
    (leadingCycle E M p q x).val = component E M p q x.val :=
  (rfl)

open SmoothAlmostComplexStructure complexDeRhamComplex

local notation "J" => ofComplexManifold E M
local notation "A" => SmoothForm 𝓘(ℝ, E) M ℂ
local notation "e" => complexDeRhamComplex.formEquiv 𝓘(ℝ, E) (M := M)

/-- First-page identification with specified filtration and total degrees. -/
def firstPageEquivOfEq {s : ℤ} {k : ℕ} (hs : s = p) (hk : k = p + q) :
    (𝓕).page 1 s k ≃ₗ[ℂ] dolbeaultCohomology E M ℂ p q := by
  subst s k
  exact firstPageEquiv E M p q

/-- No transport is needed when both indices are given by reflexivity. -/
@[simp] theorem firstPageEquivOfEq_rfl :
    firstPageEquivOfEq E M p q rfl rfl = firstPageEquiv E M p q :=
  (rfl)

/-- On a pure representative the first-page identification is the Dolbeault class map. -/
theorem firstPageEquivOfEq_mk {s : ℤ} {k : ℕ} (hs : s = p) (hk : k = p + q)
    (x : (𝓕).almostCycles 1 s k) {y : A k} (hxy : e k x.val = y)
    (ht : y.IsOfType J p q) (hc : (J).delBar y = 0) :
    firstPageEquivOfEq E M p q hs hk (Submodule.Quotient.mk x) =
      dolbeaultCohomology.classOfType p q hk y ht hc := by
  subst s k
  rw [firstPageEquivOfEq_rfl, dolbeaultCohomology.classOfType_rfl, firstPageEquiv_mk]
  apply congrArg (dolbeaultCohomology.mk p q)
  apply Subtype.ext
  apply Subtype.ext
  rw [leadingCycle_val, component_val, hxy]
  exact ht.typeProjection_self

/-- The differential of the first page in Dolbeault coordinates. -/
def firstDifferential :
    dolbeaultCohomology E M ℂ p q →ₗ[ℂ] dolbeaultCohomology E M ℂ (p + 1) q :=
  (firstPageEquivOfEq E M (p + 1) q (s := ↑(p + 1 : ℕ)) (k := p + q + 1)
    (by omega) (by omega)).toLinearMap.comp
    (((𝓕).pageD 1 p (↑(p + 1 : ℕ)) (by omega) (p + q)).comp
      (firstPageEquiv E M p q).symm.toLinearMap)

/-- In first-page coordinates the differential is induced by the page map. -/
theorem firstDifferential_apply (x : dolbeaultCohomology E M ℂ p q) :
    firstDifferential E M p q x =
      firstPageEquivOfEq E M (p + 1) q (s := ↑(p + 1 : ℕ)) (k := p + q + 1)
        (by omega) (by omega) ((𝓕).pageD 1 p (↑(p + 1 : ℕ)) (by omega) (p + q)
          ((firstPageEquiv E M p q).symm x)) := by
  rw [firstDifferential, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap]

private theorem pure_representative (z : Dolbeault.closedForms E M ℂ p q) :
    ∃ x : (𝓕).almostCycles 1 p (p + q),
      e (p + q) x.val = z.val.val ∧ leadingCycle E M p q x = z := by
  have ht := ((J).mem_typeForms _ _ _).mp z.val.property
  let y := (e (p + q)).symm z.val.val
  have he : e (p + q) y = z.val.val := (e _).apply_symm_apply _
  have hz : component E M p q y = z.val := by
    apply Subtype.ext
    rw [component_val, he, ht.typeProjection_self]
  have hy : y ∈ (𝓕).almostCycles 1 p (p + q) := by
    rw [mem_almostCycles_one_iff, mem_filtration_iff, he, hz]
    exact ⟨mem_column_of_isOfType ht, z.property⟩
  refine ⟨⟨y, hy⟩, he, Subtype.ext ?_⟩
  rw [leadingCycle_val]
  exact hz

/-- **The first Frölicher differential is induced by `∂`** on every Dolbeault class. -/
@[simp] theorem firstDifferential_mk (z : Dolbeault.closedForms E M ℂ p q) :
    firstDifferential E M p q (dolbeaultCohomology.mk p q z) =
      dolbeaultCohomology.classOfType (p + 1) q (k := p + q + 1) (by omega) ((J).del z.val.val)
        (((J).mem_typeForms _ _ _).mp z.val.property).del (by
          rw [delBar_del_ofComplexManifold, (Dolbeault.mem_closedForms _ _ _).mp z.property,
            map_zero, neg_zero]) := by
  obtain ⟨x, hx, hz⟩ := pure_representative E M p q z
  have h : (firstPageEquiv E M p q).symm (dolbeaultCohomology.mk p q z) =
      Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq, firstPageEquiv_mk, hz]
  rw [firstDifferential_apply, h, CochainComplex.SubmoduleFiltration.pageD_mk]
  apply firstPageEquivOfEq_mk
  rw [CochainComplex.SubmoduleFiltration.coe_almostCyclesD_apply, formEquiv_d, hx,
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
    (Dolbeault.mem_closedForms _ _ _).mp z.property, add_zero]

end TauCeti.Frolicher
