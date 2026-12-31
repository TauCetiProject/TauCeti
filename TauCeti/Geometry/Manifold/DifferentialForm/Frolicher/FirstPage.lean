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
    change component E M p q y.val = z at hy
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
  change component E M p q x.val = z.val at hx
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
theorem firstPageEquiv_mk (x : (𝓕).almostCycles 1 p (p + q)) :
    firstPageEquiv E M p q (Submodule.Quotient.mk x) =
      dolbeaultCohomology.mk p q (leadingCycle E M p q x) :=
  (rfl)

/-- The type form underlying the leading cocycle. -/
theorem leadingCycle_val (x : (𝓕).almostCycles 1 p (p + q)) :
    (leadingCycle E M p q x).val = component E M p q x.val :=
  (rfl)

end TauCeti.Frolicher
