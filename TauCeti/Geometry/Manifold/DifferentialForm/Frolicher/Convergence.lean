/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.Filtration
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.InducedFiltration

/-!
# Convergence of the Frölicher spectral sequence

We identify the stable terms with the associated graded of the Hodge filtration on
complex de Rham cohomology. The comparison sends an almost cycle to the class of the
same form. The two bounds on the page ensure respectively that all such representatives
are closed and that all primitives are allowed. No finiteness of cohomology is required.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, IV, (11.6).
* Earlier Lean calculations by raphaelreinauer for Theorem C(ii), project `TheoremCii`,
  modules `Smooth` and `Pages`. The filtered closed-form description adapts
  `TheoremCii.hodge_stop` and `TheoremCii.Filtered.Z` to the induced filtration.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open Submodule Module

namespace TauCeti.Frolicher

open complexDeRhamComplex HomologicalComplex

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "K" => complexDeRhamComplex 𝓘(ℝ, E) M
local notation "𝓕" => filtration E M
local notation "e" => complexDeRhamComplex.formEquiv 𝓘(ℝ, E) (M := M)
local notation "Z" => complexClosedForms 𝓘(ℝ, E) M
local notation "cl" => complexDeRhamCohomology.mk 𝓘(ℝ, E) (M := M)

/-- The Hodge filtration on de Rham cohomology, given by classes admitting a closed
representative in the indicated column of the complex of forms. -/
abbrev hodgeFiltration (s : ℤ) (k : ℕ) :
    Submodule ℂ (complexDeRhamCohomology 𝓘(ℝ, E) M k) :=
  (𝓕).homologyFiltration s k

local notation "H" => hodgeFiltration E M

private theorem toHomology_eq_mk {s : ℤ} {k : ℕ} (x : (𝓕).filtrationCycles s k) (z : Z k)
    (hx : e k x.val = z.val) : (𝓕).toHomology s k x = cl k z := by
  rw [(𝓕).toHomology_apply]
  symm
  apply complexDeRhamCohomology.mk_eq_homologyπ
  rw [iCycles_moduleCatCyclesMk]
  rw [formEquiv, CategoryTheory.Iso.toLinearEquiv_apply] at hx
  exact hx

/-- A class belongs to the Hodge filtration exactly when it has a filtered representative. -/
theorem mem_hodgeFiltration_iff {s : ℤ} {k : ℕ} {a : complexDeRhamCohomology 𝓘(ℝ, E) M k} :
    a ∈ H s k ↔ ∃ z : Z k, z.val ∈ column E M s k ∧ cl k z = a := by
  rw [hodgeFiltration, ← (𝓕).range_toHomology, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨hx, hd⟩ := (𝓕).mem_filtrationCycles_iff.mp x.property
    refine ⟨⟨e k x.val, (formEquiv_mem_closed_iff _ _).mpr hd⟩,
      (mem_filtration_iff E M).mp hx, ?_⟩
    exact (toHomology_eq_mk E M x _ rfl).symm
  · rintro ⟨z, hz, rfl⟩
    have hx : (e k).symm z.val ∈ (𝓕).filtrationCycles s k := by
      rw [(𝓕).mem_filtrationCycles_iff, mem_filtration_iff,
        ← formEquiv_mem_closed_iff, LinearEquiv.apply_symm_apply]
      exact ⟨hz, z.property⟩
    exact ⟨⟨_, hx⟩, toHomology_eq_mk E M _ z ((e k).apply_symm_apply _)⟩

/-- The filtration on cohomology is decreasing. -/
theorem antitone_hodgeFiltration (k : ℕ) : Antitone fun s ↦ H s k :=
  fun _ _ h ↦ (𝓕).homologyFiltration_le_homologyFiltration h k

/-- The nonpositive steps contain all of de Rham cohomology. -/
theorem hodgeFiltration_eq_top {s : ℤ} (hs : s ≤ 0) (k : ℕ) : H s k = ⊤ :=
  (𝓕).homologyFiltration_eq_top_of_F_eq_top (filtration_eq_top E M hs k)

/-- A class of degree `k` in a filtration step strictly above `k` vanishes. -/
theorem hodgeFiltration_eq_bot_of_degree_lt {s : ℤ} {k : ℕ} (h : (k : ℤ) < s) : H s k = ⊥ :=
  (𝓕).homologyFiltration_eq_bot_of_F_eq_bot
    (filtration_eq_bot E M (column_eq_bot_of_degree_lt E M h))

/-- The associated graded of the Hodge filtration on cohomology in total degree `k`. -/
abbrev HodgeGraded (s : ℤ) (k : ℕ) := (𝓕).homologyGr s k

variable {s r : ℤ} {k : ℕ}

/-- The Hodge filtration is the image of the cohomology of the filtered subcomplex under
its inclusion into the total complex. -/
theorem hodgeFiltration_eq_range (s : ℤ) (k : ℕ) :
    H s k = LinearMap.range (homologyMap ((𝓕).subcomplexι s) k).hom := by
  have inj (n : ℕ) : Function.Injective (((𝓕).subcomplexι s).f n) := by
    exact (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [← moduleCatHomologyImage_range_eq_range_homologyMap _ (inj _)]
  have hi : (((𝓕).subcomplexι s).f k).hom = ((𝓕).F s k).subtype :=
    LinearMap.ext ((𝓕).subcomplexι_f_apply s k)
  rw [hi, Submodule.range_subtype]

/-- Once the target column vanishes, almost cycles are precisely filtered closed forms. -/
theorem mem_almostCycles_of_target_eq_bot (ht : (𝓕).F (s + r) (k + 1) = ⊥)
    {x : (K).X k} :
    x ∈ (𝓕).almostCycles r s k ↔ e k x ∈ column E M s k ∧ e k x ∈ Z k := by
  rw [(𝓕).mem_almostCycles_iff, mem_filtration_iff, ht, mem_bot, formEquiv_mem_closed_iff]

/-- When all primitives are allowed, almost boundaries are exactly the exact forms lying
in the given column. -/
theorem mem_almostBoundaries_of_le (hs : s ≤ r) {x : (K).X k} (hx : x ∈ (𝓕).F s k) :
    x ∈ (𝓕).almostBoundaries r s k ↔ e k x ∈ complexExactForms 𝓘(ℝ, E) M k := by
  cases k with
  | zero =>
    rw [(𝓕).almostBoundaries_zero, complexExactForms_zero, mem_bot, mem_bot,
      LinearEquiv.map_eq_zero_iff]
  | succ k =>
    rw [(𝓕).mem_almostBoundaries_succ_iff, complexExactForms_succ, LinearMap.mem_range]
    constructor
    · rintro ⟨y, _, rfl⟩
      exact ⟨e k y, by rw [complexMextDerivₗ_apply, formEquiv_d]⟩
    · rintro ⟨z, hz⟩
      have hd : ((K).d k (k + 1)).hom ((e k).symm z) = x := by
        apply (e (k + 1)).injective
        rw [formEquiv_d, LinearEquiv.apply_symm_apply]
        rwa [complexMextDerivₗ_apply] at hz
      refine ⟨_, ?_, hd⟩
      rw [(𝓕).mem_almostCycles_iff, filtration_eq_top E M (by omega), sub_add_cancel, hd]
      exact ⟨mem_top, hx⟩

/-- Interpret an almost cycle on a sufficiently late page as a closed form. -/
def stableForm (ht : (𝓕).F (s + r) (k + 1) = ⊥) : (𝓕).almostCycles r s k →ₗ[ℂ] Z k :=
  ((e k).toLinearMap.comp ((𝓕).almostCycles r s k).subtype).codRestrict _
    fun x ↦ ((mem_almostCycles_of_target_eq_bot E M ht).mp x.property).2

@[simp] theorem stableForm_val (ht : (𝓕).F (s + r) (k + 1) = ⊥)
    (x : (𝓕).almostCycles r s k) : (stableForm E M ht x).val = e k x.val := by
  -- The membership proof states the value of the composite in form coordinates.
  erw [stableForm, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearEquiv.coe_toLinearMap]

/-- The cohomology class of a stable representative lies in the prescribed filtration step. -/
def stableClass (ht : (𝓕).F (s + r) (k + 1) = ⊥) :
    (𝓕).almostCycles r s k →ₗ[ℂ] H s k :=
  ((cl k).comp (stableForm E M ht)).codRestrict _ fun x ↦
    (mem_hodgeFiltration_iff E M).mpr ⟨stableForm E M ht x,
      ((mem_almostCycles_of_target_eq_bot E M ht).mp x.property).1, rfl⟩

@[simp] theorem stableClass_val (ht : (𝓕).F (s + r) (k + 1) = ⊥)
    (x : (𝓕).almostCycles r s k) :
    (stableClass E M ht x).val = cl k (stableForm E M ht x) := by
  rw [stableClass, LinearMap.codRestrict_apply, LinearMap.comp_apply]

/-- Every filtered class is reached on a sufficiently late page. -/
theorem stableClass_surjective (ht : (𝓕).F (s + r) (k + 1) = ⊥) :
    Function.Surjective (stableClass E M ht) := by
  intro a
  obtain ⟨z, hz, ha⟩ := (mem_hodgeFiltration_iff E M).mp a.property
  have he := (e k).apply_symm_apply z.val
  have hx : (e k).symm z.val ∈ (𝓕).almostCycles r s k := by
    rw [mem_almostCycles_of_target_eq_bot E M ht, he]
    exact ⟨hz, z.property⟩
  refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
  rw [stableClass_val, ← ha]
  apply congrArg (cl k)
  exact Subtype.ext ((stableForm_val E M ht _).trans he)

/-- **Convergence** in column `s` and total degree `k`: the stable Frölicher page is
the graded piece of the Hodge filtration on complex de Rham cohomology. -/
def stableEquiv (hs : s < r) (ht : (𝓕).F (s + r) (k + 1) = ⊥) :
    (𝓕).page r s k ≃ₗ[ℂ] HodgeGraded E M s k :=
  (𝓕).pageEquivHomologyGr (by rw [ht, bot_inf_eq])
    (((𝓕).filtrationBoundaries_le_almostBoundaries fun m _ ↦
      filtration_eq_top E M (by omega) m).trans le_sup_right)

/-- The stable identification takes an almost cycle to its de Rham class modulo the
next step of the Hodge filtration. -/
@[simp] theorem stableEquiv_mk (ht : (𝓕).F (s + r) (k + 1) = ⊥) (hs : s < r)
    (x : (𝓕).almostCycles r s k) :
    stableEquiv E M hs ht (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (stableClass E M ht x) := by
  rw [stableEquiv, (𝓕).coe_pageEquivHomologyGr, (𝓕).pageToHomologyGr_mk, (𝓕).toHomologyGr_apply]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  rw [stableClass_val]
  apply toHomology_eq_mk
  rw [stableForm_val, Submodule.coe_inclusion]

end TauCeti.Frolicher
