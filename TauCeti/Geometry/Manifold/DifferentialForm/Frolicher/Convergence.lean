/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.Filtration
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle

/-!
# Convergence of the Frölicher spectral sequence

We identify the stable terms with the associated graded of the Hodge filtration on
complex de Rham cohomology. The comparison sends an almost cycle to the class of the
same form. The two bounds on the page ensure respectively that all such representatives
are closed and that all primitives are allowed. No finiteness of cohomology is required.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, IV, (11.6).
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open Submodule Module

namespace TauCeti.Frolicher

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "K" => complexDeRhamComplex 𝓘(ℝ, E) M
local notation "𝓕" => filtration E M
local notation "e" => formEquiv E M
local notation "Z" => complexClosedForms 𝓘(ℝ, E) M
local notation "cl" => complexDeRhamCohomology.mk 𝓘(ℝ, E) (M := M)

/-- The Hodge filtration on de Rham cohomology, given by classes admitting a closed
representative in the indicated column of the complex of forms. -/
def hodgeFiltration (s : ℤ) (k : ℕ) :
    Submodule ℂ (complexDeRhamCohomology 𝓘(ℝ, E) M k) :=
  ((column E M s k).comap (Z k).subtype).map (cl k)

local notation "H" => hodgeFiltration E M

/-- A class belongs to the Hodge filtration exactly when it has a filtered representative. -/
theorem mem_hodgeFiltration_iff {s : ℤ} {k : ℕ} {a : complexDeRhamCohomology 𝓘(ℝ, E) M k} :
    a ∈ H s k ↔ ∃ z : Z k, z.val ∈ column E M s k ∧ cl k z = a :=
  Iff.rfl

/-- The filtration on cohomology is decreasing. -/
theorem antitone_hodgeFiltration (k : ℕ) : Antitone fun s ↦ H s k :=
  fun _ _ h ↦ Submodule.map_mono (Submodule.comap_mono (antitone_column E M k h))

/-- The nonpositive steps contain all of de Rham cohomology. -/
theorem hodgeFiltration_eq_top {s : ℤ} (hs : s ≤ 0) (k : ℕ) : H s k = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨z, rfl⟩ := complexDeRhamCohomology.mk_surjective 𝓘(ℝ, E) k a
  exact (mem_hodgeFiltration_iff E M).mpr ⟨z, by rw [column_eq_top E M hs]; exact mem_top, rfl⟩

/-- A class of degree `k` in a filtration step strictly above `k` vanishes. -/
theorem hodgeFiltration_eq_bot_of_degree_lt {s : ℤ} {k : ℕ} (h : (k : ℤ) < s) : H s k = ⊥ := by
  apply bot_unique
  intro a ha
  obtain ⟨z, hz, rfl⟩ := (mem_hodgeFiltration_iff E M).mp ha
  rw [column_eq_bot_of_degree_lt E M h, mem_bot] at hz
  rw [show z = 0 from Subtype.ext hz, map_zero]
  exact zero_mem _

/-- The associated graded of the Hodge filtration on cohomology in total degree `k`. -/
abbrev HodgeGraded (s : ℤ) (k : ℕ) :=
  H s k ⧸ (H (s + 1) k).comap (H s k).subtype

variable {s r : ℤ} {k : ℕ}

private theorem closed_iff (x : (K).X k) :
    e k x ∈ Z k ↔ ((K).d k (k + 1)).hom x = 0 := by
  rw [mem_complexClosedForms, ← formEquiv_d, LinearEquiv.map_eq_zero_iff]

open HomologicalComplex in
/-- The Hodge filtration is the image of the cohomology of the filtered subcomplex under
its inclusion into the total complex. -/
theorem hodgeFiltration_eq_range (s : ℤ) (k : ℕ) :
    H s k = LinearMap.range (homologyMap ((𝓕).subcomplexι s) k).hom := by
  ext a
  rw [mem_hodgeFiltration_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨z, hz, rfl⟩
    let x : (𝓕).F s k := ⟨(e k).symm z.val, (mem_filtration_iff E M).mpr
      (by rw [LinearEquiv.apply_symm_apply]; exact hz)⟩
    have he : e k x.val = z.val := (e k).apply_symm_apply _
    have hd : ((𝓕).subcomplex s).d k (k + 1) x = 0 := by
      rw [(𝓕).subcomplex_d]
      apply Subtype.ext
      exact ((𝓕).coe_restrictD_apply s k x).trans
        ((closed_iff E M _).mp (by rw [he]; exact z.property))
    let y := ((𝓕).subcomplex s).moduleCatCyclesMk (n := k) x _ (CochainComplex.next ℕ k) hd
    refine ⟨((𝓕).subcomplex s).homologyπ k y, ?_⟩
    change homologyMap ((𝓕).subcomplexι s) k _ = _
    rw [moduleCat_homologyMap_homologyπ]
    symm
    apply complexDeRhamCohomology.mk_eq_homologyπ
    rw [moduleCat_iCycles_cyclesMap_apply, show ((𝓕).subcomplex s).iCycles k y = x from
      ((𝓕).subcomplex s).iCycles_moduleCatCyclesMk _ _ _ _ _]
    exact (congrArg (e k) ((𝓕).subcomplexι_f_apply s k x)).trans he
  · rintro ⟨a, rfl⟩
    obtain ⟨z, rfl⟩ := ((𝓕).subcomplex s).moduleCat_homologyπ_surjective k a
    let y := cyclesMap ((𝓕).subcomplexι s) k z
    have hc := (closed_iff E M ((K).iCycles k y)).mpr
      ((K).moduleCat_d_iCycles_apply k (k + 1) y)
    refine ⟨⟨_, hc⟩, ?_, ?_⟩
    · rw [← mem_filtration_iff, show (K).iCycles k y = _ from
        moduleCat_iCycles_cyclesMap_apply _ _ _ z]
      let x : (𝓕).F s k := ((𝓕).subcomplex s).iCycles k z
      change (((𝓕).subcomplexι s).f k).hom x ∈ (𝓕).F s k
      rw [(𝓕).subcomplexι_f_apply]
      exact x.property
    · change _ = homologyMap ((𝓕).subcomplexι s) k _
      rw [moduleCat_homologyMap_homologyπ]
      exact complexDeRhamCohomology.mk_eq_homologyπ _ k _ y rfl

/-- Once the target column vanishes, almost cycles are precisely filtered closed forms. -/
theorem mem_almostCycles_of_target_eq_bot (ht : (𝓕).F (s + r) (k + 1) = ⊥)
    {x : (K).X k} :
    x ∈ (𝓕).almostCycles r s k ↔ e k x ∈ column E M s k ∧ e k x ∈ Z k := by
  rw [(𝓕).mem_almostCycles_iff, mem_filtration_iff, ht, mem_bot, closed_iff]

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

/-- The cohomology class of a stable representative lies in the prescribed filtration step. -/
def stableClass (ht : (𝓕).F (s + r) (k + 1) = ⊥) :
    (𝓕).almostCycles r s k →ₗ[ℂ] H s k :=
  ((cl k).comp (stableForm E M ht)).codRestrict _ fun x ↦
    (mem_hodgeFiltration_iff E M).mpr ⟨stableForm E M ht x,
      ((mem_almostCycles_of_target_eq_bot E M ht).mp x.property).1, rfl⟩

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
  exact (congrArg (cl k) (show stableForm E M ht ⟨_, hx⟩ = z from Subtype.ext he)).trans ha

private theorem next_closed {y : (K).X k} (ht : (𝓕).F (s + r) (k + 1) = ⊥) :
    y ∈ (𝓕).almostCycles (r - 1) (s + 1) k ↔
      e k y ∈ column E M (s + 1) k ∧ e k y ∈ Z k :=
  mem_almostCycles_of_target_eq_bot E M (by rw [show s + 1 + (r - 1) = s + r by omega, ht])

private theorem stableClass_mem_iff (ht : (𝓕).F (s + r) (k + 1) = ⊥)
    (hs : s < r) (x : (𝓕).almostCycles r s k) :
    (stableClass E M ht x).val ∈ H (s + 1) k ↔
      x.val ∈ (𝓕).almostCycles (r - 1) (s + 1) k ⊔ (𝓕).almostBoundaries (r - 1) s k := by
  rw [mem_hodgeFiltration_iff, mem_sup]
  change (∃ z : Z k, z.val ∈ column E M (s + 1) k ∧ cl k z = cl k (stableForm E M ht x)) ↔ _
  constructor
  · rintro ⟨z, hz, he⟩
    let y := (e k).symm z.val
    have hy : e k y = z.val := (e k).apply_symm_apply _
    have hf : y ∈ (𝓕).F s k := (mem_filtration_iff E M).mpr
      (by rw [hy]; exact antitone_column E M k (by omega : s ≤ s + 1) hz)
    refine ⟨y, (next_closed E M ht).mpr (by rw [hy]; exact ⟨hz, z.property⟩),
      x.val - y, ?_, add_sub_cancel _ _⟩
    rw [mem_almostBoundaries_of_le E M (by omega : s ≤ r - 1)
      (sub_mem ((𝓕).mem_F_of_mem_almostCycles x.property) hf), map_sub, hy]
    have hn : cl k (stableForm E M ht x - z) = 0 := by rw [map_sub, he, sub_self]
    exact (complexDeRhamCohomology.mk_eq_zero_iff _ _ _).mp hn
  · rintro ⟨y, hy, b, hb, h⟩
    obtain ⟨hf, hc⟩ := (next_closed E M ht).mp hy
    refine ⟨⟨_, hc⟩, hf, ?_⟩
    have hb' := (mem_almostBoundaries_of_le E M (by omega : s ≤ r - 1)
      ((𝓕).mem_F_of_mem_almostBoundaries hb)).mp hb
    symm
    rw [← sub_eq_zero, ← map_sub, complexDeRhamCohomology.mk_eq_zero_iff]
    change e k x.val - e k y ∈ complexExactForms 𝓘(ℝ, E) M k
    rw [← map_sub, ← h, add_sub_cancel_left]
    exact hb'

/-- **Convergence** in column `s` and total degree `k`: the stable Frölicher page is
the graded piece of the Hodge filtration on complex de Rham cohomology. -/
def stableEquiv (hs : s < r) (ht : (𝓕).F (s + r) (k + 1) = ⊥) :
    (𝓕).page r s k ≃ₗ[ℂ] HodgeGraded E M s k :=
  (Submodule.quotEquivOfEq _ _ (by
    ext x
    rw [mem_comap, coe_subtype, LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply,
      Submodule.Quotient.mk_eq_zero, mem_comap, coe_subtype, stableClass_mem_iff E M ht hs])).trans
    ((((H (s + 1) k).comap (H s k).subtype).mkQ.comp (stableClass E M ht)).quotKerEquivOfSurjective
      ((Submodule.mkQ_surjective _).comp (stableClass_surjective E M ht)))

/-- The stable identification takes an almost cycle to its de Rham class modulo the
next step of the Hodge filtration. -/
theorem stableEquiv_mk (ht : (𝓕).F (s + r) (k + 1) = ⊥) (hs : s < r)
    (x : (𝓕).almostCycles r s k) :
    stableEquiv E M hs ht (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (stableClass E M ht x) :=
  (rfl)

end TauCeti.Frolicher
