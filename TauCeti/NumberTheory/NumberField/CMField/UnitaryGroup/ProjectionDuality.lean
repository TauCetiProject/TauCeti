/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Basis
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactOpenSubmodule

/-!
# Duality of projected and intersected adelic point lattices

In coordinates on an orthogonal summand, the projection of a point lattice and its intersection
with that summand are mutual Hermitian duals. In particular a lower bound on the intersection
with the string part of a graded space gives an upper bound on the projected lattice by duality.

The duality in this setting is as in `New.Grading.mem_latticeMinus_iff_formFin` and
`New.Grading.mem_latticePlus_iff_formFin` of [grh-lean, `Lib/Weil/Periods/PointLattice`][grh],
using self-duality of the point lattice and double duality on the orthogonal summand. The scaled
corollaries `star_smul_map_finiteLattice_le_of_smul_comap_le` and
`star_smul_map_finiteLattice_le_comap_of_smul_map_le_comap` port
`New.Grading.star_smul_latticePlus_le` and `New.Grading.star_smul_latticePlus_le_latticeMinus`
from the same file.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/PointLattice.lean
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

local notation "Ô" => FiniteAdeleRing.integralAdeles (𝓞 E) E

/-- The dual of the projection of a point lattice onto an orthogonal summand is its intersection
with that summand. Here `i` includes the summand in the ambient space and `p` projects onto its
coordinates, with `i ∘ p` orthogonal for the finite pairing. -/
theorem dualSubmodule_map_finiteLattice (V : FramedHermitianSpace E s)
    {κ : Type*} (i : (κ → 𝔸ᶠ[E]) →ₗ[𝔸ᶠ[E]] (ι → 𝔸ᶠ[E]))
    (p : (ι → 𝔸ᶠ[E]) →ₗ[𝔸ᶠ[E]] (κ → 𝔸ᶠ[E]))
    (horth : ∀ x y, V.finiteForm (i x) (i (p y)) = V.finiteForm (i x) y)
    (g : finiteAdelicUnitaryGroup E ι) :
    ((V.finiteForm.comp i).compl₂ i).dualSubmodule star_algebraMap_integralAdeles_mem_one
      ((V.finiteLattice g).map (p.restrictScalars Ô)) =
        (V.finiteLattice g).comap (i.restrictScalars Ô) := by
  rw [LinearMap.dualSubmodule_map V.finiteForm star_algebraMap_integralAdeles_mem_one _
    (f := p.restrictScalars Ô) (g := i.restrictScalars Ô) (fun x y ↦ horth x y),
    V.dualSubmodule_finiteLattice]

/-- The dual of the intersection of a point lattice with an orthogonal summand is the projection
of the lattice onto that summand. The retraction condition `p (i x) = x` makes `p` a projection
onto all of the chosen summand. -/
theorem dualSubmodule_comap_finiteLattice (V : FramedHermitianSpace E s)
    {κ : Type*} (i : (κ → 𝔸ᶠ[E]) →ₗ[𝔸ᶠ[E]] (ι → 𝔸ᶠ[E]))
    (p : (ι → 𝔸ᶠ[E]) →ₗ[𝔸ᶠ[E]] (κ → 𝔸ᶠ[E])) (hp : Function.LeftInverse p i)
    (horth : ∀ x y, V.finiteForm (i x) (i (p y)) = V.finiteForm (i x) y)
    (g : finiteAdelicUnitaryGroup E ι) :
    ((V.finiteForm.comp i).compl₂ i).dualSubmodule star_algebraMap_integralAdeles_mem_one
      ((V.finiteLattice g).comap (i.restrictScalars Ô)) =
        (V.finiteLattice g).map (p.restrictScalars Ô) := by
  classical
  have : Nontrivial 𝔸ᶠ[E] :=
    (FiniteAdeleRing.algebraMap_injective (R := 𝓞 E) E (RingOfIntegers.not_isField E)).nontrivial
  have : Finite κ := ((Pi.linearIndependent_single_one κ 𝔸ᶠ[E]).map' i
    (LinearMap.ker_eq_bot.mpr hp.injective)).finite
  let L := (V.finiteLattice g).map (p.restrictScalars Ô)
  have hL : (L : Set (κ → 𝔸ᶠ[E])) = p '' (V.finiteLattice g : Set (ι → 𝔸ᶠ[E])) :=
    Submodule.map_coe _ _
  have hopen : IsOpenMap p := IsOpenMap.of_sections fun x ↦ by
    refine ⟨fun y ↦ x + i (y - p x), ?_, ?_, ?_⟩
    · exact (continuous_const.add
        (i.continuous_on_pi.comp (continuous_id.sub continuous_const))).continuousAt
    · simp only [sub_self, map_zero, add_zero]
    · intro y
      simp only [map_add, map_sub, hp y, hp (p x)]
      abel
  obtain ⟨b, hb⟩ := FiniteAdeleRing.exists_basis_span_eq_of_isCompact_of_isOpen
    (hL ▸ (V.isCompact_finiteLattice g).image p.continuous_on_pi)
    (hL ▸ hopen _ (V.isOpen_finiteLattice g))
  have hperf : Function.Surjective ((V.finiteForm.comp i).compl₂ i) := by
    intro l
    obtain ⟨y, hy⟩ := V.finiteForm_surjective (l.comp p)
    refine ⟨p y, LinearMap.ext fun x ↦ ?_⟩
    rw [LinearMap.compl₂_apply, LinearMap.comp_apply, ← V.star_finiteForm (i x) (i (p y)), horth,
      V.star_finiteForm, hy, LinearMap.comp_apply, hp]
  rw [← V.dualSubmodule_map_finiteLattice i p horth g]
  have h := LinearMap.dualSubmodule_dualSubmodule_span_basis
    (B := (V.finiteForm.comp i).compl₂ i) star_algebraMap_integralAdeles_mem_one
    (ε := 1) (fun x y ↦ by
      simpa only [LinearMap.compl₂_apply, LinearMap.comp_apply, one_smul, starRingEnd_apply] using
        (V.star_finiteForm (i x) (i y)).symm) hperf b
  rwa [hb] at h

/-- **A lower bound on the intersection gives a conjugately scaled upper bound on the projection.**
Write `Λ_g⁻ = (V.finiteLattice g).comap i` for the intersection of a point lattice with the summand
and `Λ_g⁺ = (V.finiteLattice g).map p` for its projection onto it. Then the inclusion
`c • Λ_x⁻ ≤ Λ_{x'}⁻` dualizes, through the self-duality of the ambient point lattices, to
`star c • Λ_{x'}⁺ ≤ Λ_x⁺`. -/
theorem star_smul_map_finiteLattice_le_of_smul_comap_le (V : FramedHermitianSpace E s)
    {κ : Type*} (i : (κ → 𝔸ᶠ[E]) →ₗ[𝔸ᶠ[E]] (ι → 𝔸ᶠ[E]))
    (p : (ι → 𝔸ᶠ[E]) →ₗ[𝔸ᶠ[E]] (κ → 𝔸ᶠ[E])) (hp : Function.LeftInverse p i)
    (horth : ∀ x y, V.finiteForm (i x) (i (p y)) = V.finiteForm (i x) y)
    {x x' : finiteAdelicUnitaryGroup E ι} {c : 𝔸ᶠ[E]}
    (h : c • (V.finiteLattice x).comap (i.restrictScalars Ô) ≤
      (V.finiteLattice x').comap (i.restrictScalars Ô)) :
    star c • (V.finiteLattice x').map (p.restrictScalars Ô) ≤
      (V.finiteLattice x).map (p.restrictScalars Ô) := by
  have key := ((V.finiteForm.comp i).compl₂ i).smul_dualSubmodule_le_of_smul_le
    star_algebraMap_integralAdeles_mem_one (star c)
    (L := (V.finiteLattice x).comap (i.restrictScalars Ô))
    (M := (V.finiteLattice x').comap (i.restrictScalars Ô))
    (by rw [starRingEnd_apply, star_star]; exact h)
  rwa [V.dualSubmodule_comap_finiteLattice i p hp horth x',
    V.dualSubmodule_comap_finiteLattice i p hp horth x] at key

/-- **An inclusion of the projection in the intersection dualizes to its conjugate.** With
`Λ_g⁻ = (V.finiteLattice g).comap i` and `Λ_g⁺ = (V.finiteLattice g).map p` as above, an inclusion
`c • Λ_x⁺ ≤ Λ_{x'}⁻` of the projection into the intersection dualizes to the conjugate inclusion
`star c • Λ_{x'}⁺ ≤ Λ_x⁻`. The self-dual case `x' = x` is the step that transfers a splitting of a
point lattice from a place to its conjugate. -/
theorem star_smul_map_finiteLattice_le_comap_of_smul_map_le_comap (V : FramedHermitianSpace E s)
    {κ : Type*} (i : (κ → 𝔸ᶠ[E]) →ₗ[𝔸ᶠ[E]] (ι → 𝔸ᶠ[E]))
    (p : (ι → 𝔸ᶠ[E]) →ₗ[𝔸ᶠ[E]] (κ → 𝔸ᶠ[E]))
    (horth : ∀ x y, V.finiteForm (i x) (i (p y)) = V.finiteForm (i x) y)
    {x x' : finiteAdelicUnitaryGroup E ι} {c : 𝔸ᶠ[E]}
    (h : c • (V.finiteLattice x).map (p.restrictScalars Ô) ≤
      (V.finiteLattice x').comap (i.restrictScalars Ô)) :
    star c • (V.finiteLattice x').map (p.restrictScalars Ô) ≤
      (V.finiteLattice x).comap (i.restrictScalars Ô) := by
  have hB (y z : κ → 𝔸ᶠ[E]) : (V.finiteForm.comp i).compl₂ i z y =
      (1 : ℤˣ) • starRingEnd 𝔸ᶠ[E] ((V.finiteForm.comp i).compl₂ i y z) := by
    simpa only [LinearMap.compl₂_apply, LinearMap.comp_apply, one_smul, starRingEnd_apply] using
      (V.star_finiteForm (i y) (i z)).symm
  -- The projection pairs integrally with the intersection, i.e. lies in the latter's dual.
  have hle : (V.finiteLattice x').map (p.restrictScalars Ô) ≤
      ((V.finiteForm.comp i).compl₂ i).dualSubmodule star_algebraMap_integralAdeles_mem_one
        ((V.finiteLattice x').comap (i.restrictScalars Ô)) := fun z hz ↦ by
    rw [LinearMap.mem_dualSubmodule_iff_flip hB, ← V.dualSubmodule_map_finiteLattice i p horth x']
    exact fun y hy ↦ LinearMap.mem_dualSubmodule.1 hy z hz
  have key := ((V.finiteForm.comp i).compl₂ i).smul_dualSubmodule_le_of_smul_le
    star_algebraMap_integralAdeles_mem_one (star c)
    (L := (V.finiteLattice x).map (p.restrictScalars Ô))
    (M := (V.finiteLattice x').comap (i.restrictScalars Ô))
    (by rw [starRingEnd_apply, star_star]; exact h)
  rw [V.dualSubmodule_map_finiteLattice i p horth x] at key
  exact (smul_mono_right _ hle).trans key

end TauCeti.FramedHermitianSpace
