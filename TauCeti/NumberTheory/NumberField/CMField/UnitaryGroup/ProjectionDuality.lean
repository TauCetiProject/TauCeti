/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Basis
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactOpenSubmodule

/-!
# Duality of projected and intersected adelic point lattices

In coordinates on an orthogonal summand, the projection of a point lattice and its intersection
with that summand are mutual Hermitian duals. In particular a lower bound on the intersection
with the string part of a graded space gives an upper bound on the projected lattice by duality.

The duality in this setting is as in `New.Grading.mem_latticeMinus_iff_formFin` and
`New.Grading.mem_latticePlus_iff_formFin` of [grh-lean, `Lib/Weil/Periods/PointLattice`][grh],
using self-duality of the point lattice and double duality on the orthogonal summand.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/PointLattice.lean
-/

public noncomputable section

open IsDedekindDomain Matrix Module NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

local notation "Ô" => FiniteAdeleRing.integralAdeles (𝓞 E) E

/-- The finite pairing represents every linear functional on the finite adelic space. -/
theorem surjective_finiteForm (V : FramedHermitianSpace E s) :
    Function.Surjective V.finiteForm := by
  intro l
  let g := V.frame.2 * (1 : finiteAdelicUnitaryGroup E ι)
  let e := Matrix.toLin'OfInv (Units.inv_mul g) (Units.mul_inv g)
  have he (v : ι → 𝔸ᶠ[E]) : e v = (g : Matrix ι ι 𝔸ᶠ[E]) *ᵥ v := rfl
  let v (j : ι) := star (l (e (Pi.single j 1)))
  refine ⟨e v, ((Pi.basisFun 𝔸ᶠ[E] ι).map e).ext fun j ↦ ?_⟩
  simp only [Basis.map_apply, Pi.basisFun_apply]
  rw [he v, he (Pi.single j 1), V.finiteForm_mulVec 1]
  simp [v, dotProduct_single, he]

/-- Complex conjugation preserves the image of the integral finite adeles in the scalar module. -/
theorem _root_.NumberField.IsCMField.star_algebraMap_integralAdeles_mem_one (r : Ô) :
    star (algebraMap Ô 𝔸ᶠ[E] r) ∈ (1 : Submodule Ô 𝔸ᶠ[E]) := by
  exact Submodule.mem_one.mpr ⟨⟨_, star_mem_integralAdeles_iff.mpr r.property⟩, rfl⟩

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
  have hself : V.finiteForm.dualSubmodule star_algebraMap_integralAdeles_mem_one
      (V.finiteLattice g) = V.finiteLattice g := by
    ext z
    simp only [LinearMap.mem_dualSubmodule, V.mem_finiteLattice_iff_finiteForm g z]
    refine forall₂_congr fun y _ ↦ ?_
    rw [← V.star_finiteForm y z, Submodule.mem_one, ← star_mem_integralAdeles_iff]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.property, fun hr ↦ ⟨⟨_, hr⟩, rfl⟩⟩
  rw [LinearMap.dualSubmodule_map V.finiteForm star_algebraMap_integralAdeles_mem_one _
    (f := p.restrictScalars Ô) (g := i.restrictScalars Ô) (fun x y ↦ horth x y), hself]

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
  have hopen : IsOpenMap p := by
    intro U hU
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    let t (y : κ → 𝔸ᶠ[E]) := x + i (y - p x)
    have ht : Continuous t := continuous_const.add
      (i.continuous_on_pi.comp (continuous_id.sub continuous_const))
    refine Filter.mem_of_superset ((hU.preimage ht).mem_nhds ?_) ?_
    · simp [t, hx]
    · intro y hy
      refine ⟨t y, hy, ?_⟩
      dsimp only [t]
      simp only [map_add, map_sub, hp y, hp (p x)]
      abel
  obtain ⟨b, hb⟩ := FiniteAdeleRing.exists_basis_span_eq_of_isCompact_of_isOpen
    (hL ▸ (V.isCompact_finiteLattice g).image p.continuous_on_pi)
    (hL ▸ hopen _ (V.isOpen_finiteLattice g))
  have hperf : Function.Surjective ((V.finiteForm.comp i).compl₂ i) := by
    intro l
    obtain ⟨y, hy⟩ := V.surjective_finiteForm (l.comp p)
    refine ⟨p y, LinearMap.ext fun x ↦ ?_⟩
    rw [LinearMap.compl₂_apply, LinearMap.comp_apply, ← V.star_finiteForm (i x) (i (p y)), horth,
      V.star_finiteForm, hy, LinearMap.comp_apply, hp]
  rw [← V.dualSubmodule_map_finiteLattice i p horth g]
  have h := LinearMap.dualSubmodule_dualSubmodule_span_basis
    star_algebraMap_integralAdeles_mem_one (fun x y ↦ V.star_finiteForm (i x) (i y)) hperf b
  rwa [hb] at h

end TauCeti.FramedHermitianSpace
