/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.Torus
import TauCeti.Algebra.Module.ZLattice.Basic

/-!
# Integrals over lattice tori as integrals over fundamental domains

Let `L` be a full lattice in `ℝ^d` and `𝓕` a fundamental domain of `L`, for right translation by
`L` (`IsAddFundamentalDomain L.toAddSubgroup.op 𝓕`; as `ℝ^d` is commutative, these are the same
maps as left translations). The covering map `ℝ^d → ℝ^d / L` is measure preserving from Lebesgue
measure restricted to `𝓕` to the measure of the torus
(`TauCeti.HardSphere.LatticeTorus.measurePreserving_mk`), so the measure of the torus is the image
of Lebesgue measure restricted to `𝓕`, whichever fundamental domain is used. Hence the integral of
a function `G` on the torus is the integral of `G ∘ mk` over `𝓕`: a measurable `L`-periodic
function on `ℝ^d` descends to the torus, and its integral there is its integral over a fundamental
domain. Every basis parallelepiped `ZSpan.fundamentalDomain` of `L` is such a fundamental domain
(`ZLattice.isAddFundamentalDomain_op`).

## Main results

* `TauCeti.HardSphere.LatticeTorus.measurePreserving_mk`: the covering map is measure preserving
  from Lebesgue measure restricted to a fundamental domain.
* `TauCeti.HardSphere.LatticeTorus.map_restrict_eq_volume`: the measure of the torus is the image
  of Lebesgue measure restricted to any fundamental domain.
* `TauCeti.HardSphere.LatticeTorus.lintegral_eq_setLIntegral`,
  `TauCeti.HardSphere.LatticeTorus.integral_eq_setIntegral`: integrals over the torus are integrals
  over a fundamental domain.
* `TauCeti.HardSphere.LatticeTorus.lintegral_eq_setLIntegral_fundamentalDomain`: the same over the
  parallelepiped of a lattice basis.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.HardSphere.LatticeTorus

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

variable {d : ℕ} (L : Submodule ℤ E[d]) [DiscreteTopology L] [IsZLattice ℝ L]
  {𝓕 : Set E[d]}

/-- The covering map of a lattice torus is measure preserving from Lebesgue measure restricted to
a fundamental domain of the lattice to the measure of the torus. -/
theorem measurePreserving_mk (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup.op 𝓕 volume) :
    MeasurePreserving (mk L) (volume.restrict 𝓕) volume := by
  rw [coe_mk]
  exact measurePreserving_quotientAddGroup_mk_of_AddQuotientMeasureEqMeasurePreimage _ h𝓕
    (ZLattice.quotientHaar L volume)

/-- The measure of a lattice torus is the image of Lebesgue measure restricted to any fundamental
domain of the lattice. -/
theorem map_restrict_eq_volume (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup.op 𝓕 volume) :
    (volume.restrict 𝓕).map (mk L) = volume :=
  (measurePreserving_mk L h𝓕).map_eq

/-- The integral of a measurable function `G ≥ 0` over a lattice torus is the integral of
`G ∘ mk` over any fundamental domain of the lattice. -/
theorem lintegral_eq_setLIntegral (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup.op 𝓕 volume)
    {G : LatticeTorus L → ℝ≥0∞} (hG : AEMeasurable G volume) :
    ∫⁻ x, G x = ∫⁻ a in 𝓕, G (mk L a) :=
  ((measurePreserving_mk L h𝓕).lintegral_comp' hG).symm

/-- The integral of a function `G` over a lattice torus is the integral of `G ∘ mk` over any
fundamental domain of the lattice. -/
theorem integral_eq_setIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup.op 𝓕 volume) {G : LatticeTorus L → F}
    (hG : AEStronglyMeasurable G volume) :
    ∫ x, G x = ∫ a in 𝓕, G (mk L a) := by
  rw [← map_restrict_eq_volume L h𝓕] at hG ⊢
  exact integral_map (measurePreserving_mk L h𝓕).aemeasurable hG

/-- The integral of a measurable function `G ≥ 0` over a lattice torus is the integral of
`G ∘ mk` over the parallelepiped spanned by any basis of the lattice. -/
theorem lintegral_eq_setLIntegral_fundamentalDomain {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℤ L) {G : LatticeTorus L → ℝ≥0∞} (hG : AEMeasurable G volume) :
    ∫⁻ x, G x = ∫⁻ a in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ), G (mk L a) :=
  lintegral_eq_setLIntegral L (ZLattice.isAddFundamentalDomain_op b volume) hG

/-- The integral of a function `G` over a lattice torus is the integral of `G ∘ mk` over the
parallelepiped spanned by any basis of the lattice. -/
theorem integral_eq_setIntegral_fundamentalDomain {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ι : Type*} [Finite ι] (b : Module.Basis ι ℤ L) {G : LatticeTorus L → F}
    (hG : AEStronglyMeasurable G volume) :
    ∫ x, G x = ∫ a in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ), G (mk L a) :=
  integral_eq_setIntegral L (ZLattice.isAddFundamentalDomain_op b volume) hG

end TauCeti.HardSphere.LatticeTorus
