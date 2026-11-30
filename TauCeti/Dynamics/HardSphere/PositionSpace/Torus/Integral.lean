/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.Torus

/-!
# Integrals over lattice tori as integrals over fundamental domains

Let `L` be a full lattice in `ℝ^d` and `𝓕` a fundamental domain of `L`. The covering map
`ℝ^d → ℝ^d / L` is measure preserving from Lebesgue measure restricted to `𝓕` to the measure of
the torus (`TauCeti.HardSphere.LatticeTorus.measurePreserving_mk`), so the measure of the torus is
the image of Lebesgue measure restricted to `𝓕`, whichever fundamental domain is used. Hence the
integral of a function `G` on the torus is the integral of `G ∘ mk` over `𝓕`. A measurable
`L`-periodic function `g` on `ℝ^d` descends to a measurable function `lift L g hg` on the torus,
whose integral is the integral of `g` over `𝓕`. Every basis parallelepiped `ZSpan.fundamentalDomain`
of `L` is such a fundamental domain (`ZLattice.isAddFundamentalDomain`).

These specialise the statements for the lattice quotient measure `ZLattice.quotientHaar` of
`TauCeti.Algebra.Module.ZLattice.Quotient.Haar` to Lebesgue measure on `ℝ^d`.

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
* `TauCeti.HardSphere.LatticeTorus.lintegral_lift`, `TauCeti.HardSphere.LatticeTorus.integral_lift`:
  the integral over the torus of a measurable `L`-periodic function is its integral over a
  fundamental domain.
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
theorem measurePreserving_mk (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume) :
    MeasurePreserving (mk L) (volume.restrict 𝓕) volume := by
  rw [coe_mk]
  exact ZLattice.measurePreserving_quotientHaar L h𝓕

/-- The measure of a lattice torus is the image of Lebesgue measure restricted to any fundamental
domain of the lattice. -/
theorem map_restrict_eq_volume (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume) :
    (volume.restrict 𝓕).map (mk L) = volume :=
  (measurePreserving_mk L h𝓕).map_eq

/-- The integral of a measurable function `G ≥ 0` over a lattice torus is the integral of
`G ∘ mk` over any fundamental domain of the lattice. -/
theorem lintegral_eq_setLIntegral (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume)
    {G : LatticeTorus L → ℝ≥0∞} (hG : AEMeasurable G volume) :
    ∫⁻ x, G x = ∫⁻ a in 𝓕, G (mk L a) := by
  rw [coe_mk]
  exact ZLattice.lintegral_quotientHaar_eq_setLIntegral L h𝓕 hG

/-- The integral of a function `G` over a lattice torus is the integral of `G ∘ mk` over any
fundamental domain of the lattice. -/
theorem integral_eq_setIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume) {G : LatticeTorus L → F}
    (hG : AEStronglyMeasurable G volume) :
    ∫ x, G x = ∫ a in 𝓕, G (mk L a) := by
  rw [coe_mk]
  exact ZLattice.integral_quotientHaar_eq_setIntegral L h𝓕 hG

/-- The integral of a measurable function `G ≥ 0` over a lattice torus is the integral of
`G ∘ mk` over the parallelepiped spanned by any basis of the lattice. -/
theorem lintegral_eq_setLIntegral_fundamentalDomain {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℤ L) {G : LatticeTorus L → ℝ≥0∞} (hG : AEMeasurable G volume) :
    ∫⁻ x, G x = ∫⁻ a in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ), G (mk L a) :=
  lintegral_eq_setLIntegral L (ZLattice.isAddFundamentalDomain b volume) hG

/-- The integral of a function `G` over a lattice torus is the integral of `G ∘ mk` over the
parallelepiped spanned by any basis of the lattice. -/
theorem integral_eq_setIntegral_fundamentalDomain {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ι : Type*} [Finite ι] (b : Module.Basis ι ℤ L) {G : LatticeTorus L → F}
    (hG : AEStronglyMeasurable G volume) :
    ∫ x, G x = ∫ a in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ), G (mk L a) :=
  integral_eq_setIntegral L (ZLattice.isAddFundamentalDomain b volume) hG

/-- The function on a lattice torus induced by an `L`-periodic function on `ℝ^d`. -/
def lift {α : Type*} (g : E[d] → α) (hg : ∀ a, ∀ v ∈ L, g (a + v) = g a) :
    LatticeTorus L → α :=
  fun x ↦ Quotient.liftOn' x g fun a b h ↦ by
    rw [← add_neg_cancel_left a b]
    exact (hg a _ (QuotientAddGroup.leftRel_apply.1 h)).symm

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The function induced by an `L`-periodic function `g` takes the value `g a` at `mk L a`. -/
@[simp]
theorem lift_mk {α : Type*} (g : E[d] → α) (hg : ∀ a, ∀ v ∈ L, g (a + v) = g a) (a : E[d]) :
    lift L g hg (mk L a) = g a := by
  rw [coe_mk]
  rfl

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The function induced on a lattice torus by a measurable `L`-periodic function is
measurable. -/
theorem measurable_lift {α : Type*} [MeasurableSpace α] {g : E[d] → α}
    (hg : ∀ a, ∀ v ∈ L, g (a + v) = g a) (hm : Measurable g) : Measurable (lift L g hg) :=
  measurable_from_quotient.2 hm

/-- The integral over a lattice torus of a measurable `L`-periodic function `g ≥ 0` on `ℝ^d` is
the integral of `g` over any fundamental domain of the lattice. -/
theorem lintegral_lift (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume)
    {g : E[d] → ℝ≥0∞} (hg : ∀ a, ∀ v ∈ L, g (a + v) = g a) (hm : Measurable g) :
    ∫⁻ x, lift L g hg x = ∫⁻ a in 𝓕, g a :=
  (lintegral_eq_setLIntegral L h𝓕 (measurable_lift L hg hm).aemeasurable).trans
    (by simp only [lift_mk])

/-- The integral over a lattice torus of a measurable `L`-periodic function `g` on `ℝ^d` is the
integral of `g` over any fundamental domain of the lattice. -/
theorem integral_lift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F]
    (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume) {g : E[d] → F}
    (hg : ∀ a, ∀ v ∈ L, g (a + v) = g a) (hm : Measurable g) :
    ∫ x, lift L g hg x = ∫ a in 𝓕, g a :=
  (integral_eq_setIntegral L h𝓕 (measurable_lift L hg hm).aestronglyMeasurable).trans
    (by simp only [lift_mk])

end TauCeti.HardSphere.LatticeTorus
