/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

/-!
# The energy form across Hölder conjugate exponents

For `u ∈ W^{1,p}(Ω)` and `v ∈ W^{1,q}(Ω)` the drift- and mass-free energy form
`a(u, v) = ∫_Ω ⟪∇v, a ∇u⟫` is defined for any exponents. When `p` and `q` are Hölder conjugate and
`a` is uniformly elliptic, its density is integrable, so the form is additive in `u`.

## Main declarations

* `TauCeti.PDE.energyFormIntegral_jetField_eq_setIntegral`: the drift- and mass-free energy form
  of `u ∈ W^{1,p}(Ω)` against `v ∈ W^{1,q}(Ω)` is the set integral of `⟪∇v, a ∇u⟫`.
* `TauCeti.PDE.UniformlyEllipticOn.energyFormIntegral_jetField_sub_left`: for Hölder conjugate `p`
  and `q` and uniformly elliptic `a`, the form is additive in `u`.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The drift- and mass-free energy form of `u ∈ W^{1,p}(Ω)` against `v ∈ W^{1,q}(Ω)` is the
integral of `⟪∇v, a ∇u⟫` over `Ω`. -/
theorem energyFormIntegral_jetField_eq_setIntegral (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : W1p mu Omega p) (v : W1p mu Omega q) :
    energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u) (jetField v) =
      ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu := by
  rw [energyFormIntegral_zero_zero_eq_integral]
  simp only [jetField_apply]

/-- **Additivity of the energy form across Hölder conjugate exponents.** For Hölder conjugate `p`
and `q` and a measurable uniformly elliptic `a`, the drift- and mass-free energy form
`a(u, v) = ∫_Ω ⟪∇v, a ∇u⟫` of `u ∈ W^{1,p}(Ω)` against `v ∈ W^{1,q}(Ω)` satisfies
`a(u₁ - u₂, v) = a(u₁, v) - a(u₂, v)`. -/
theorem UniformlyEllipticOn.energyFormIntegral_jetField_sub_left [DecidableEq ι]
    [p.HolderConjugate q] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (u₁ u₂ : W1p mu Omega p)
    (v : W1p mu Omega q) :
    energyFormIntegral (mu.restrict Omega) a 0 0 (jetField (u₁ - u₂)) (jetField v) =
      energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u₁) (jetField v) -
        energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u₂) (jetField v) := by
  have hG := h.memLp_matrixBilinearForm_gradient ha v
  have hint (u : W1p mu Omega p) : Integrable
      (fun x => matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x))
      (mu.restrict Omega) :=
    memLp_one_iff_integrable.1 <| (ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ ι →L[ℝ] ℝ)).memLp_of_bilin 1 hG (Lp.memLp (W1p.gradient u))
  simp only [energyFormIntegral_jetField_eq_setIntegral]
  rw [← integral_sub (hint u₁) (hint u₂)]
  refine integral_congr_ae ((W1p.gradient_sub_ae u₁ u₂).mono fun x hx => ?_)
  simp only [hx, Pi.sub_apply, map_sub]

end PDE

end TauCeti
