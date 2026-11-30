/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Index
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Fredholm

/-!
# The torus normal operator with zero coefficients is the trivial Dolbeault operator

On a torus `ℂ ⧸ Λ`, the normal Cauchy–Riemann operator `TauCeti.torusCauchyRiemannOperator`
with both coefficients zero is the canonical Dolbeault operator `∂bar` on functions,
`SmoothAlmostComplexStructure.dbarFunction`. Their Sobolev realizations
`W^{1,p} → Lᵖ` agree on the same finite atlas at every exponent
(`TauCeti.torusCauchyRiemannSobolevL_zero_eq_sobolevL_dbarFunction`).

So the kernel and index of the torus normal operator computed in
`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_zero` and
`TauCeti.index_torusCauchyRiemannSobolevL_eq_zero` are those of the realization of `∂bar` on
functions over a lattice torus.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff ENNReal NNReal TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

local notation "T" => ℂ ⧸ Λ
local notation "j" => ofComplexManifold ℂ T
local notation "Atlas" => FiniteBundleAtlas ℂ T ℂ (Trivial T ℂ)
local notation "V₀" => Trivial T ℂ
local notation "IR" => 𝓘(ℝ, ℂ)

private theorem sobolevL_congr_trivial_operator
    {D D' : (T → ℂ) → (x : T) → TangentSpace IR x →L[ℝ] ℂ}
    (h : D = D') (hD : IsRealCauchyRiemannOperator ℂ j (V := V₀) D)
    (hD' : IsRealCauchyRiemannOperator ℂ j (V := V₀) D')
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ (V := V₀) D univ)
    (hDs' : ContMDiffCovariantDerivativeOn ℂ ∞ (V := V₀) D' univ)
    (A : Atlas) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    hD.sobolevL A hDs volume p = hD'.sobolevL A hDs' volume p := by
  subst D'
  rfl

/-- On any finite atlas, the torus normal operator with zero coefficients realizes the
canonical Dolbeault operator of the trivial line. -/
theorem torusCauchyRiemannSobolevL_zero_eq_sobolevL_dbarFunction
    (A : Atlas) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const p =
    ((j).isRealCauchyRiemannOperator_dbarFunction (F := ℂ)).sobolevL A
      ((j).contMDiffCovariantDerivativeOn_dbarFunction (F := ℂ) le_rfl) volume p := by
  rw [torusCauchyRiemannSobolevL_def]
  apply sobolevL_congr_trivial_operator
  funext σ x
  apply ContinuousLinearMap.ext
  intro v
  refine (torusCauchyRiemannOperator_apply (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) σ x
    (v : ℂ)).trans ?_
  simp only [zero_mul, add_zero]

end TauCeti
