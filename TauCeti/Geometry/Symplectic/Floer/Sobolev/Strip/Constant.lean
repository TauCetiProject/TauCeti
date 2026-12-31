/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip
public import TauCeti.Geometry.Symplectic.JHolomorphic.StripSobolev.W1p

/-!
# The linearized Floer operator at a constant strip

Let `L₀` and `L₁` be two Lagrangian submanifolds of a symplectic vector space `(V, ω)` which
intersect transversely at a point `x`. The constant map `x` is a holomorphic strip with boundary on
`L₀` and `L₁`. Without Hamiltonian perturbation the zeroth-order terms of the linearized Floer
operator along it vanish, since they contain the derivatives of the constant map, and the operator
is `∂s + J(x) ∂t` on sections with boundary values in the tangent spaces of `L₀` and `L₁` at `x`
(`TauCeti.SymplecticForm.floerJetCoeff_zero_zero_const`). When the almost complex structures at `x`
are a single structure compatible with the inner product, it is an isomorphism
`W^{1,p} ≃ Lᵖ` for `2 ≤ p < ∞`
(`TauCeti.SymplecticForm.isInvertible_floerStripSobolevOperator_const`): the constant strip is
regular, of index `0`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
* D. Auroux, *A beginner's introduction to Fukaya categories*, in *Contact and Symplectic
  Topology*, Bolyai Soc. Math. Stud. 26 (2014), §1.2, on Floer strips with Lagrangian boundary.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace TauCeti.SymplecticForm

open StripSobolev (stripMeasure cauchyRiemannJetCoeff)

variable {V : Type*} [NormedAddCommGroup V]

/-- At a constant map, without Hamiltonian perturbation, the coefficient field of the linearized
Floer operator is that of `∂s + J ∂t`, for the value `J` of the almost complex structures there. -/
theorem floerJetCoeff_zero_zero_const [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {Jz : ℝ × ℝ → V → V →L[ℝ] V} {J : AlmostComplexStructure V} {x : V}
    (hJ : ∀ z v, Jz z x v = J v) :
    ω.floerJetCoeff Jz 0 0 (fun _ ↦ x) = fun _ ↦ cauchyRiemannJetCoeff J := by
  have h₀ : ω.hamiltonianVectorField 0 = 0 := ω.hamiltonianVectorField_const 0
  ext1 z
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [floerJetCoeff_apply, floerLinearizationCoeff_apply, hJ, h₀]

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V}

/-- **The linearized Floer operator at a constant strip is an isomorphism.** Let the almost complex
structures `Jz` take the value `J` at the point `x`, with `ω(v, J w) = ⟪v, w⟫`, and let `L₀` and
`L₁` be transverse Lagrangian subspaces. Then, without Hamiltonian perturbation, the linearized
Floer operator along the constant strip `x` is an isomorphism `W^{1,p} ≃ Lᵖ` on sections with
boundary values in `L₀` and `L₁`, for `2 ≤ p < ∞`. -/
theorem isInvertible_floerStripSobolevOperator_const {Jz : ℝ × ℝ → V → V →L[ℝ] V}
    {J : AlmostComplexStructure V} {x : V} (hJ : ∀ z v, Jz z x v = J v)
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) {L₀ L₁ : Submodule ℝ V} (hL₀ : ω.IsLagrangian L₀)
    (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p)
    (hpt : p ≠ ∞) :
    (ω.floerStripSobolevOperator p L₀ L₁ Jz 0 0 fun _ ↦ x).IsInvertible := by
  rw [floerStripSobolevOperator_def, ω.floerJetCoeff_zero_zero_const hJ]
  exact StripSobolev.isInvertible_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL hg hL₀ hL₁ hL
    hp hpt

end TauCeti.SymplecticForm
