/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Index
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Fredholm

/-!
# The native Sobolev index of the trivial Dolbeault operator on a torus

The normal operator with both coefficients zero is the canonical trivial Dolbeault operator.
Their Sobolev realizations agree on the same finite atlas at every exponent. On the quotient
by a full lattice, the index is zero for every finite exponent strictly above one. The same
index holds for the native Sobolev realization with an integrable zeroth-order coefficient.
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

local instance tangentHom_continuousAdd (x : T) :
    ContinuousAdd (TangentSpace IR x →L[ℝ] V₀ x) :=
  inferInstanceAs (ContinuousAdd (ℂ →L[ℝ] ℂ))

local instance tangentHom_continuousSMul (x : T) :
    ContinuousSMul ℝ (TangentSpace IR x →L[ℝ] V₀ x) :=
  inferInstanceAs (ContinuousSMul ℝ (ℂ →L[ℝ] ℂ))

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
theorem torusCauchyRiemannSobolevL_zero_eq_dbarFunction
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
  change torusCauchyRiemannOperator Λ (fun _ ↦ 0) (fun _ ↦ 0) σ x (v : ℂ) =
    (j).dbarFunction σ x v
  refine (torusCauchyRiemannOperator_apply (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) σ x
    (v : ℂ)).trans ?_
  simp only [zero_mul, add_zero]

variable [IsZLattice ℝ Λ.toIntSubmodule]

/-- The trivial Dolbeault operator on the quotient by a full complex lattice has Sobolev
index zero at every finite exponent strictly above one. -/
theorem index_dbarFunction_sobolevL_latticeQuotient_eq_zero
    (A : Atlas) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (((j).isRealCauchyRiemannOperator_dbarFunction (F := ℂ)).sobolevL A
      ((j).contMDiffCovariantDerivativeOn_dbarFunction (F := ℂ) le_rfl) volume p).index = 0 := by
  rw [← torusCauchyRiemannSobolevL_zero_eq_dbarFunction]
  exact index_torusCauchyRiemannSobolevL_eq_zero A
    (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const contMDiff_const hp hp_top

/-- An integrable zeroth-order coefficient preserves the index of the trivial Dolbeault
operator on a lattice quotient, for finite exponents `2 < p` and `1 < q ≤ p`. -/
theorem index_dbarFunction_perturbedSobolevL_latticeQuotient_eq_zero
    (A : Atlas) {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))]
    (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume p 0) :
    (((j).isRealCauchyRiemannOperator_dbarFunction (F := ℂ)).perturbedSobolevL A
      ((j).contMDiffCovariantDerivativeOn_dbarFunction (F := ℂ) le_rfl)
      volume hp hqp α).index = 0 := by
  rw [IsRealCauchyRiemannOperator.index_perturbedSobolevL A _ _ hp hq hqp α]
  exact index_dbarFunction_sobolevL_latticeQuotient_eq_zero A (by exact_mod_cast hq)
    ENNReal.coe_ne_top

end TauCeti
