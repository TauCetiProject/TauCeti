/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.YangMills.Contraction

/-!
# Green's formula for the covariant exterior differential

On a chart use commuting coordinate directions `X`. Write `Hⁱʲ = ρ Fⁱʲ`, so the density
coefficient multiplying `bⱼ` is `∑ᵢ Dᵢ Hⁱʲ`. Integration by parts here is a pointwise
product rule. The boundary current is retained, without assuming any boundary conditions.
The two-form `F` is arbitrary and need not be the curvature of the connection.
-/

public section

noncomputable section

open Bundle VectorField
open scoped Manifold ContDiff

namespace TauCeti.YangMills

open SmoothForm

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]

variable {ι : Type*} [Fintype ι]
variable (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
variable (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) (κ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ)
variable (ρ : C^∞⟮I, M; ℝ⟯) (g : ι → ι → C^∞⟮I, M; ℝ⟯)
variable (A : SmoothForm I M 𝔨 1) (F : SmoothForm I M 𝔨 2) (b : SmoothForm I M 𝔨 1)

/-- Covariant divergence of a raised two-form density. For the curvature this is the Euler
density of the negative Yang–Mills Lagrangian, with the fibre index identified by `κ`. -/
def divergence (j : ι) : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ :=
  ∑ i, covDeriv (X i) β A (raisedDensity X ρ g F i j)

theorem divergence_def (j : ι) :
    divergence X β ρ g A F j = ∑ i, covDeriv (X i) β A (raisedDensity X ρ g F i j) :=
  (rfl)

/-- Boundary current in the first variation, with outward flux `-κ(Hⁱʲ, bⱼ)`. -/
def boundary (i : ι) : C^∞⟮I, M; ℝ⟯ :=
  -∑ j, pair κ (raisedDensity X ρ g F i j) (evalFields b ![X j])

theorem boundary_def (i : ι) :
    boundary X κ ρ g F b i =
      -∑ j, pair κ (raisedDensity X ρ g F i j) (evalFields b ![X j]) :=
  (rfl)

variable (hX : ∀ i j x, mlieBracket I (X i) (X j) x = 0)
variable (hκ : ∀ a u v, κ (β a u) v + κ u (β a v) = 0)

include hX in
private theorem contraction_gaugeCovariantExtDeriv :
    contraction X κ ρ g F (gaugeCovariantExtDeriv β A b) =
      (2 : ℝ) • ∑ i, ∑ j, pair κ (raisedDensity X ρ g F i j)
        (covDeriv (X i) β A (evalFields b ![X j])) := by
  rw [contraction_def, two_smul]
  simp only [evalFields_gaugeCovariantExtDeriv _ _ β A (hX _ _), map_sub,
    Finset.sum_sub_distrib]
  rw [sub_eq_add_neg]
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [raisedDensity_swap X ρ g F j i, map_neg, LinearMap.neg_apply, neg_neg]

include hκ in
private theorem deriv_boundary (i : ι) :
    vectorFieldDerivation (X i) (boundary X κ ρ g F b i) =
      -(∑ j, pair κ (covDeriv (X i) β A (raisedDensity X ρ g F i j))
        (evalFields b ![X j])) -
      ∑ j, pair κ (raisedDensity X ρ g F i j)
        (covDeriv (X i) β A (evalFields b ![X j])) := by
  simp only [boundary_def, map_neg, map_sum, deriv_pair _ β κ A hκ, Finset.sum_add_distrib]
  abel

include hX hκ in
/-- **Green's identity on two-forms.** The factor `1/2` compensates for the sum over ordered
index pairs. Both signs correspond to varying the negative quadratic Lagrangian. -/
theorem green_two :
    (-1 / 2 : ℝ) • contraction X κ ρ g F (gaugeCovariantExtDeriv β A b) =
      (∑ j, pair κ (divergence X β ρ g A F j) (evalFields b ![X j])) +
        ∑ i, vectorFieldDerivation (X i) (boundary X κ ρ g F b i) := by
  rw [contraction_gaugeCovariantExtDeriv X β κ ρ g A F b hX, smul_smul]
  simp only [divergence_def, map_sum, LinearMap.sum_apply, deriv_boundary X β κ ρ g A F b hκ,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun j i ↦ pair κ
    (covDeriv (X i) β A (raisedDensity X ρ g F i j)) (evalFields b ![X j]))]
  module

end TauCeti.YangMills
