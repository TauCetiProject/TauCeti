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

open SmoothForm ContMDiffMap ContMDiffSection
open ContinuousLinearMap (pair pair_apply pair_smul_left pair_smul_right)

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]

variable {ι : Type*} [Fintype ι]

section

variable [IsManifold I 1 M]
variable (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
variable (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) (κ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ)
variable (ρ : C^∞⟮I, M; ℝ⟯) (g : ι → ι → C^∞⟮I, M; ℝ⟯)
variable (A : SmoothForm I M 𝔨 1) (F : SmoothForm I M 𝔨 2) (b : SmoothForm I M 𝔨 1)

/-- The boundary current component `Θⁱ = -∑ⱼ κ(Hⁱʲ, bⱼ)`. Contract this current with
the outward conormal to obtain the outward flux. -/
def boundary (i : ι) : C^∞⟮I, M; ℝ⟯ :=
  -∑ j, pair κ (raisedDensity X ρ g F i j) (evalFields b ![X j])

theorem boundary_def (i : ι) :
    boundary X κ ρ g F b i =
      -∑ j, pair κ (raisedDensity X ρ g F i j) (evalFields b ![X j]) :=
  (rfl)

@[simp]
theorem boundary_add_left (G : SmoothForm I M 𝔨 2) :
    boundary X κ ρ g (F + G) b = boundary X κ ρ g F b + boundary X κ ρ g G b := by
  funext i
  simp only [boundary_def, raisedDensity_add, Pi.add_apply, map_add, LinearMap.add_apply,
    Finset.sum_add_distrib, neg_add]

@[simp]
theorem boundary_add_right (a : SmoothForm I M 𝔨 1) :
    boundary X κ ρ g F (b + a) = boundary X κ ρ g F b + boundary X κ ρ g F a := by
  funext i
  simp only [boundary_def, evalFields_add, Pi.add_apply, map_add, Finset.sum_add_distrib,
    neg_add]

@[simp]
theorem boundary_smul_left (c : ℝ) :
    boundary X κ ρ g (c • F) b = c • boundary X κ ρ g F b := by
  funext i
  simp only [boundary_def, raisedDensity_smul, Pi.smul_apply, pair_smul_left, smul_neg,
    Finset.smul_sum]

@[simp]
theorem boundary_smul_right (c : ℝ) :
    boundary X κ ρ g F (c • b) = c • boundary X κ ρ g F b := by
  funext i
  simp only [boundary_def, evalFields_smul, Pi.smul_apply, pair_smul_right, smul_neg,
    Finset.smul_sum]

end

section

variable [IsManifold I 2 M]
variable (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
variable (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) (κ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ)
variable (ρ : C^∞⟮I, M; ℝ⟯) (g : ι → ι → C^∞⟮I, M; ℝ⟯)
variable (A : SmoothForm I M 𝔨 1) (F : SmoothForm I M 𝔨 2) (b : SmoothForm I M 𝔨 1)

/-- Covariant divergence of a raised two-form density. For the curvature this is the Euler
density of the Yang–Mills Lagrangian `-ρ κ(Fⁱʲ, Fᵢⱼ)/4`, using `κ` on the fibre. -/
def divergence (j : ι) : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ :=
  ∑ i, covDeriv (X i) β A (raisedDensity X ρ g F i j)

theorem divergence_def (j : ι) :
    divergence X β ρ g A F j = ∑ i, covDeriv (X i) β A (raisedDensity X ρ g F i j) :=
  (rfl)

@[simp]
theorem divergence_add (G : SmoothForm I M 𝔨 2) :
    divergence X β ρ g A (F + G) = divergence X β ρ g A F + divergence X β ρ g A G := by
  funext j
  simp only [divergence_def, raisedDensity_add, Pi.add_apply, map_add, Finset.sum_add_distrib]

@[simp]
theorem divergence_smul (c : ℝ) :
    divergence X β ρ g A (c • F) = c • divergence X β ρ g A F := by
  funext j
  simp only [divergence_def, raisedDensity_smul, Pi.smul_apply, map_smul, Finset.smul_sum]

/-- The formal transpose of `ε ↦ d_A ε` on density coefficients. -/
def gaugeTranspose (J : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ :=
  -∑ i, covDeriv (X i) β A (J i)

theorem gaugeTranspose_def (J : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    gaugeTranspose X β A J = -∑ i, covDeriv (X i) β A (J i) :=
  (rfl)

@[simp]
theorem gaugeTranspose_add (J K : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    gaugeTranspose X β A (J + K) = gaugeTranspose X β A J + gaugeTranspose X β A K := by
  simp only [gaugeTranspose_def, Pi.add_apply, map_add, Finset.sum_add_distrib, neg_add]

@[simp]
theorem gaugeTranspose_smul (c : ℝ) (J : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    gaugeTranspose X β A (c • J) = c • gaugeTranspose X β A J := by
  simp only [gaugeTranspose_def, Pi.smul_apply, map_smul, smul_neg, Finset.smul_sum]

variable (hX : ∀ i j x, mlieBracket I (X i) (X j) x = 0)
variable (hβ : ∀ u v, β u v = -β v u)
variable (hJ : ∀ a u v, β a (β u v) = β (β a u) v + β u (β a v))

include hX hβ hJ in
/-- The second covariant divergence of an arbitrary two-form is controlled by curvature.
The transpose contributes a minus sign. The two ordered pairs account for the factor two. -/
theorem two_smul_gaugeTranspose_divergence (F : SmoothForm I M 𝔨 2) :
    (2 : ℝ) • gaugeTranspose X β A (divergence X β ρ g A F) =
      -contraction X β ρ g F (gaugeCurvature β A) := by
  rw [gaugeTranspose_def, smul_neg, neg_inj, two_smul, contraction_def]
  simp only [divergence_def, map_sum]
  conv_lhs => lhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [raisedDensity_swap X ρ g F j i, map_neg, map_neg, ← sub_eq_add_neg,
    covDeriv_covDeriv_sub_covDeriv_covDeriv (X j) (X i) β A (hX j i) hβ hJ,
    SmoothForm.evalFields_swap (X j) (X i), map_neg, LinearMap.neg_apply]
  ext x
  rw [ContMDiffMap.coe_neg, Pi.neg_apply, pair_apply, pair_apply, hβ, neg_neg]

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

end

variable [IsManifold I ∞ M]
variable (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
variable (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) (κ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ)
variable (ρ : C^∞⟮I, M; ℝ⟯) (g : ι → ι → C^∞⟮I, M; ℝ⟯)
variable (A : SmoothForm I M 𝔨 1) (F : SmoothForm I M 𝔨 2) (b : SmoothForm I M 𝔨 1)
variable (ε : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯)
variable (hX : ∀ i j x, mlieBracket I (X i) (X j) x = 0)
variable (hκ : ∀ a u v, κ (β a u) v + κ u (β a v) = 0)

include hκ in
/-- **Green's identity on one-forms.** The total derivative is the boundary pairing of
the parameter with the density coefficient. -/
theorem green_one (J : ι → C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    (∑ i, pair κ (J i) (covDeriv (X i) β A ε)) =
      pair κ (gaugeTranspose X β A J) ε +
        ∑ i, vectorFieldDerivation (X i) (pair κ (J i) ε) := by
  simp only [gaugeTranspose_def, map_neg, LinearMap.neg_apply, map_sum, LinearMap.sum_apply,
    vectorFieldDerivation_pair _ β κ A hκ, Finset.sum_add_distrib]
  abel

include hκ in
private theorem vectorFieldDerivation_boundary (i : ι) :
    vectorFieldDerivation (X i) (boundary X κ ρ g F b i) =
      -(∑ j, pair κ (covDeriv (X i) β A (raisedDensity X ρ g F i j))
        (evalFields b ![X j])) -
      ∑ j, pair κ (raisedDensity X ρ g F i j)
        (covDeriv (X i) β A (evalFields b ![X j])) := by
  simp only [boundary_def, map_neg, map_sum, vectorFieldDerivation_pair _ β κ A hκ,
    Finset.sum_add_distrib]
  abel

include hX hκ in
/-- **Green's identity on two-forms.** The factor `1/2` compensates for the sum over ordered
index pairs. Both signs correspond to varying the Lagrangian `-ρ κ(Fⁱʲ, Fᵢⱼ)/4`. -/
theorem green_two :
    (-1 / 2 : ℝ) • contraction X κ ρ g F (gaugeCovariantExtDeriv β A b) =
      (∑ j, pair κ (divergence X β ρ g A F j) (evalFields b ![X j])) +
        ∑ i, vectorFieldDerivation (X i) (boundary X κ ρ g F b i) := by
  rw [contraction_gaugeCovariantExtDeriv X β κ ρ g A F b hX, smul_smul]
  simp only [divergence_def, map_sum, LinearMap.sum_apply,
    vectorFieldDerivation_boundary X β κ ρ g A F b hκ,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun j i ↦ pair κ
    (covDeriv (X i) β A (raisedDensity X ρ g F i j)) (evalFields b ![X j]))]
  module

end TauCeti.YangMills
