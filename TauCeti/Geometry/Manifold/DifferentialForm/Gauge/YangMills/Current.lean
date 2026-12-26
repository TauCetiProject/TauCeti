/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.YangMills.Variation
import TauCeti.Geometry.Manifold.VectorField.Commute
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal

/-!
# The Yang–Mills gauge current and the Noether identity

The convention is `δA = d_A ε`. The current is the boundary term evaluated on this
variation. Its superpotential is `Uʲⁱ = κ(ρ Fʲⁱ, ε)`, with `j` the differentiated index.
All identities are local. No flux through the boundary of a region is discarded.

Infinitesimal gauge invariance follows from `d_A d_A ε = [F_A, ε]` and invariance of the
pairing. The Noether identity on the Euler coefficients also holds without any pairing.
The commutator of covariant derivatives reduces it to a skew self-contraction of curvature.

## References

* G. Barnich, F. Brandt and M. Henneaux, *Local BRST cohomology in gauge theories*,
  Phys. Rep. 338 (2000), §6.6, equations (6.27)–(6.28), for the current and Noether operator.
* `TauCeti.PolynomialJet.totalDivergence_superpotentialCurrent` for the antisymmetric
  cancellation in polynomial jet coordinates. Here the derivatives act on smooth functions.
-/

public section

noncomputable section

open Bundle VectorField
open scoped Manifold ContDiff

namespace TauCeti.YangMills

open ContMDiffMap

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]

variable {ι : Type*} [Fintype ι]
variable (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
variable (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) (κ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ)
variable (ρ : C^∞⟮I, M; ℝ⟯) (g : ι → ι → C^∞⟮I, M; ℝ⟯)
variable (A : SmoothForm I M 𝔨 1) (ε : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯)

variable (hX : ∀ i j x, mlieBracket I (X i) (X j) x = 0)
  (hβ : ∀ u v, β u v = -β v u) (hκ : ∀ a u v, κ (β a u) v + κ u (β a v) = 0)
  (hg : ∀ i j, g i j = g j i)
variable (hJ : ∀ a u v, β a (β u v) = β (β a u) v + β u (β a v))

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

/-- Antisymmetric superpotential, in the order `(differentiated index, current index)`. -/
def superpotential (j i : ι) : C^∞⟮I, M; ℝ⟯ :=
  pair κ (raisedDensity X ρ g (gaugeCurvature β A) j i) ε

theorem superpotential_def (j i : ι) :
    superpotential X β κ ρ g A ε j i =
      pair κ (raisedDensity X ρ g (gaugeCurvature β A) j i) ε :=
  (rfl)

theorem superpotential_swap (i j : ι) :
    superpotential X β κ ρ g A ε i j = -superpotential X β κ ρ g A ε j i := by
  rw [superpotential_def, superpotential_def, raisedDensity_swap, map_neg, LinearMap.neg_apply]

@[simp]
theorem superpotential_self (i : ι) :
    superpotential X β κ ρ g A ε i i = 0 := by
  rw [superpotential_def, raisedDensity_self, map_zero, LinearMap.zero_apply]

include hκ in
/-- **The gauge current off shell.** On shell it is the divergence of the superpotential. -/
theorem boundary_gaugeCovariantDeriv (i : ι) :
    boundary X κ ρ g (gaugeCurvature β A)
        (gaugeCovariantDeriv β A (SmoothForm.ofFunction ε)) i =
      (∑ j, vectorFieldDerivation (X j) (superpotential X β κ ρ g A ε j i)) -
        pair κ (euler X β ρ g A i) ε := by
  simp only [boundary_def, ← covDeriv_def, superpotential_def, euler_def, divergence_def,
    vectorFieldDerivation_pair _ β κ A hκ, Finset.sum_add_distrib, map_sum,
    LinearMap.sum_apply]
  rw [add_sub_cancel_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [raisedDensity_swap X ρ g _ i j, map_neg, LinearMap.neg_apply, neg_neg]

include hX in
/-- The superpotential makes no contribution to the divergence of the current. -/
theorem sum_vectorFieldDerivation_sum_superpotential_eq_zero :
    (∑ i, vectorFieldDerivation (X i) (∑ j, vectorFieldDerivation (X j)
      (superpotential X β κ ρ g A ε j i))) = 0 := by
  simp only [map_sum]
  refine Finset.sum_sum_eq_zero_of_diag _ (fun i _ ↦ ?_) fun i _ j _ _ ↦ ?_
  · rw [superpotential_self, map_zero, map_zero]
  · rw [(X i).vectorFieldDerivation_comm_of_mlieBracket_eq_zero (X j) (hX i j),
      superpotential_swap X β κ ρ g A ε j i, map_neg, map_neg, neg_add_cancel]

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
    covDeriv_comm (X j) (X i) β A (hX j i) hβ hJ,
    SmoothForm.evalFields_swap (X j) (X i), map_neg, LinearMap.neg_apply]
  ext x
  rw [ContMDiffMap.coe_neg, Pi.neg_apply, pair_apply, pair_apply, hβ, neg_neg]

include hX hβ hg hJ in
/-- **Noether identity.** The formal transpose annihilates the Euler density off shell.
The skew bracket kills the curvature self-contraction, independently of a fibre pairing. -/
theorem gaugeTranspose_euler :
    gaugeTranspose X β A (euler X β ρ g A) = 0 := by
  have h := two_smul_gaugeTranspose_divergence X β ρ g A hX hβ hJ (gaugeCurvature β A)
  rw [contraction_self_eq_zero X β ρ g _ hg hβ, neg_zero] at h
  rw [show euler X β ρ g A = divergence X β ρ g A (gaugeCurvature β A) from
    funext (euler_def X β ρ g A)]
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

include hX hβ hκ hg hJ in
/-- The divergence of the gauge current pairs the negative Euler density with the
infinitesimal gauge transformation. -/
theorem sum_vectorFieldDerivation_boundary_gaugeCovariantDeriv :
    (∑ i, vectorFieldDerivation (X i) (boundary X κ ρ g (gaugeCurvature β A)
      (gaugeCovariantDeriv β A (SmoothForm.ofFunction ε)) i)) =
        -∑ i, pair κ (euler X β ρ g A i) (covDeriv (X i) β A ε) := by
  simp only [boundary_gaugeCovariantDeriv X β κ ρ g A ε hκ, map_sub, Finset.sum_sub_distrib,
    sum_vectorFieldDerivation_sum_superpotential_eq_zero X β κ ρ g A ε hX,
    zero_sub, green_one X β κ A ε hκ,
    gaugeTranspose_euler X β ρ g A hX hβ hg hJ, map_zero, LinearMap.zero_apply, zero_add]

end TauCeti.YangMills
