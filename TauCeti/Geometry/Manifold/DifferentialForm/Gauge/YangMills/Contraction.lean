/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Components
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Algebra.CharP.Invertible

/-!
# The density pairing on gauge two-forms

In a coordinate frame, raise both form indices with the inverse metric `g` and multiply by
the coordinate density `ρ`. Both may vary over the chart. The contraction below sums over
*ordered* pairs. Thus the normalization of the Yang–Mills Lagrangian is `-1/4`, for any
signature. No volume factor from `g` is implicit in the formula.
-/

public section

noncomputable section

open Bundle VectorField
open scoped Manifold ContDiff

namespace TauCeti.YangMills

open SmoothForm ContMDiffMap
open ContinuousLinearMap (pair pair_apply pair_smul_left pair_smul_right)

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]

variable {ι : Type*} [Fintype ι]
variable (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (κ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] W)
variable (ρ : C^∞⟮I, M; ℝ⟯) (g : ι → ι → C^∞⟮I, M; ℝ⟯)
variable (F G : SmoothForm I M 𝔨 2)

/-- The contravariant density `ρ Fⁱʲ`. Its divergence differentiates the density and the
inverse metric as well as the curvature. -/
def raisedDensity (i j : ι) : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ :=
  ∑ k, ∑ l, (ρ * g i k * g j l) • evalFields F ![X k, X l]

theorem raisedDensity_def (i j : ι) :
    raisedDensity X ρ g F i j =
      ∑ k, ∑ l, (ρ * g i k * g j l) • evalFields F ![X k, X l] :=
  (rfl)

@[simp]
theorem raisedDensity_add :
    raisedDensity X ρ g (F + G) = raisedDensity X ρ g F + raisedDensity X ρ g G := by
  funext i j
  simp only [Pi.add_apply, raisedDensity_def, evalFields_add, smul_add, Finset.sum_add_distrib]

@[simp]
theorem raisedDensity_smul (c : ℝ) :
    raisedDensity X ρ g (c • F) = c • raisedDensity X ρ g F := by
  funext i j
  simp only [Pi.smul_apply, raisedDensity_def, evalFields_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ext x
  simp only [ContMDiffMap.coe_smul', Pi.smul_apply', ContMDiffMap.coe_smul, Pi.smul_apply]
  exact smul_comm _ _ _

/-- Alternation is preserved by raising both indices with the same tensor. -/
theorem raisedDensity_swap (i j : ι) :
    raisedDensity X ρ g F i j = -raisedDensity X ρ g F j i := by
  rw [raisedDensity_def, raisedDensity_def, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [evalFields_swap (X l) (X k), smul_neg, mul_right_comm]

@[simp]
theorem raisedDensity_self (i : ι) : raisedDensity X ρ g F i i = 0 := by
  have h := raisedDensity_swap X ρ g F i i
  exact TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := ℝ) h

/-- With at most one coordinate direction every two-form has zero raised density. -/
theorem raisedDensity_eq_zero_of_subsingleton [Subsingleton ι] :
    raisedDensity X ρ g F = 0 := by
  funext i j
  rw [Subsingleton.elim i j, raisedDensity_self, Pi.zero_apply, Pi.zero_apply]

/-- Full bilinear contraction against the coordinate density. -/
def contraction : C^∞⟮I, M; 𝓘(ℝ, W), W⟯ :=
  ∑ i, ∑ j, pair κ (raisedDensity X ρ g F i j) (evalFields G ![X i, X j])

theorem contraction_def :
    contraction X κ ρ g F G =
      ∑ i, ∑ j, pair κ (raisedDensity X ρ g F i j) (evalFields G ![X i, X j]) :=
  (rfl)

@[simp]
theorem contraction_add_left (H' : SmoothForm I M 𝔨 2) :
    contraction X κ ρ g (F + G) H' =
      contraction X κ ρ g F H' + contraction X κ ρ g G H' := by
  simp only [contraction_def, raisedDensity_add, Pi.add_apply, map_add, LinearMap.add_apply,
    Finset.sum_add_distrib]

@[simp]
theorem contraction_add_right (H' : SmoothForm I M 𝔨 2) :
    contraction X κ ρ g F (G + H') =
      contraction X κ ρ g F G + contraction X κ ρ g F H' := by
  simp only [contraction_def, evalFields_add, map_add, Finset.sum_add_distrib]

@[simp]
theorem contraction_smul_left (c : ℝ) :
    contraction X κ ρ g (c • F) G = c • contraction X κ ρ g F G := by
  simp only [contraction_def, raisedDensity_smul, Pi.smul_apply, pair_smul_left,
    Finset.smul_sum]

@[simp]
theorem contraction_smul_right (c : ℝ) :
    contraction X κ ρ g F (c • G) = c • contraction X κ ρ g F G := by
  simp only [contraction_def, evalFields_smul, pair_smul_right, Finset.smul_sum]

/-- The two ordered pairs index the covariant components of the two inputs. -/
theorem contraction_apply (x : M) :
    contraction X κ ρ g F G x =
      ∑ p : ι × ι, ∑ q : ι × ι, (ρ x * g p.1 q.1 x * g p.2 q.2 x) •
        κ (F.val x ![X q.1 x, X q.2 x]) (G.val x ![X p.1 x, X p.2 x]) := by
  simp only [contraction_def, ContMDiffMap.coe_sum, Finset.sum_apply, pair_apply]
  simp only [raisedDensity_def, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_smul',
    Pi.smul_apply', ContMDiffMap.coe_mul, Pi.mul_apply, evalFields_two, map_sum, sum_apply,
    map_smul, smul_apply, Fintype.sum_prod_type]

/-- Transposing the two inputs preserves the symmetry type of the fibre pairing. -/
theorem contraction_swap (hg : ∀ i j, g i j = g j i) (c : ℝ)
    (hs : ∀ u v, κ u v = c • κ v u) :
    contraction X κ ρ g F G = c • contraction X κ ρ g G F := by
  ext x
  rw [contraction_apply, ContMDiffMap.coe_smul, Pi.smul_apply, contraction_apply,
    Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hg q.1 p.1, hg q.2 p.2, hs, smul_comm]

/-- The density pairing is symmetric even for an indefinite metric and fibre pairing. -/
theorem contraction_comm (hg : ∀ i j, g i j = g j i) (hs : ∀ u v, κ u v = κ v u) :
    contraction X κ ρ g F G = contraction X κ ρ g G F := by
  simpa only [one_smul] using
    contraction_swap X κ ρ g F G hg 1 (fun u v ↦ by rw [one_smul, hs])

/-- Contracting a two-form with itself through a skew bracket gives zero. -/
theorem contraction_self_eq_zero (hg : ∀ i j, g i j = g j i) (hs : ∀ u v, κ u v = -κ v u) :
    contraction X κ ρ g F F = 0 := by
  have h := contraction_swap X κ ρ g F F hg (-1) (fun u v ↦ by rw [neg_one_smul, hs])
  rw [neg_one_smul] at h
  exact TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := ℝ) h

/-- Product rule for the self-contraction of a family of two-forms, at an arbitrary
parameter. Only differentiability of the components at the evaluation point is needed. -/
theorem hasDerivAt_contraction {t₀ : ℝ} (x : M) (P : ℝ → SmoothForm I M 𝔨 2)
    (Q : SmoothForm I M 𝔨 2)
    (h : ∀ v, HasDerivAt (fun t ↦ (P t).val x v) (Q.val x v) t₀) :
    HasDerivAt (fun t ↦ contraction X κ ρ g (P t) (P t) x)
      (contraction X κ ρ g Q (P t₀) x + contraction X κ ρ g (P t₀) Q x) t₀ := by
  simp only [contraction_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦ ?_
  rw [← smul_add]
  exact HasDerivAt.const_smul _ ((κ.hasFDerivAt.comp_hasDerivAt t₀
    (h ![X q.1 x, X q.2 x])).clm_apply (h ![X p.1 x, X p.2 x]))

end TauCeti.YangMills
