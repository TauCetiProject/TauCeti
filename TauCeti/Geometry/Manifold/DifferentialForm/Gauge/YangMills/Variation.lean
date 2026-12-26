/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.YangMills.Green
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Variation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Bianchi

/-!
# First variation of the local Yang–Mills density

Vary a connection one-form along `A + t b`. The derivative of the curvature is `d_A b`.
The coefficient `-1/4` becomes `-1/2` by symmetry of the contraction. Antisymmetrization
in Green's identity supplies the remaining factor of two. In particular the bulk term
is the **positive** covariant divergence of the raised curvature density.

We use `TauCeti.hasDerivAt_gaugeCurvature` for affine variation and
`TauCeti.gaugeCovariantExtDeriv_gaugeCovariantDeriv` for the gauge direction.
-/

public section

noncomputable section

open Bundle VectorField
open scoped Manifold ContDiff

namespace TauCeti.YangMills

open SmoothForm ContMDiffMap

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]

variable {ι : Type*} [Fintype ι]
variable (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
variable (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) (κ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ)
variable (ρ : C^∞⟮I, M; ℝ⟯) (g : ι → ι → C^∞⟮I, M; ℝ⟯)
variable (A b : SmoothForm I M 𝔨 1) (ε : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯)

variable (hX : ∀ i j x, mlieBracket I (X i) (X j) x = 0)
  (hβ : ∀ u v, β u v = -β v u) (hκ : ∀ a u v, κ (β a u) v + κ u (β a v) = 0)
  (hg : ∀ i j, g i j = g j i) (hs : ∀ u v, κ u v = κ v u)

/-- The Yang–Mills Lagrangian density `-ρ κ(Fᵢⱼ, Fⁱʲ)/4` in a coordinate chart. -/
def lagrangian : C^∞⟮I, M; ℝ⟯ :=
  (-1 / 4 : ℝ) • contraction X κ ρ g (gaugeCurvature β A) (gaugeCurvature β A)

theorem lagrangian_def :
    lagrangian X β κ ρ g A =
      (-1 / 4 : ℝ) • contraction X κ ρ g (gaugeCurvature β A) (gaugeCurvature β A) :=
  (rfl)

/-- The Euler density `ℰʲ = Dᵢ(ρ Fⁱʲ)`. The density-dual source acts by pairing this
vector with the components of the variation. -/
def euler (j : ι) : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ :=
  divergence X β ρ g A (gaugeCurvature β A) j

theorem euler_def (j : ι) :
    euler X β ρ g A j = divergence X β ρ g A (gaugeCurvature β A) j :=
  (rfl)

/-- The Yang–Mills equations vanish identically in dimensions zero and one. -/
theorem euler_eq_zero_of_subsingleton [Subsingleton ι] : euler X β ρ g A = 0 := by
  funext j
  rw [euler_def, divergence_def, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [raisedDensity_eq_zero_of_subsingleton, Pi.zero_apply, Pi.zero_apply, map_zero]

include hβ in
/-- The Euler density in affine coordinates. Both the curvature polynomial and the
commutator in the covariant divergence depend on the displacement from the reference. -/
theorem euler_add_apply (a : SmoothForm I M 𝔨 1) (j : ι) (x : M) :
    let F := gaugeCurvature β A + gaugeCovariantExtDeriv β A a +
      (1 / 2 : ℝ) • SmoothForm.wedgeWith β a a
    euler X β ρ g (A + a) j x =
      divergence X β ρ g A F j x + ∑ i,
        β (a.val x ![X i x]) (raisedDensity X ρ g F i j x) := by
  simp only [euler_def, divergence_def, gaugeCurvature_add β A hβ, ContMDiffMap.coe_sum,
    Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [covDeriv_apply, covDeriv_apply, Submodule.coe_add, Pi.add_apply, add_apply,
    map_add, add_apply]
  exact (add_assoc _ _ _).symm

private theorem hasDerivAt_contraction (x : M) (P : ℝ → SmoothForm I M 𝔨 2)
    (Q : SmoothForm I M 𝔨 2)
    (h : ∀ v, HasDerivAt (fun t ↦ (P t).val x v) (Q.val x v) 0) :
    HasDerivAt (fun t ↦ contraction X κ ρ g (P t) (P t) x)
      (contraction X κ ρ g Q (P 0) x + contraction X κ ρ g (P 0) Q x) 0 := by
  simp only [contraction_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦ ?_
  rw [← mul_add]
  exact HasDerivAt.const_mul _ ((κ.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (h ![X q.1 x, X q.2 x])).clm_apply (h ![X p.1 x, X p.2 x]))

include hβ hg hs in
/-- The derivative before integration by parts. No equation of motion is imposed on `A`. -/
theorem hasDerivAt_lagrangian (x : M) :
    HasDerivAt (fun t : ℝ ↦ lagrangian X β κ ρ g (A + t • b) x)
      (-1 / 2 * contraction X κ ρ g (gaugeCurvature β A) (gaugeCovariantExtDeriv β A b) x)
      0 := by
  have h := (hasDerivAt_contraction X κ ρ g x
    (fun t ↦ gaugeCurvature β (A + t • b)) (gaugeCovariantExtDeriv β A b)
    (hasDerivAt_gaugeCurvature β A b hβ x)).const_mul (-1 / 4)
  rw [zero_smul, add_zero, contraction_comm X κ ρ g (gaugeCovariantExtDeriv β A b) _ hg hs] at h
  simp only [lagrangian_def, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  convert h using 1
  ring

include hβ hg hs in
/-- With a positive metric and positive definite fibre pairing, half the ordered contraction
is the curvature-norm density. Its derivative is twice the exterior power pairing, for any
signature. The normalization is the negative of twice the Lagrangian. -/
theorem hasDerivAt_half_contraction_curvature (x : M) :
    HasDerivAt (fun t : ℝ ↦ 1 / 2 * contraction X κ ρ g (gaugeCurvature β (A + t • b))
      (gaugeCurvature β (A + t • b)) x)
      (contraction X κ ρ g (gaugeCurvature β A) (gaugeCovariantExtDeriv β A b) x) 0 := by
  have h := (hasDerivAt_lagrangian X β κ ρ g A b hβ hg hs x).const_mul (-2)
  simp only [lagrangian_def, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul] at h
  convert h using 1
  · funext t
    ring
  · ring

include hX hβ hκ hg hs in
/-- **Yang–Mills first variation with boundary current.** Every metric and density factor
remains inside the divergence. -/
theorem hasDerivAt_lagrangian_euler_add_boundary (x : M) :
    HasDerivAt (fun t : ℝ ↦ lagrangian X β κ ρ g (A + t • b) x)
      (((∑ j, pair κ (euler X β ρ g A j) (evalFields b ![X j])) +
        ∑ i, vectorFieldDerivation (X i) (boundary X κ ρ g (gaugeCurvature β A) b i)) x) 0 := by
  simp only [euler_def]
  rw [← green_two X β κ ρ g A (gaugeCurvature β A) b hX hκ,
    ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact hasDerivAt_lagrangian X β κ ρ g A b hβ hg hs x

include hβ hκ in
private theorem contraction_wedge_add (F : SmoothForm I M 𝔨 2) (x : M) :
    let G := SmoothForm.wedgeWith β F (SmoothForm.ofFunction ε)
    contraction X κ ρ g G F x + contraction X κ ρ g F G x = 0 := by
  simp only [contraction_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  rw [← mul_add, SmoothForm.wedgeWith_apply_zero_right,
    SmoothForm.wedgeWith_apply_zero_right, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply]
  rw [hβ _ (ε x), hβ _ (ε x), map_neg, neg_apply, map_neg, ← neg_add, hκ, neg_zero,
    mul_zero]

include hβ hκ in
/-- The action density is infinitesimally gauge invariant at every connection. The two
terms in the product rule cancel even without symmetry of the contraction. -/
theorem hasDerivAt_lagrangian_gauge
    (hJ : ∀ a u v, β a (β u v) = β (β a u) v + β u (β a v)) (x : M) :
    HasDerivAt (fun t : ℝ ↦ lagrangian X β κ ρ g
      (A + t • gaugeCovariantDeriv β A (SmoothForm.ofFunction ε)) x) 0 0 := by
  let b := gaugeCovariantDeriv β A (SmoothForm.ofFunction ε)
  have h := (hasDerivAt_contraction X κ ρ g x
    (fun t ↦ gaugeCurvature β (A + t • b)) (gaugeCovariantExtDeriv β A b)
    (hasDerivAt_gaugeCurvature β A b hβ x)).const_mul (-1 / 4)
  unfold b at h
  rw [zero_smul, add_zero, gaugeCovariantExtDeriv_gaugeCovariantDeriv β hβ hJ,
    contraction_wedge_add X β κ ρ g ε hβ hκ (gaugeCurvature β A) x, mul_zero] at h
  simp only [lagrangian_def, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact h

end TauCeti.YangMills
