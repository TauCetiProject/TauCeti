/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.Semilinear
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart

/-!
# Semilinear elliptic regularity on the Sobolev space `H¹(M)`

Let `M` be a closed smooth Riemannian manifold of dimension at most three, with Riemannian volume
`dV` and Sobolev space `H¹(M)` (`TauCeti.Manifold.SobolevH1`). Using the local coordinate
divergence-form representation of `TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart`
and De Giorgi continuity from `TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity`, this
file proves the semilinear `C^∞` bootstrap:

* **Semilinear `C^∞` bootstrap**
  (`TauCeti.Manifold.SobolevH1.contMDiff_of_dirichletForm_eq_semilinear`): in dimension at most
  three, if the metric, `A`, `C` on `M`, and `Φ : ℝ → ℝ` are smooth, then any continuous function
  `u` representing a weak solution `w ∈ H¹(M)` of `Δ⁺w = A Φ(u) + C` is smooth on `M` and solves
  `Δ⁺u = A Φ(u) + C` classically everywhere.
* **Weak semilinear solutions are smooth**
  (`SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq_semilinear`):
  combining De Giorgi continuity with the bootstrap, a weak solution `w ∈ H¹(M)` of
  `Δ⁺w = A Φ(w) + C` with `A Φ(w) + C ∈ L²(M)` in dimension at most three is a smooth classical
  solution.

## Main results

* `TauCeti.Manifold.SobolevH1.contMDiff_of_dirichletForm_eq_semilinear`: smoothness and classical
  equation `Δ⁺u = A Φ(u) + C` for continuous weak solutions in dimension at most three.
* `SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq_semilinear`:
  a semilinear weak solution in dimension at most three with `L²` forcing is a smooth classical
  solution.

## References

* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), §3.7.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society (2010),
  §6.3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), Chapter 8.

## Attribution

Adapted from the semilinear bootstrap of
[TauCetiProject/TauCeti#40536](https://github.com/TauCetiProject/TauCeti/pull/40536).
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal
  Topology

noncomputable section

namespace TauCeti.Manifold

namespace SobolevH1

section Semilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] instIsContinuousRiemannianBundleOfContMDiffInfty

omit [I.Boundaryless] [T2Space M] in
/-- **Semilinear smooth bootstrap in a chart.** In dimension at most three, a continuous
representative `u` of a weak solution `w ∈ H¹(M)` of `Δ⁺w = A Φ(u) + C`, read in the coordinates of
the chart data `d`, is smooth on the coordinate domain. -/
private theorem ChartPDEData.contDiffOn_comp_chartInvMap_of_dirichletForm_eq {p : M}
    (d : ChartPDEData (I := I) p) (hE : finrank ℝ E < 4)
    {A C : M → ℝ} (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hC : ContMDiff I 𝓘(ℝ) ∞ C)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {w : SobolevH1 I M} {u : M → ℝ}
    (hu_cont : Continuous u) (hwu : toLp w =ᵐ[riemannianVolume I M] u)
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) =
      ∫ x, (A x * Φ (u x) + C x) * φ x ∂riemannianVolume I M) :
    ContDiffOn ℝ ∞ (fun y ↦ u (chartInvMap (I := I) p y)) d.Ω := by
  -- In coordinates the equation reads `-div(a ∇(u ∘ ψ)) = A₀ Φ(u ∘ ψ) + C₀` with `A₀ = ρ (A ∘ ψ)`
  -- and `C₀ = ρ (C ∘ ψ)`, where `ψ` is the inverse chart and `ρ` the chart volume density.
  let A₀ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ :=
    fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) * A (chartInvMap (I := I) p y)
  let C₀ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ :=
    fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) * C (chartInvMap (I := I) p y)
  have hψ := contMDiffOn_chartInvMap p d.hΩt
  have hA₀ : ContDiffOn ℝ ∞ A₀ d.Ω :=
    (contDiffOn_chartVolumeDensity_chartInvMap p d.hΩt).mul (hA.comp_contMDiffOn hψ).contDiffOn
  have hC₀ : ContDiffOn ℝ ∞ C₀ d.Ω :=
    (contDiffOn_chartVolumeDensity_chartInvMap p d.hΩt).mul (hC.comp_contMDiffOn hψ).contDiffOn
  let F : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ :=
    fun y ↦ A₀ y * Φ (u (chartInvMap (I := I) p y)) + C₀ y
  have hF_eq (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
      chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) *
        (A (chartInvMap (I := I) p y) * Φ (u (chartInvMap (I := I) p y)) +
          C (chartInvMap (I := I) p y)) = F y := by
    dsimp only [F, A₀, C₀]
    ring
  have hRHS_cont : Continuous fun x ↦ A x * Φ (u x) + C x :=
    (hA.continuous.mul (hΦ.continuous.comp hu_cont)).add hC.continuous
  have hF_L2 : MemLp F 2 (volume.restrict (d.Ω : Set _)) :=
    (d.memLp_chartWeighted (hRHS_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).ae_eq
      (Filter.Eventually.of_forall fun y ↦ (chartWeighted_apply _ _ _).trans (hF_eq y))
  have hu_test : ∀ φ : 𝓓(d.Ω, ℝ),
      PDE.energyFormH1 (chartMatrix (I := I) p) 0 0 (d.T w)
          (W1p.ofTestFunctionₗ volume d.Ω 2 φ) =
        ∫ y in (d.Ω : Set _), F y * φ y := fun φ ↦ by
    obtain ⟨Φt, hD, hI⟩ := d.htest φ
    refine (hD w).symm.trans ((hw Φt).trans ((hI fun x ↦ A x * Φ (u x) + C x).trans ?_))
    simp_rw [hF_eq]
  -- The equation extends from test functions to `H¹₀(Ω)`, as the Euclidean bootstrap requires.
  have hu_H10 := PDE.forall_energyFormH1_restrictL_eq_setIntegral
    (le_rfl : d.Ω ≤ d.Ω) d.hcoeff hu_test hF_L2
  have h_id : W1p.restrictL (le_rfl : d.Ω ≤ d.Ω) (d.T w) = d.T w :=
    W1p.ext_value (Lp.ext (W1p.value_restrictL_ae le_rfl (d.T w)))
  rw [h_id] at hu_H10
  have hTv_u : W1p.value (d.T w) =ᵐ[volume.restrict (d.Ω : Set _)]
      fun y ↦ u (chartInvMap (I := I) p y) :=
    (d.hTv w).trans ((ae_eq_restrict_chart_iff p d.hΩt).1 (ae_restrict_of_ae hwu))
  exact d.hell.contDiffOn_of_energyFormH1_eq (by simpa using hE) (contDiffOn_chartMatrix p d.hΩt)
    hA₀ hC₀ hΦ (hu_cont.continuousOn.comp hψ.continuousOn (mapsTo_univ _ _)) hTv_u hu_H10

/-- Shared semilinear smooth bootstrap returning the `ContMDiff` proof together with
`w = ofSmooth ⟨u, hu⟩` and the pointwise equation. -/
private theorem contMDiff_and_eq_ofSmooth_of_dirichletForm_eq_semilinear (hE : finrank ℝ E < 4)
    {A C : M → ℝ} (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hC : ContMDiff I 𝓘(ℝ) ∞ C)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {w : SobolevH1 I M} {u : M → ℝ}
    (hu_cont : Continuous u) (hwu : toLp w =ᵐ[riemannianVolume I M] u)
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) =
      ∫ x, (A x * Φ (u x) + C x) * φ x ∂riemannianVolume I M) :
    ∃ hu : ContMDiff I 𝓘(ℝ) ∞ u,
      w = ofSmooth ⟨u, hu⟩ ∧ ∀ x, -laplaceBeltrami I u x = A x * Φ (u x) + C x := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  -- Near `p`, `u` agrees with its smooth reading in the coordinates of a chart at `p`.
  have hu_smooth : ContMDiff I 𝓘(ℝ) ∞ u := fun p ↦ by
    obtain ⟨d⟩ := nonempty_chartPDEData (I := I) p
    have hcoord := d.contDiffOn_comp_chartInvMap_of_dirichletForm_eq hE hA hC hΦ hu_cont hwu hw
    refine ((contMDiffOn_comp_coordEquiv_extChartAt p hcoord).congr fun x hx ↦ ?_).contMDiffAt
      ((isOpen_chartNbhd p d.Ω).mem_nhds (mem_chartNbhd_self p d.hpΩ))
    rw [chartInvMap_apply, (coordEquiv E).symm_apply_apply,
      (extChartAt I p).left_inv (chartNbhd_subset_source p d.Ω hx)]
  have hcl := eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq (u := ⟨u, hu_smooth⟩)
    ((hA.continuous.mul (hΦ.continuous.comp hu_cont)).add hC.continuous) hwu hw
  exact ⟨hu_smooth, hcl.1, hcl.2⟩

/-- **Semilinear smooth bootstrap on `H¹(M)`.** Let `M` be a closed smooth Riemannian manifold of
dimension at most three, let `A` and `C` be smooth on `M`, and let `Φ : ℝ → ℝ` be smooth. If
`w ∈ H¹(M)` agrees almost everywhere with a continuous function `u : M → ℝ` and solves
`D(w, φ) = ∫ (A Φ(u) + C) φ dV` against every smooth function `φ`, then `u` is smooth on `M`
and `-laplaceBeltrami I u x = A x * Φ (u x) + C x` holds everywhere on `M`. -/
theorem contMDiff_of_dirichletForm_eq_semilinear (hE : finrank ℝ E < 4)
    {A C : M → ℝ} (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hC : ContMDiff I 𝓘(ℝ) ∞ C)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {w : SobolevH1 I M} {u : M → ℝ}
    (hu_cont : Continuous u) (hwu : toLp w =ᵐ[riemannianVolume I M] u)
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) =
      ∫ x, (A x * Φ (u x) + C x) * φ x ∂riemannianVolume I M) :
    ContMDiff I 𝓘(ℝ) ∞ u ∧ ∀ x, -laplaceBeltrami I u x = A x * Φ (u x) + C x :=
  let ⟨hu, _, hΔ⟩ :=
    contMDiff_and_eq_ofSmooth_of_dirichletForm_eq_semilinear hE hA hC hΦ hu_cont hwu hw
  ⟨hu, hΔ⟩

/-- **Semilinear weak solutions in dimension `< 4` are smooth.** Let `M` be a closed smooth
Riemannian manifold of dimension `< 4`, let `A, C : M → ℝ` and `Φ : ℝ → ℝ` be smooth, and let
`w ∈ H¹(M)` satisfy `D(w, ψ) = ∫ (A Φ(w) + C) ψ dV` for every smooth function `ψ`, with
`A Φ(w) + C ∈ L²(M)`. Then `w` is a smooth function `u` solving `-laplaceBeltrami I u x =
A x * Φ (u x) + C x` everywhere on `M`. -/
theorem exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq_semilinear
    (hE : finrank ℝ E < 4)
    {A C : M → ℝ} (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hC : ContMDiff I 𝓘(ℝ) ∞ C)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {w : SobolevH1 I M}
    (hf : MemLp (fun x ↦ A x * Φ (toLp w x) + C x) 2 (riemannianVolume I M))
    (hw : ∀ ψ : C^∞⟮I, M; ℝ⟯,
      dirichletForm w (ofSmooth ψ) =
        ∫ x, (A x * Φ (toLp w x) + C x) * ψ x ∂riemannianVolume I M) :
    ∃ u : C^∞⟮I, M; ℝ⟯,
      w = ofSmooth u ∧ ∀ x, -laplaceBeltrami I u x = A x * Φ (u x) + C x := by
  have hE2 : (finrank ℝ E : ℝ) < 2 * ((2 : ℝ≥0) : ℝ) := by
    exact_mod_cast (by omega : finrank ℝ E < 2 * 2)
  obtain ⟨u, hu_cont, hwu⟩ :=
    exists_continuous_ae_eq_of_dirichletForm_eq (r := 2) le_rfl hE2 hf hw
  have hw' : ∀ ψ : C^∞⟮I, M; ℝ⟯,
      dirichletForm w (ofSmooth ψ) =
        ∫ x, (A x * Φ (u x) + C x) * ψ x ∂riemannianVolume I M := fun ψ ↦ by
    rw [hw ψ]
    refine integral_congr_ae ?_
    filter_upwards [hwu] with x hx
    rw [hx]
  obtain ⟨hu_sm, hwu', hΔ⟩ :=
    contMDiff_and_eq_ofSmooth_of_dirichletForm_eq_semilinear hE hA hC hΦ hu_cont hwu hw'
  exact ⟨⟨u, hu_sm⟩, hwu', hΔ⟩

end Semilinear

end SobolevH1

end TauCeti.Manifold
