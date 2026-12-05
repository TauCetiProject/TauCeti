/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Geometry.Manifold.ContMDiff.LocalRepresentative
import TauCeti.Geometry.Manifold.Riemannian.Poisson
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Interior elliptic regularity on the Sobolev space `H¹(M)`

Let `M` be a closed manifold equipped with a Riemannian metric, its Riemannian volume `dV`, and the
Sobolev space `H¹(M)` (`TauCeti.Manifold.SobolevH1`). Using the local coordinate divergence-form
representation of `TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart`, this file
transfers Euclidean interior regularity to `H¹(M)` for linear elliptic equations:

* **De Giorgi continuity**
  (`TauCeti.Manifold.SobolevH1.exists_continuous_ae_eq_of_dirichletForm_eq`):
  for a continuous Riemannian metric and a forcing `f ∈ Lʳ(M)` with `r ≥ 2` and `r > dim M / 2`,
  every weak solution `w ∈ H¹(M)` of `Δ⁺w = f` agrees almost everywhere with a continuous function
  on `M`.
* **Weak-to-classical equation for smooth representatives**
  (`TauCeti.Manifold.SobolevH1.eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq`):
  for a `C¹` metric and continuous forcing `f`, a weak solution agreeing almost everywhere with a
  smooth function `u` equals `ofSmooth u` and satisfies `Δ⁺u = f` pointwise everywhere.
* **Linear `C^∞` regularity in every dimension**
  (`SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq`):
  if the metric, a potential `V` and a forcing `f` are smooth, every weak solution `w ∈ H¹(M)` of
  `Δ⁺w + V w = f` is a smooth function solving the equation classically. In coordinates the
  potential becomes the mass term of a divergence-form operator with smooth coefficients, to which
  Euclidean interior smoothness
  (`TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq_of_contDiffOn`) applies. In particular
  weak eigenfunctions of `Δ⁺` are smooth
  (`SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_mul_of_dirichletForm_eq_mul`). With
  the weak Poisson theory of `TauCeti.Geometry.Manifold.Riemannian.Poisson` this solves `Δ⁺u = f`
  with `u` smooth for every smooth `f` of integral zero
  (`TauCeti.Manifold.SobolevH1.exists_neg_laplaceBeltrami_eq`). For a smooth `1`-form `a` on a
  closed four-manifold, this is the scalar equation `Δ⁺ξ = d*a / 2` of the global Coulomb gauge
  `d*(a - 2 dξ) = 0`.

Local continuous or smooth representatives constructed in charts are glued to a global one by
`TauCeti.exists_contMDiff_ae_eq_of_locally`, since the Riemannian volume charges every nonempty
open set (`TauCeti.isOpenPosMeasure_riemannianVolume`). A smooth representative solves the equation
classically: by Green's identity, `Δ⁺u - f` is continuous and orthogonal to every smooth function,
hence zero (`ae_eq_zero_of_integral_contMDiff_smul_eq_zero`).

Interior `H²` regularity and its a priori estimate live in
`TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.H2`, and the semilinear `C^∞` bootstrap in
dimension at most three lives in
`TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Semilinear`.

## Main results

* `TauCeti.Manifold.SobolevH1.exists_continuous_ae_eq_of_dirichletForm_eq`: De Giorgi continuity of
  weak solutions of `Δ⁺w = f` for `f ∈ Lʳ(M)`, `r ≥ 2`, `r > dim M / 2`.
* `TauCeti.Manifold.SobolevH1.eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq`: a weak
  solution agreeing almost everywhere with a smooth function `u` is `ofSmooth u`, and `u` solves
  `Δ⁺u = f` everywhere.
* `SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq`:
  a weak solution of `Δ⁺w + V w = f` with smooth `V` and `f` is a smooth classical solution, in
  every dimension.
* `SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_mul_of_dirichletForm_eq_mul`:
  a weak solution of `Δ⁺w = μ w` is a smooth classical eigenfunction.
* `TauCeti.Manifold.SobolevH1.exists_neg_laplaceBeltrami_eq`: a smooth `f` of integral zero is
  `Δ⁺u` for a smooth `u` of integral zero.

## References

* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), §3.7.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society (2010),
  §6.3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), Chapter 8.

## Attribution

Adapted from the chart bridge, De Giorgi continuity and semilinear bootstrap of
[TauCetiProject/TauCeti#40536](https://github.com/TauCetiProject/TauCeti/pull/40536).
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TauCeti.MeasureTheory
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal
  Topology

noncomputable section

namespace TauCeti.Manifold

namespace SobolevH1

section DeGiorgi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] in
/-- **De Giorgi continuity in a chart.** For `r ≥ 2` with `r > dim M / 2` and `f ∈ Lʳ(M)`, a weak
solution `w ∈ H¹(M)` of `Δ⁺w = f` agrees almost everywhere on the chart neighbourhood of `d` with a
function continuous there. -/
private theorem ChartPDEData.exists_continuousOn_ae_eq [Nonempty (Fin (finrank ℝ E))] {p : M}
    (d : ChartPDEData (I := I) p) {r : ℝ≥0} (hr : 2 ≤ r) (hrn : (finrank ℝ E : ℝ) < 2 * r)
    {f : M → ℝ} (hf : MemLp f r (riemannianVolume I M)) {w : SobolevH1 I M}
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯,
      dirichletForm w (ofSmooth φ) = ∫ x, f x * φ x ∂riemannianVolume I M) :
    ∃ g : M → ℝ, ContinuousOn g (chartNbhd (I := I) p d.Ω) ∧
      toLp w =ᵐ[(riemannianVolume I M).restrict (chartNbhd (I := I) p d.Ω)] g := by
  -- In coordinates `w` solves a divergence-form equation with forcing `ρ · (f ∘ ψ) ∈ Lʳ`.
  have hF_memLp := d.memLp_chartWeighted hf
  have hcont_rep : ContinuousOn (preciseRepresentative volume (W1p.value (d.T w))) d.Ω :=
    PDE.continuousOn_preciseRepresentative_of_forall_memLp hr (by simpa using hrn) d.hell
      d.ha_meas (fun L _ hLΩ ↦ hF_memLp.mono_measure (Measure.restrict_mono hLΩ le_rfl))
      fun φ ↦ by
        obtain ⟨Φ, hD, hI⟩ := d.htest φ
        exact (hD w).symm.trans ((hw Φ).trans ((hI f).trans (by simp_rw [← chartWeighted_apply])))
  -- The precise representative, read back on `M`, is the continuous representative.
  let g : M → ℝ := fun x ↦ preciseRepresentative volume (W1p.value (d.T w))
    (coordEquiv E (extChartAt I p x))
  refine ⟨g, ?_, (ae_eq_restrict_chart_iff p d.hΩt).2 ?_⟩
  · exact hcont_rep.comp ((coordEquiv E).continuous.continuousOn.comp
      ((continuousOn_extChartAt p).mono (chartNbhd_subset_source p d.Ω)) (mapsTo_univ _ _))
      (mapsTo_coordEquiv_extChartAt_chartNbhd p d.Ω)
  · filter_upwards [ae_restrict_mem d.Ω.isOpen.measurableSet,
      (d.hTv w).symm, W1p.ae_eq_preciseRepresentative (d.T w)] with y hy h1 h2
    have hψg : g (chartInvMap (I := I) p y) =
        preciseRepresentative volume (W1p.value (d.T w)) y := by
      dsimp only [g]
      rw [chartInvMap_apply, (extChartAt I p).right_inv (d.hΩt hy), (coordEquiv E).apply_symm_apply]
    rw [h1, h2, hψg]

/-- **De Giorgi continuity on `H¹(M)`.** Let `M` be a closed smooth manifold with a continuous
Riemannian metric, let `r ≥ 2` with `r > dim M / 2`, and let `f ∈ Lʳ(M)`. Every `w ∈ H¹(M)`
solving `D(w, φ) = ∫ f φ dV` against all smooth functions `φ` agrees `riemannianVolume`-almost
everywhere with a continuous function on `M`. -/
theorem exists_continuous_ae_eq_of_dirichletForm_eq {r : ℝ≥0} (hr : 2 ≤ r)
    (hrn : (finrank ℝ E : ℝ) < 2 * r) {f : M → ℝ} (hf : MemLp f r (riemannianVolume I M))
    {w : SobolevH1 I M}
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯,
      dirichletForm w (ofSmooth φ) = ∫ x, f x * φ x ∂riemannianVolume I M) :
    ∃ u : M → ℝ, Continuous u ∧ toLp w =ᵐ[riemannianVolume I M] u := by
  -- In dimension zero, every chart source is a singleton, so `M` is discrete.
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hdim | hdim
  · have : Subsingleton E := finrank_zero_iff.1 hdim
    have : Subsingleton H := I.injective.subsingleton
    have : DiscreteTopology M := ChartedSpace.discreteTopology H M
    exact ⟨toLp w, continuous_of_discreteTopology, Filter.EventuallyEq.rfl⟩
  have : Nonempty (Fin (finrank ℝ E)) := Fin.pos_iff_nonempty.1 hdim
  -- Glue the continuous representatives found in charts.
  obtain ⟨u, hu, hwu⟩ := exists_contMDiff_ae_eq_of_locally (I := I) (I' := 𝓘(ℝ)) (n := 0)
    (μ := riemannianVolume I M) (u := (toLp w : M → ℝ)) fun p ↦ by
      obtain ⟨d⟩ := nonempty_chartPDEData (I := I) p
      obtain ⟨g, hg, hwg⟩ := d.exists_continuousOn_ae_eq hr hrn hf hw
      exact ⟨_, (isOpen_chartNbhd p d.Ω).mem_nhds (mem_chartNbhd_self p d.hpΩ), g,
        contMDiffOn_zero_iff.2 hg, hwg⟩
  exact ⟨u, contMDiff_zero_iff.1 hu, hwu⟩

end DeGiorgi

section SmoothRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section C1

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

local instance instIsContinuousRiemannianBundleOfContMDiffOne :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- If `w ∈ H¹(M)` agrees almost everywhere with a smooth function `u` and solves `D(w, φ) = ∫ f φ`
for a continuous function `f`, then `w = ofSmooth u` and `-laplaceBeltrami I u x = f x` holds
pointwise everywhere on `M`. -/
theorem eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq
    {w : SobolevH1 I M} {u : C^∞⟮I, M; ℝ⟯} {f : M → ℝ} (hf : Continuous f)
    (hwu : toLp w =ᵐ[riemannianVolume I M] u)
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯,
      dirichletForm w (ofSmooth φ) = ∫ x, f x * φ x ∂riemannianVolume I M) :
    w = ofSmooth u ∧ ∀ x, -laplaceBeltrami I u x = f x := by
  have hw_eq : w = ofSmooth u := toLp_ae_eq_iff_eq_ofSmooth.1 hwu
  refine ⟨hw_eq, fun x ↦ sub_eq_zero.1 ?_⟩
  have hΔ_cont : Continuous (-laplaceBeltrami I u) :=
    (continuous_laplaceBeltrami (u.contMDiff.of_le (by simp))).neg
  have hdiff_cont : Continuous fun y ↦ -laplaceBeltrami I u y - f y := hΔ_cont.sub hf
  -- Green's identity turns the weak equation into orthogonality of `-Δu - f` to every smooth `φ`.
  have horth (φ : C^∞⟮I, M; ℝ⟯) :
      ∫ y, φ y • (-laplaceBeltrami I u y - f y) ∂riemannianVolume I M = 0 := by
    have h1 := hw φ
    rw [hw_eq, dirichletForm_comm, dirichletForm_ofSmooth_right] at h1
    have h2 : ∫ y, toLp (ofSmooth φ) y * -laplaceBeltrami I u y ∂riemannianVolume I M =
        ∫ y, φ y * -laplaceBeltrami I u y ∂riemannianVolume I M :=
      integral_congr_ae ((toLp_ofSmooth_ae_eq φ).mono fun y hy ↦ congrArg (· * _) hy)
    have hint1 : Integrable (fun y ↦ φ y * -laplaceBeltrami I u y) (riemannianVolume I M) :=
      ((map_continuous φ).mul hΔ_cont).integrable_of_compactSpace
    have hint2 : Integrable (fun y ↦ φ y * f y) (riemannianVolume I M) :=
      ((map_continuous φ).mul hf).integrable_of_compactSpace
    simp_rw [smul_eq_mul, mul_sub]
    rw [integral_sub hint1 hint2, ← h2, h1, sub_eq_zero]
    simp_rw [mul_comm]
  -- A continuous function orthogonal to every smooth function vanishes almost everywhere, hence
  -- everywhere since the Riemannian volume charges every nonempty open set.
  have hzero : (fun y ↦ -laplaceBeltrami I u y - f y) =ᵐ[riemannianVolume I M] 0 :=
    ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hdiff_cont.locallyIntegrable
      fun φ hφ _ ↦ horth ⟨φ, hφ⟩
  exact congrFun (Measure.eq_of_ae_eq hzero hdiff_cont continuous_zero) x

end C1

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instIsContinuousRiemannianBundleOfContMDiffInfty :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

omit [I.Boundaryless] [T2Space M] in
/-- **Smoothness in a chart for `Δ⁺ + V`.** If `w ∈ H¹(M)` weakly solves `Δ⁺w + V w = f` with
smooth `V` and `f`, then its reading in the coordinates of the chart data `d` agrees almost
everywhere with a function smooth on the coordinate domain. -/
private theorem ChartPDEData.exists_contDiffOn_ae_eq_of_dirichletForm_add_eq {p : M}
    (d : ChartPDEData (I := I) p) {V f : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) ∞ V)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {w : SobolevH1 I M}
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) +
        ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
      ∫ x, f x * φ x ∂riemannianVolume I M) :
    ∃ g : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ, ContDiffOn ℝ ∞ g d.Ω ∧
      (fun y ↦ toLp w (chartInvMap (I := I) p y)) =ᵐ[volume.restrict (d.Ω : Set _)] g := by
  have hψ := contMDiffOn_chartInvMap p d.hΩt
  have hρ := contDiffOn_chartVolumeDensity_chartInvMap p d.hΩt
  have hc_eq : chartWeighted (I := I) p V =
      fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) *
        V (chartInvMap (I := I) p y) := funext (chartWeighted_apply p V)
  have hc : ContDiffOn ℝ ∞ (chartWeighted (I := I) p V) d.Ω :=
    hc_eq ▸ hρ.mul (hV.comp_contMDiffOn hψ).contDiffOn
  -- The forcing `ρ (f ∘ ψ)` lies in every `W^{k,2}` near each point of the coordinate domain.
  have hF_eq : chartWeighted (I := I) p f =
      fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) *
        f (chartInvMap (I := I) p y) := funext (chartWeighted_apply p f)
  have hF : ContDiffOn ℝ ∞ (chartWeighted (I := I) p f) d.Ω :=
    hF_eq ▸ hρ.mul (hf.comp_contMDiffOn hψ).contDiffOn
  have hFk : ∀ x ∈ d.Ω, ∃ U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))), x ∈ U ∧
      ∀ k, ∃ Fk : Wkp volume U 2 k,
        (Wkp.value k Fk : _ → ℝ) =ᵐ[volume.restrict (U : Set _)] chartWeighted (I := I) p f :=
    fun x hx ↦ by
      obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (d.Ω.isOpen.mem_nhds hx)
      exact ⟨⟨ball x r, isOpen_ball⟩, mem_ball_self hr, fun k ↦
        Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k d.Ω.isOpen
          (hF.of_le (by exact_mod_cast le_top)) (isCompact_closedBall x r) ball_subset_closedBall
          hrΩ⟩
  obtain ⟨g, hg, hug⟩ := d.hell.exists_contDiffOn_ae_eq_of_contDiffOn
    (contDiffOn_chartMatrix p d.hΩt) contDiffOn_const hc hFk
    (d.energyFormH1_eq_setIntegral_of_dirichletForm_add_eq hV.continuous
      (hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hw)
  exact ⟨g, hg, (d.hTv w).symm.trans hug⟩

/-- **Weak solutions of `Δ⁺w + V w = f` are smooth.** Let `M` be a closed smooth Riemannian
manifold, of any dimension, and let the potential `V` and the forcing `f` be smooth on `M`. If
`w ∈ H¹(M)` solves `D(w, φ) + ∫ V w φ dV = ∫ f φ dV` against every smooth function `φ`, then `w`
is a smooth function `u`, and `-laplaceBeltrami I u x + V x * u x = f x` holds everywhere on `M`. -/
theorem exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq
    {V f : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hf : ContMDiff I 𝓘(ℝ) ∞ f) {w : SobolevH1 I M}
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) +
        ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
      ∫ x, f x * φ x ∂riemannianVolume I M) :
    ∃ u : C^∞⟮I, M; ℝ⟯, w = ofSmooth u ∧ ∀ x, -laplaceBeltrami I u x + V x * u x = f x := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  -- Glue the smooth representatives found in charts.
  obtain ⟨u, hu, hwu⟩ := exists_contMDiff_ae_eq_of_locally (I := I) (I' := 𝓘(ℝ)) (n := ∞)
    (μ := riemannianVolume I M) (u := (toLp w : M → ℝ)) fun p ↦ by
      obtain ⟨d⟩ := nonempty_chartPDEData (I := I) p
      obtain ⟨g, hg, hwg⟩ := d.exists_contDiffOn_ae_eq_of_dirichletForm_add_eq hV hf hw
      refine ⟨_, (isOpen_chartNbhd p d.Ω).mem_nhds (mem_chartNbhd_self p d.hpΩ),
        fun x ↦ g (coordEquiv E (extChartAt I p x)), contMDiffOn_comp_coordEquiv_extChartAt p hg,
        (ae_eq_restrict_chart_iff p d.hΩt).2 ?_⟩
      filter_upwards [ae_restrict_mem d.Ω.isOpen.measurableSet, hwg] with y hy hgy
      rw [chartInvMap_apply] at hgy ⊢
      rw [(extChartAt I p).right_inv (d.hΩt hy), (coordEquiv E).apply_symm_apply]
      exact hgy
  let u' : C^∞⟮I, M; ℝ⟯ := ⟨u, hu⟩
  -- With `w = u`, the potential term moves to the forcing `f - V u`, which is continuous.
  have hw' : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) =
      ∫ x, (f x - V x * u' x) * φ x ∂riemannianVolume I M := fun φ ↦ by
    have hVu : ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
        ∫ x, V x * u' x * φ x ∂riemannianVolume I M :=
      integral_congr_ae (hwu.mono fun x hx ↦ by simp only [u', ContMDiffMap.coeFn_mk, hx])
    have hfφ : Integrable (fun x ↦ f x * φ x) (riemannianVolume I M) :=
      (hf.continuous.mul (map_continuous φ)).integrable_of_compactSpace
    have hVuφ : Integrable (fun x ↦ V x * u' x * φ x) (riemannianVolume I M) :=
      ((hV.continuous.mul (map_continuous u')).mul (map_continuous φ)).integrable_of_compactSpace
    rw [eq_sub_of_add_eq (hw φ), hVu, ← integral_sub hfφ hVuφ]
    simp_rw [sub_mul]
  obtain ⟨hwu', hΔ⟩ := eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq (u := u')
    (hf.continuous.sub (hV.continuous.mul (map_continuous u'))) hwu hw'
  refine ⟨u', hwu', fun x ↦ ?_⟩
  have h := hΔ x
  simp only [Pi.sub_apply, Pi.mul_apply] at h
  linarith

/-- **Eigenfunctions of `Δ⁺` are smooth.** Let `M` be a closed smooth Riemannian manifold, of any
dimension. If `w ∈ H¹(M)` solves `D(w, φ) = μ ∫ w φ dV` against every smooth function `φ`, for
instance if `D(w, v) = μ ⟪w, v⟫_{L²}` for every `v ∈ H¹(M)`, then `w` is a smooth function `u`
with `-laplaceBeltrami I u = μ u` everywhere on `M`. -/
theorem exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_mul_of_dirichletForm_eq_mul
    {μ : ℝ} {w : SobolevH1 I M}
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯,
      dirichletForm w (ofSmooth φ) = μ * ∫ x, toLp w x * φ x ∂riemannianVolume I M) :
    ∃ u : C^∞⟮I, M; ℝ⟯, w = ofSmooth u ∧ ∀ x, -laplaceBeltrami I u x = μ * u x := by
  obtain ⟨u, hwu, hΔ⟩ :=
    exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq
      (V := fun _ ↦ -μ) (f := 0) contMDiff_const contMDiff_const fun φ ↦ by
        rw [hw φ]
        simp only [Pi.zero_apply, zero_mul, integral_zero, neg_mul, mul_assoc, integral_neg,
          integral_const_mul, add_neg_cancel]
  refine ⟨u, hwu, fun x ↦ ?_⟩
  have h := hΔ x
  simp only [Pi.zero_apply] at h
  linarith

/-- **The smooth Poisson equation on a closed manifold.** On a closed connected manifold of any
dimension with a smooth Riemannian metric, every smooth function `f` of integral zero is `Δ⁺u` for
a smooth function `u` of integral zero. -/
theorem exists_neg_laplaceBeltrami_eq [PreconnectedSpace M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∫ x, f x ∂riemannianVolume I M = 0) :
    ∃ u : C^∞⟮I, M; ℝ⟯, ∫ x, u x ∂riemannianVolume I M = 0 ∧
      ∀ x, -laplaceBeltrami I u x = f x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hf2 : MemLp f 2 (riemannianVolume I M) :=
    hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨w, hw₀, hw⟩ := (existsUnique_dirichletForm_eq (hf2.toLp f)
    ((integral_congr_ae hf2.coeFn_toLp).trans hf₀)).exists
  obtain ⟨u, rfl, hu⟩ :=
    exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq (V := 0)
      contMDiff_const hf (w := w) fun φ ↦ by
        rw [hw, integral_congr_ae ((hf2.coeFn_toLp.mul (toLp_ofSmooth_ae_eq φ)).mono
          fun x hx ↦ by simpa only [Pi.mul_apply] using hx)]
        simp
  exact ⟨u, (integral_congr_ae (toLp_ofSmooth_ae_eq u)).symm.trans hw₀,
    fun x ↦ by simpa using hu x⟩

end SmoothRegularity

end SobolevH1

end TauCeti.Manifold
