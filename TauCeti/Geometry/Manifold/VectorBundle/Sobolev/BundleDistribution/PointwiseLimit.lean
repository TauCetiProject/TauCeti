/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.SobolevPairing

/-!
# Pointwise limits of smooth sections which converge in a Sobolev space

Let `V` be a smooth vector bundle over a compact manifold and `s ≥ 0`. If smooth sections `σ n`
converge in `H^s(V)` to `u`, and pointwise to a smooth section `ζ`, then `u = ζ`
(`TauCeti.SquareChartPartition.eq_ofContMDiffSection_of_tendsto`). No bound on the `σ n` is
assumed. The same holds for series
(`TauCeti.SquareChartPartition.eq_ofContMDiffSection_of_hasSum`), which computes on smooth sections
an operator given by a power series, from the sum of the series in each fibre.

The proof uses the `L²` inner product for auxiliary Riemannian metrics on `V` and on the base, which
is continuous on `H^s`. With `w = u - ζ` and `d n = σ n - ζ`, Fatou's lemma gives
`‖d n‖² ≤ lim_m ‖d n - d m‖² = ‖d n - w‖²` for each `n`, and `n → ∞` gives `‖w‖² ≤ 0`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace TauCeti.SquareChartPartition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {s : ℝ}

/-- **Fatou's lemma for the `L²` pairing.** If smooth sections `d n` converge pointwise to `0` and
in `H^s`, `s ≥ 0`, to `w`, then `‖d n‖² ≤ ‖d n - w‖²` in `L²`. -/
private theorem sobolevMetricPairing_self_le_of_tendsto
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [MeasurableSpace M] [BorelSpace M] (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (h : 0 ≤ s + s) {d : ℕ → Cₛ^∞⟮𝓘(ℝ, E); F, V⟯} {w : B.sobolevSpace s}
    (hw : Tendsto (fun n ↦ B.ofContMDiffSection s (d n)) atTop (𝓝 w))
    (hd : ∀ x, Tendsto (fun n ↦ d n x) atTop (𝓝 0)) (n : ℕ) :
    B.sobolevMetricPairing B g h (B.ofContMDiffSection s (d n)) (B.ofContMDiffSection s (d n)) ≤
      B.sobolevMetricPairing B g h (B.ofContMDiffSection s (d n) - w)
        (B.ofContMDiffSection s (d n) - w) := by
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V := Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  -- `g.inner` is the inner product of the fibres.
  have hg (x : M) (v : V x) : g.inner x v v = inner ℝ v v := rfl
  have hcont (σ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) : Continuous fun x ↦ g.inner x (σ x) (σ x) :=
    σ.contMDiff.continuous.inner_bundle σ.contMDiff.continuous
  have hnn (x : M) (v : V x) : 0 ≤ g.inner x v v := (hg x v).symm ▸ real_inner_self_nonneg
  have hpair (σ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
      ENNReal.ofReal (B.sobolevMetricPairing B g h (B.ofContMDiffSection s σ)
        (B.ofContMDiffSection s σ)) =
      ∫⁻ x, ENNReal.ofReal (g.inner x (σ x) (σ x)) ∂riemannianVolume 𝓘(ℝ, E) M := by
    rw [sobolevMetricPairing_ofContMDiffSection]
    exact ofReal_integral_eq_lintegral_ofReal
      ((hcont σ).integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall fun x ↦ hnn x _)
  have hlim : Tendsto (fun m ↦ ENNReal.ofReal (B.sobolevMetricPairing B g h
      (B.ofContMDiffSection s (d n - d m)) (B.ofContMDiffSection s (d n - d m)))) atTop
      (𝓝 (ENNReal.ofReal (B.sobolevMetricPairing B g h (B.ofContMDiffSection s (d n) - w)
        (B.ofContMDiffSection s (d n) - w)))) := by
    have hc : Continuous fun v ↦ B.sobolevMetricPairing B g h v v := by fun_prop
    simp only [LinearMap.map_sub (B.ofContMDiffSection s)]
    exact ((ENNReal.continuous_ofReal.comp hc).tendsto _).comp (hw.const_sub _)
  refine (ENNReal.ofReal_le_ofReal_iff (B.sobolevMetricPairing_self_nonneg g h _)).1 ?_
  rw [hpair, ← hlim.liminf_eq]
  simp only [hpair]
  refine le_trans (lintegral_mono fun x ↦ ?_) (lintegral_liminf_le fun m ↦
    (hcont (d n - d m)).measurable.ennreal_ofReal)
  have hx : Tendsto (fun m ↦ ENNReal.ofReal (g.inner x ((d n - d m) x) ((d n - d m) x))) atTop
      (𝓝 (ENNReal.ofReal (g.inner x (d n x) (d n x)))) := by
    have hsub : Tendsto (fun m ↦ (d n - d m) x) atTop (𝓝 (d n x)) := by
      simpa using (hd x).const_sub (d n x)
    simp only [hg]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hsub.inner hsub)
  exact hx.liminf_eq.ge

/-- **Pointwise limits determine limits in `H^s`.** Let `V` be a smooth vector bundle over a compact
manifold and `s ≥ 0`. If smooth sections `σ n` converge to `u` in `H^s(V)` and pointwise to a smooth
section `ζ`, then `u` is the class of `ζ`. -/
theorem eq_ofContMDiffSection_of_tendsto (hs : 0 ≤ s) {σ : ℕ → Cₛ^∞⟮𝓘(ℝ, E); F, V⟯}
    {ζ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯} {u : B.sobolevSpace s}
    (hu : Tendsto (fun n ↦ B.ofContMDiffSection s (σ n)) atTop (𝓝 u))
    (hζ : ∀ x, Tendsto (fun n ↦ σ n x) atTop (𝓝 (ζ x))) : u = B.ofContMDiffSection s ζ := by
  obtain ⟨gM⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨gM.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle gM
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := ⊤) (F := F) (E := V)
  borelize M
  have h : 0 ≤ s + s := add_nonneg hs hs
  have hw : Tendsto (fun n ↦ B.ofContMDiffSection s (σ n - ζ)) atTop
      (𝓝 (u - B.ofContMDiffSection s ζ)) := by
    simpa only [map_sub] using hu.sub_const _
  have hle := B.sobolevMetricPairing_self_le_of_tendsto g h hw fun x ↦ by
    simpa using (hζ x).sub_const (ζ x)
  have hc : Continuous fun v ↦ B.sobolevMetricPairing B g h v v := by fun_prop
  have hlim := le_of_tendsto_of_tendsto' ((hc.tendsto _).comp hw)
    ((hc.tendsto _).comp (hw.sub_const (u - B.ofContMDiffSection s ζ))) hle
  refine sub_eq_zero.1 ((B.sobolevMetricPairing_self_eq_zero_iff g h).1 (le_antisymm ?_
    (B.sobolevMetricPairing_self_nonneg g h _)))
  simpa using hlim

/-- **Fibrewise sums determine sums in `H^s`.** Let `V` be a smooth vector bundle over a compact
manifold and `s ≥ 0`. If a series of smooth sections converges to `u` in `H^s(V)` and pointwise to a
smooth section `ζ`, then `u` is the class of `ζ`. -/
theorem eq_ofContMDiffSection_of_hasSum (hs : 0 ≤ s) {σ : ℕ → Cₛ^∞⟮𝓘(ℝ, E); F, V⟯}
    {ζ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯} {u : B.sobolevSpace s}
    (hu : HasSum (fun n ↦ B.ofContMDiffSection s (σ n)) u)
    (hζ : ∀ x, HasSum (fun n ↦ σ n x) (ζ x)) : u = B.ofContMDiffSection s ζ :=
  B.eq_ofContMDiffSection_of_tendsto hs (σ := fun n ↦ ∑ i ∈ Finset.range n, σ i)
    (by simpa only [map_sum] using hu.tendsto_sum_nat) fun x ↦ by
      simpa only [ContMDiffSection.coe_sum, Finset.sum_apply] using (hζ x).tendsto_sum_nat

end TauCeti.SquareChartPartition
