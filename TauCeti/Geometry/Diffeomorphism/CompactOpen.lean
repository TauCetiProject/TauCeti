/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Topology.CompactOpen
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Geometry.Manifold.Diffeomorph.Extend.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Compact-open comparison for diffeomorphisms

For a compact source, forgetting differentiability maps diffeomorphisms continuously and
injectively into the continuous maps with the compact-open topology. These two facts are the
compositions of `Diffeomorph.continuous_toContMDiffMap` with
`ContMDiffMap.forgetManifoldWeakWhitney`, and of the corresponding injectivity statements.
This file determines when the forgetful map is a topological embedding.

For compact source manifolds and discrete targets, both the weak Whitney topology and the
topology induced from compact-open maps are discrete, although for different reasons. In positive
dimension, compactly supported
oscillations in a chart converge to the identity in the compact-open topology while their first
derivatives at the chart centre stay away from the derivative of the identity. Hence the
forgetful map is not an embedding, already at differentiability order one.

The forgetful map itself is written `f.toContMDiffMap.toContinuousMap`; no new wrapper is
introduced for it.
-/

public section

open Filter Set Topology
open scoped Manifold ContDiff NNReal TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

section Zero

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

variable [CompactSpace M] [IsManifold I n M] [IsManifold J n N] [DiscreteTopology N]

omit [CompactSpace M] [IsManifold I n M] [IsManifold J n N] [DiscreteTopology N] in
private theorem forgetCO_injective :
    Function.Injective (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.toContMDiffMap.toContinuousMap) :=
  fun _ _ h ↦ Diffeomorph.toContMDiffMap_injective
    (ContMDiffMap.ext fun x ↦ DFunLike.congr_fun h x)

/-- On diffeomorphisms with compact source and discrete target, the weak Whitney topology is
discrete. -/
theorem discreteTopology_weakWhitney :
    DiscreteTopology (M ≃ₘ^n⟮I, J⟯ N) := by
  cases isEmpty_or_nonempty (M ≃ₘ^n⟮I, J⟯ N)
  · infer_instance
  · obtain ⟨e⟩ := (inferInstance : Nonempty (M ≃ₘ^n⟮I, J⟯ N))
    let _ : DiscreteTopology M := e.toHomeomorph.symm.discreteTopology
    let _ : Finite M := finite_of_compact_of_discrete
    let _ : Finite (M ≃ₘ^n⟮I, J⟯ N) :=
      Finite.of_injective (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.toEquiv)
        Diffeomorph.toEquiv_injective
    infer_instance

omit [IsManifold I n M] [IsManifold J n N] in
/-- The topology induced by compact-open maps is discrete on diffeomorphisms with compact
source and discrete target. -/
theorem discreteTopology_compactOpen_induced :
    @DiscreteTopology (M ≃ₘ^n⟮I, J⟯ N)
      (.induced (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.toContMDiffMap.toContinuousMap)
        ContinuousMap.compactOpen) := by
  let _ : TopologicalSpace (M ≃ₘ^n⟮I, J⟯ N) :=
    .induced (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.toContMDiffMap.toContinuousMap)
      ContinuousMap.compactOpen
  exact (forgetCO_injective.isEmbedding_induced).discreteTopology

/-- The forgetful map is an embedding on diffeomorphisms with compact source and discrete target. -/
theorem isEmbedding_toContinuousMap_of_discrete :
    Topology.IsEmbedding (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.toContMDiffMap.toContinuousMap) := by
  have h₁ := discreteTopology_weakWhitney (I := I) (J := J) (M := M) (N := N) (n := n)
  have h₂ := discreteTopology_compactOpen_induced (I := I) (J := J) (M := M) (N := N) (n := n)
  refine ⟨⟨?_⟩, forgetCO_injective⟩
  exact h₁.eq_bot.trans h₂.eq_bot.symm

omit [DiscreteTopology N] in
/-- On compact manifolds with zero-dimensional models, the forgetful map is an embedding. -/
theorem isEmbedding_toContinuousMap_of_subsingleton [Subsingleton E] [Subsingleton E'] :
    Topology.IsEmbedding (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.toContMDiffMap.toContinuousMap) := by
  let _ : DiscreteTopology M := I.discreteTopology M
  let _ : DiscreteTopology N := J.discreteTopology N
  exact isEmbedding_toContinuousMap_of_discrete

end Zero

private noncomputable def oscillationCoordinate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ε : ℝ) (ℓ : E →L[ℝ] ℝ) (y : E) : E → ℝ :=
  (fun _ : E ↦ ε⁻¹) • fun z : E ↦ ℓ (z - y)

private noncomputable def oscillationMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c ε : ℝ) (ρ : E → ℝ) (ℓ : E →L[ℝ] ℝ) (v y z : E) : E :=
  z + (c * ε * ρ z * Real.sin (oscillationCoordinate ε ℓ y z)) • v

private theorem contDiff_oscillationMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {c ε : ℝ} {ρ : E → ℝ} (hρ : ContDiff ℝ n ρ)
    (ℓ : E →L[ℝ] ℝ) (v y : E) :
    ContDiff ℝ n (oscillationMap c ε ρ ℓ v y) := by
  have hq : ContDiff ℝ n (oscillationCoordinate ε ℓ y) := by
    simpa only [oscillationCoordinate, Function.comp_def, Pi.smul_apply, id_eq] using
      (contDiff_const (c := ε⁻¹)).smul (ℓ.contDiff.comp (contDiff_id.sub contDiff_const))
  have ha : ContDiff ℝ n (fun z : E ↦ c * ε * ρ z) := by
    simpa only [mul_assoc] using (contDiff_const (c := c)).mul
      ((contDiff_const (c := ε)).mul hρ)
  exact contDiff_id.add ((ha.mul (Real.contDiff_sin.comp hq)).smul contDiff_const)

private theorem hasFDerivAt_oscillationMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c ε : ℝ} {ρ : E → ℝ} (hρ : Differentiable ℝ ρ) (ℓ : E →L[ℝ] ℝ) (v y z : E) :
    HasFDerivAt (oscillationMap c ε ρ ℓ v y)
      (ContinuousLinearMap.id ℝ E +
        (((c * ε * ρ z) • Real.cos (oscillationCoordinate ε ℓ y z) • (ε⁻¹ • ℓ) +
          Real.sin (oscillationCoordinate ε ℓ y z) • (c * ε) • fderiv ℝ ρ z).smulRight v)) z := by
  have hq : HasFDerivAt (oscillationCoordinate ε ℓ y) (ε⁻¹ • ℓ) z := by
    convert (ℓ.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)).const_smul ε⁻¹ using 1
    · ext x
      simp only [oscillationCoordinate, Pi.smul_apply, Pi.mul_apply, Function.comp_apply, id_eq,
        smul_eq_mul]
    · simp only [ContinuousLinearMap.comp_id]
  have hs : HasFDerivAt (fun w : E ↦ Real.sin (oscillationCoordinate ε ℓ y w))
      (Real.cos (oscillationCoordinate ε ℓ y z) • (ε⁻¹ • ℓ)) z := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_sin (oscillationCoordinate ε ℓ y z)).comp_hasFDerivAt z hq
  have ha : HasFDerivAt (fun w : E ↦ c * ε * ρ w) ((c * ε) • fderiv ℝ ρ z) z :=
    (hρ z).hasFDerivAt.const_mul (c * ε)
  have hp := (ha.mul hs).smul_const v
  exact (hasFDerivAt_id z).add hp

private theorem abs_oscillation_cos_le {E : Type*} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    {ρ : E → ℝ} (hρ01 : ∀ z, ρ z ∈ Icc (0 : ℝ) 1) (z : E) (a : ℝ) :
    |(c * ε * ρ z) * Real.cos a| ≤ c * ε := by
  have hcε : 0 < c * ε := mul_pos hc hε
  simp only [abs_mul, abs_of_pos hcε]
  have hρabs : |ρ z| ≤ 1 := by
    rw [abs_of_nonneg (hρ01 z).1]
    exact (hρ01 z).2
  have hrc : |ρ z * Real.cos a| ≤ 1 := by
    rw [abs_mul]
    nlinarith [hρabs, abs_nonneg (ρ z), abs_nonneg (Real.cos a),
      Real.abs_cos_le_one a]
  simpa only [abs_mul, mul_assoc] using
    (mul_le_mul_of_nonneg_left hrc hcε.le).trans_eq (mul_one _)

private theorem norm_fderiv_oscillationMap_sub_id_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c ε B : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρ01 : ∀ z, ρ z ∈ Icc (0 : ℝ) 1)
    (hB : ∀ z, ‖fderiv ℝ ρ z‖ ≤ B) (ℓ : E →L[ℝ] ℝ) (v y z : E) :
    ‖fderiv ℝ (oscillationMap c ε ρ ℓ v y) z - ContinuousLinearMap.id ℝ E‖ ≤
      c * (B + ‖ℓ‖) * ‖v‖ := by
  have hcε : 0 < c * ε := mul_pos hc hε
  have hεinv : 0 < ε⁻¹ := inv_pos.2 hε
  have hfirst : |(c * ε * ρ z) * Real.cos (oscillationCoordinate ε ℓ y z)| *
      ‖ε⁻¹ • ℓ‖ * ‖v‖ ≤ c * ‖ℓ‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεinv]
    calc
      _ ≤ (c * ε) * (ε⁻¹ * ‖ℓ‖) * ‖v‖ := by
        gcongr; exact abs_oscillation_cos_le hc hε hρ01 z _
      _ = _ := by field_simp
  have hsecond : |Real.sin (oscillationCoordinate ε ℓ y z)| *
      ‖(c * ε) • fderiv ℝ ρ z‖ * ‖v‖ ≤ c * ε * B * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcε]
    calc
      _ ≤ 1 * (c * ε * B) * ‖v‖ := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact hB z
      _ = _ := by ring
  rw [(hasFDerivAt_oscillationMap (hρ.differentiable one_ne_zero) ℓ v y z).fderiv,
    add_sub_cancel_left]
  rw [show (((c * ε * ρ z) • Real.cos (oscillationCoordinate ε ℓ y z) • (ε⁻¹ • ℓ) +
      Real.sin (oscillationCoordinate ε ℓ y z) • (c * ε) • fderiv ℝ ρ z).smulRight v) =
    ((c * ε * ρ z) • Real.cos (oscillationCoordinate ε ℓ y z) •
      (ε⁻¹ • ℓ)).smulRight v +
      (Real.sin (oscillationCoordinate ε ℓ y z) •
        (c * ε) • fderiv ℝ ρ z).smulRight v from by ext w; simp [add_smul]]
  calc
    _ ≤ ‖((c * ε * ρ z) • Real.cos (oscillationCoordinate ε ℓ y z) •
          (ε⁻¹ • ℓ)).smulRight v‖ +
        ‖(Real.sin (oscillationCoordinate ε ℓ y z) •
          (c * ε) • fderiv ℝ ρ z).smulRight v‖ := norm_add_le _ _
    _ = |(c * ε * ρ z) * Real.cos (oscillationCoordinate ε ℓ y z)| *
          ‖ε⁻¹ • ℓ‖ * ‖v‖ +
        |Real.sin (oscillationCoordinate ε ℓ y z)| *
          ‖(c * ε) • fderiv ℝ ρ z‖ * ‖v‖ := by
      simp only [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
        abs_mul, mul_assoc]
    _ ≤ c * ‖ℓ‖ * ‖v‖ + c * ε * B * ‖v‖ := add_le_add hfirst hsecond
    _ ≤ c * ‖ℓ‖ * ‖v‖ + c * B * ‖v‖ := by
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z)
      have hcεle : c * ε ≤ c := by nlinarith
      gcongr
    _ = c * (B + ‖ℓ‖) * ‖v‖ := by ring

private theorem hasFDerivAt_oscillationMap_center {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] {c ε : ℝ} {y : E} {ρ : ContDiffBump y}
    (ℓ : E →L[ℝ] ℝ) (v : E) (hε : ε ≠ 0) :
    HasFDerivAt (oscillationMap c ε (ρ : E → ℝ) ℓ v y)
      (ContinuousLinearMap.id ℝ E + c • ℓ.smulRight v) y := by
  have hderiv := hasFDerivAt_oscillationMap (c := c) (ε := ε)
    (ρ := (ρ : E → ℝ)) ((ρ.contDiff (n := 1)).differentiable one_ne_zero) ℓ v y y
  have hρ0 : (ρ : E → ℝ) y = 1 := ρ.one_of_mem_closedBall (by simp [ρ.rIn_pos.le])
  convert hderiv using 1
  ext w
  simp [hρ0, oscillationCoordinate, smul_smul, hε]

private theorem norm_oscillationMap_sub_self_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    {ρ : E → ℝ} (hρ01 : ∀ z, ρ z ∈ Icc (0 : ℝ) 1)
    (ℓ : E →L[ℝ] ℝ) (v y z : E) :
    ‖oscillationMap c ε ρ ℓ v y z - z‖ ≤ c * ε * ‖v‖ := by
  have hcε : 0 < c * ε := mul_pos hc hε
  rw [oscillationMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hrs : |ρ z * Real.sin (oscillationCoordinate ε ℓ y z)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (ρ z), abs_nonneg (Real.sin (oscillationCoordinate ε ℓ y z)),
      abs_of_nonneg (hρ01 z).1, (hρ01 z).2, Real.abs_sin_le_one (oscillationCoordinate ε ℓ y z)]
  simp only [abs_mul, abs_of_pos hcε]
  have h1 : |ρ z * Real.sin (oscillationCoordinate ε ℓ y z)| * ‖v‖ ≤ ‖v‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hrs
  simpa only [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_left h1 hcε.le

private theorem exists_diffeomorph_oscillationMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {c ε B : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {ρ : E → ℝ} (hρ : ContDiff ℝ n ρ) (hρ01 : ∀ z, ρ z ∈ Icc (0 : ℝ) 1)
    (hB : ∀ z, ‖fderiv ℝ ρ z‖ ≤ B) (ℓ : E →L[ℝ] ℝ) (v y : E)
    (hclose : c * (B + ‖ℓ‖) * ‖v‖ < 1) :
    ∃ e : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ∀ z, e z = oscillationMap c ε ρ ℓ v y z := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y)
  let K : ℝ≥0 := ⟨c * (B + ‖ℓ‖) * ‖v‖, by positivity⟩
  apply ContDiff.exists_diffeomorph_apply_eq_of_norm_fderiv_sub_id_le
    (contDiff_oscillationMap hρ ℓ v y) hn (c := K) (by exact_mod_cast hclose)
  intro z
  exact_mod_cast norm_fderiv_oscillationMap_sub_id_le hc hε hε₁ (hρ.of_le hn) hρ01 hB ℓ v y z

private theorem oscillationMap_eq_self_of_notMem_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c ε : ℝ} {ρ : E → ℝ} (ℓ : E →L[ℝ] ℝ) (v y z : E)
    (hz : z ∉ tsupport ρ) : oscillationMap c ε ρ ℓ v y z = z := by
  simp [oscillationMap, image_eq_zero_of_notMem_tsupport hz]

private theorem tendsto_oscillationMap {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {c : ℝ} (hc : 0 < c) {ε : ℕ → ℝ} (hεpos : ∀ k, 0 < ε k) (hε : Tendsto ε atTop (𝓝 0))
    {ρ : E → ℝ} (hρ01 : ∀ z, ρ z ∈ Icc (0 : ℝ) 1) (ℓ : E →L[ℝ] ℝ) (v w : E)
    {x : M} {p : E} (hp : p ∈ interior (extChartAt I x).target) :
    Tendsto (fun q : ℕ × M ↦ oscillationMap c (ε q.1) ρ ℓ v w ((extChartAt I x) q.2))
      (atTop ×ˢ 𝓝 ((extChartAt I x).symm p)) (𝓝 p) := by
  have hpTarget : p ∈ (extChartAt I x).target := interior_subset hp
  have hchart : Tendsto (fun q : ℕ × M ↦ (extChartAt I x) q.2)
      (atTop ×ˢ 𝓝 ((extChartAt I x).symm p)) (𝓝 p) := by
    simpa only [Function.comp_def, (extChartAt I x).right_inv hpTarget] using
      (continuousAt_extChartAt' ((extChartAt I x).map_target hpTarget)).tendsto.comp tendsto_snd
  have hsmall : Tendsto (fun q : ℕ × M ↦ c * ε q.1 * ‖v‖)
      (atTop ×ˢ 𝓝 ((extChartAt I x).symm p)) (𝓝 0) := by
    simpa using ((hε.comp tendsto_fst).const_mul c).mul_const ‖v‖
  have hdiff : Tendsto (fun q : ℕ × M ↦ dist
      (oscillationMap c (ε q.1) ρ ℓ v w ((extChartAt I x) q.2)) ((extChartAt I x) q.2))
      (atTop ×ˢ 𝓝 ((extChartAt I x).symm p)) (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun q ↦ by
      rw [dist_eq_norm]
      exact norm_oscillationMap_sub_self_le hc (hεpos q.1) hρ01 ℓ v w _) hsmall
  apply tendsto_iff_dist_tendsto_zero.2
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun q ↦ dist_triangle _ ((extChartAt I x) q.2) p) (by
      simpa using hdiff.add (tendsto_iff_dist_tendsto_zero.1 hchart))

private theorem tendsto_chartExtend_oscillationMap {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {n : ℕ∞ω}
    [IsManifold I n M] {c : ℝ} (hc : 0 < c) {ε : ℕ → ℝ}
    (hεpos : ∀ k, 0 < ε k) (hε : Tendsto ε atTop (𝓝 0))
    {ρ : E → ℝ} (hρ01 : ∀ z, ρ z ∈ Icc (0 : ℝ) 1) (ℓ : E →L[ℝ] ℝ) (v w : E)
    {x : M} {K : Set E} (hK : IsCompact K) (hKt : K ⊆ interior (extChartAt I x).target)
    (F : ℕ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hF : ∀ k z, F k z = oscillationMap c (ε k) ρ ℓ v w z)
    (hfix : ∀ k, ∀ z ∉ K, F k z = z) :
    Tendsto (fun k ↦ ((F k).chartExtend x hK hKt (hfix k)).toContMDiffMap.toContinuousMap)
      atTop (𝓝 (Diffeomorph.refl I M n).toContMDiffMap.toContinuousMap) := by
  apply ContinuousMap.tendsto_nhds_of_forall_tendsto_prod
  intro z
  by_cases hz : z ∈ (extChartAt I x).symm '' K
  · obtain ⟨p, hp, rfl⟩ := hz
    have hpInt : p ∈ interior (extChartAt I x).target := hKt hp
    have hpTarget : p ∈ (extChartAt I x).target := interior_subset hpInt
    have hsymm : ContinuousAt (extChartAt I x).symm p :=
      (continuousOn_extChartAt_symm x).continuousAt (mem_interior_iff_mem_nhds.1 hpInt)
    apply (hsymm.tendsto.comp
      (tendsto_oscillationMap hc hεpos hε hρ01 ℓ v w hpInt)).congr'
    have hsource : ∀ᶠ w in 𝓝 ((extChartAt I x).symm p),
        w ∈ (extChartAt I x).source :=
      extChartAt_source_mem_nhds' ((extChartAt I x).map_target hpTarget)
    filter_upwards [prod_mem_prod univ_mem hsource] with q hq
    simp only [Function.comp_apply, ContMDiffMap.coe_toContinuousMap,
      Diffeomorph.coe_toContMDiffMap, Diffeomorph.coe_chartExtend]
    rw [TauCeti.chartExtend_of_mem hq.2, hF]
  · have hSclosed : IsClosed ((extChartAt I x).symm '' K) :=
      (hK.image_of_continuousOn
        ((continuousOn_extChartAt_symm x).mono (hKt.trans interior_subset))).isClosed
    apply tendsto_snd.congr'
    filter_upwards [prod_mem_prod univ_mem (hSclosed.isOpen_compl.mem_nhds hz)] with q hq
    exact (Diffeomorph.chartExtend_eq_self hq.2).symm

private noncomputable def oscillationRate (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹

private theorem oscillationRate_pos (k : ℕ) : 0 < oscillationRate k := by
  -- Unfold the reciprocal rate for the positivity tactic.
  unfold oscillationRate
  positivity

private theorem oscillationRate_le_one (k : ℕ) : oscillationRate k ≤ 1 := by
  rw [oscillationRate, inv_le_one₀ (by positivity)]
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)

private theorem tendsto_oscillationRate : Tendsto oscillationRate atTop (𝓝 0) := by
  -- Unfold the rate to apply the library's reciprocal sequence limit.
  unfold oscillationRate
  simpa only [Nat.cast_add, Nat.cast_one, one_div] using
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private theorem exists_bound_fderiv_bump {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [HasContDiffBump E] {y : E} (ρ : ContDiffBump y) :
    ∃ B : ℝ, ∀ z, ‖fderiv ℝ (ρ : E → ℝ) z‖ ≤ B := by
  have hρc : HasCompactSupport (ρ : E → ℝ) := by
    rw [HasCompactSupport, ρ.tsupport_eq]
    exact isCompact_closedBall _ _
  obtain ⟨B, hB⟩ := hρc.isCompact.exists_bound_of_continuousOn
    ((ρ.contDiff (n := 1)).continuous_fderiv one_ne_zero).continuousOn
  have hρ0 : (ρ : E → ℝ) y = 1 := ρ.one_of_mem_closedBall (by simp [ρ.rIn_pos.le])
  have hxc : y ∈ tsupport (ρ : E → ℝ) :=
    subset_tsupport _ (Function.mem_support.2 (by rw [hρ0]; exact one_ne_zero))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ hxc)
  refine ⟨B, fun z ↦ ?_⟩
  by_cases hz : z ∈ tsupport (ρ : E → ℝ)
  · exact hB z hz
  · rw [fderiv_of_notMem_tsupport ℝ hz, norm_zero]
    exact hB0

private structure ModelOscillation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] (n : ℕ∞) (y : E) (r : ℝ) where
  ρ : ContDiffBump y
  ℓ : E →L[ℝ] ℝ
  v : E
  c : ℝ
  F : ℕ → E ≃ₘ^(↑n : WithTop ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E
  hrank : ‖ℓ.smulRight v‖ = 1
  hc : 0 < c
  apply_eq : ∀ k z, F k z = oscillationMap c (oscillationRate k) ρ.toFun ℓ v y z
  eq_self_of_notMem_tsupport : ∀ k z, z ∉ tsupport ρ.toFun → F k z = z
  tsupport_subset_ball : tsupport ρ.toFun ⊆ Metric.ball y r

private theorem exists_modelOscillation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [HasContDiffBump E] [Nontrivial E]
    {n : ℕ∞} (hn : 1 ≤ n) (y : E) {r : ℝ} (hr : 0 < r) :
    Nonempty (ModelOscillation E n y r) := by
  let ρ : ContDiffBump y := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsupport : tsupport (ρ : E → ℝ) ⊆ Metric.ball y r := by
    rw [ρ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp [ρ]; linarith)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨ℓ₀, hℓ₀norm, _⟩ := exists_dual_vector ℝ v (by rwa [norm_ne_zero_iff])
  let ℓ : E →L[ℝ] ℝ := ‖v‖⁻¹ • ℓ₀
  have hℓnorm : ‖ℓ‖ = ‖v‖⁻¹ := by
    dsimp [ℓ]
    rw [norm_smul, hℓ₀norm, mul_one, norm_inv, norm_norm]
  have hrank : ‖ℓ.smulRight v‖ = 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, hℓnorm, inv_mul_cancel₀ hvnorm.ne']
  obtain ⟨B, hB⟩ := exists_bound_fderiv_bump ρ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y)
  have hℓpos : 0 < ‖ℓ‖ := by rw [hℓnorm]; positivity
  have hC : 0 < (B + ‖ℓ‖) * ‖v‖ := mul_pos (by linarith) hvnorm
  let c : ℝ := ((B + ‖ℓ‖) * ‖v‖)⁻¹ / 2
  have hc : 0 < c := by positivity
  have hcclose : c * (B + ‖ℓ‖) * ‖v‖ < 1 := by
    dsimp [c]
    field_simp [hC.ne']
    norm_num
  have hn' : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  have hρn : ContDiff ℝ (↑n : WithTop ℕ∞) (ρ : E → ℝ) := ρ.contDiff (n := n)
  choose F hF using fun k ↦ exists_diffeomorph_oscillationMap hn' hc
    (oscillationRate_pos k) (oscillationRate_le_one k) hρn
    (fun z ↦ ⟨ρ.nonneg, ρ.le_one⟩) hB ℓ v y hcclose
  refine ⟨⟨ρ, ℓ, v, c, F, hrank, hc, hF, ?_, hsupport⟩⟩
  intro k z hz
  rw [hF k z]
  exact oscillationMap_eq_self_of_notMem_tsupport ℓ v y z hz

private theorem chartExtend_comp_eventually {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {n : ℕ∞} [IsManifold I n M]
    {x : M} {r : ℝ} (D : ModelOscillation E n (extChartAt I x x) r)
    (hK : IsCompact (tsupport (D.ρ.toFun)))
    (hKt : tsupport (D.ρ.toFun) ⊆ interior (extChartAt I x).target)
    (ht : interior (extChartAt I x).target ∈ 𝓝 (extChartAt I x x)) (k : ℕ)
    (G : M ≃ₘ^(↑n)⟮I, I⟯ M)
    (hG : G = (D.F k).chartExtend x hK hKt (D.eq_self_of_notMem_tsupport k)) :
    (extChartAt I x ∘ G.toContMDiffMap ∘ (extChartAt I x).symm) =ᶠ[
      𝓝[(extChartAt I x).target] (extChartAt I x x)]
      oscillationMap D.c (oscillationRate k) (D.ρ.toFun) D.ℓ D.v (extChartAt I x x) := by
  subst G
  have hFx : D.F k (extChartAt I x x) = extChartAt I x x := by
    rw [D.apply_eq]
    simp [oscillationMap, oscillationCoordinate]
  have hpre : ∀ᶠ w in 𝓝 (extChartAt I x x),
      D.F k w ∈ interior (extChartAt I x).target := by
    apply (D.F k).contMDiff.continuous.continuousAt.preimage_mem_nhds
    simpa only [hFx] using ht
  filter_upwards [self_mem_nhdsWithin, hpre.filter_mono nhdsWithin_le_nhds] with w hw hFw
  simp only [Function.comp_apply, Diffeomorph.coe_toContMDiffMap]
  rw [Diffeomorph.chartExtend_extChartAt_symm hw,
    (extChartAt I x).right_inv (interior_subset hFw), D.apply_eq]

private theorem chartExtend_comp_apply {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {n : ℕ∞} [IsManifold I n M]
    {x : M} (hx : I.IsInteriorPoint x) {r : ℝ}
    (D : ModelOscillation E n (extChartAt I x x) r)
    (hK : IsCompact (tsupport (D.ρ.toFun)))
    (hKt : tsupport (D.ρ.toFun) ⊆ interior (extChartAt I x).target) (k : ℕ)
    (G : M ≃ₘ^(↑n)⟮I, I⟯ M)
    (hG : G = (D.F k).chartExtend x hK hKt (D.eq_self_of_notMem_tsupport k)) :
    (extChartAt I x ∘ G.toContMDiffMap ∘ (extChartAt I x).symm) (extChartAt I x x) =
      oscillationMap D.c (oscillationRate k) (D.ρ.toFun) D.ℓ D.v (extChartAt I x x)
        (extChartAt I x x) := by
  subst G
  have hFx : D.F k (extChartAt I x x) = extChartAt I x x := by
    rw [D.apply_eq]
    simp [oscillationMap, oscillationCoordinate]
  have hFc : D.F k (extChartAt I x x) ∈ interior (extChartAt I x).target := by
    rw [hFx]
    exact I.isInteriorPoint_iff.1 hx
  simp only [Function.comp_apply, Diffeomorph.coe_toContMDiffMap]
  rw [Diffeomorph.chartExtend_extChartAt_symm (mem_extChartAt_target x),
    (extChartAt I x).right_inv (interior_subset hFc), D.apply_eq]

private theorem chartExtend_dist_center {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {n : ℕ∞} [IsManifold I n M]
    {x : M} (hx : I.IsInteriorPoint x) {r : ℝ}
    (D : ModelOscillation E n (extChartAt I x x) r)
    (hK : IsCompact (tsupport (D.ρ.toFun)))
    (hKt : tsupport (D.ρ.toFun) ⊆ interior (extChartAt I x).target)
    (ht : interior (extChartAt I x).target ∈ 𝓝 (extChartAt I x x)) (k : ℕ)
    (G : M ≃ₘ^(↑n)⟮I, I⟯ M)
    (hG : G = (D.F k).chartExtend x hK hKt (D.eq_self_of_notMem_tsupport k)) :
    dist (iteratedFDerivWithin ℝ 1
        (extChartAt I x ∘ G.toContMDiffMap ∘ (extChartAt I x).symm)
        (extChartAt I x).target (extChartAt I x x))
      (iteratedFDerivWithin ℝ 1
        (extChartAt I x ∘ (Diffeomorph.refl I M (↑n : WithTop ℕ∞)).toContMDiffMap ∘
          (extChartAt I x).symm) (extChartAt I x).target (extChartAt I x x)) = D.c := by
  have hcoord := chartExtend_comp_eventually D hK hKt ht k G hG
  have hpoint := chartExtend_comp_apply hx D hK hKt k G hG
  rw [hcoord.iteratedFDerivWithin_eq hpoint 1]
  have hid : (extChartAt I x ∘ (Diffeomorph.refl I M (↑n : WithTop ℕ∞)).toContMDiffMap ∘
      (extChartAt I x).symm) =ᶠ[𝓝[(extChartAt I x).target] (extChartAt I x x)] id := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [Function.comp_apply, id_eq]
    exact (extChartAt I x).right_inv hw
  have hidpoint : (extChartAt I x ∘
      (Diffeomorph.refl I M (↑n : WithTop ℕ∞)).toContMDiffMap ∘
      (extChartAt I x).symm) (extChartAt I x x) = id (extChartAt I x x) := by
    simp only [Function.comp_apply, Diffeomorph.coe_toContMDiffMap,
      Diffeomorph.coe_refl, id_eq, (extChartAt I x).left_inv (mem_extChartAt_source x)]
  rw [hid.iteratedFDerivWithin_eq hidpoint 1]
  have hfc := (hasFDerivAt_oscillationMap_center (c := D.c) (ε := oscillationRate k)
    (ρ := D.ρ) D.ℓ D.v (oscillationRate_pos k).ne').fderiv
  rw [dist_iteratedFDerivWithin_one _ _
    (uniqueDiffOn_extChartAt_target x _ (mem_extChartAt_target x))
    (uniqueDiffOn_extChartAt_target x _ (mem_extChartAt_target x)),
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx)),
    fderivWithin_id (uniqueDiffOn_extChartAt_target x _ (mem_extChartAt_target x)), hfc,
    dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos D.hc,
    D.hrank, mul_one]

private theorem not_isEmbedding_of_modelOscillation {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E] [HasContDiffBump E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n) {x : M} (hx : I.IsInteriorPoint x)
    {r : ℝ} (D : ModelOscillation E n (extChartAt I x x) r)
    (hK : IsCompact (tsupport (D.ρ.toFun)))
    (hKt : tsupport (D.ρ.toFun) ⊆ interior (extChartAt I x).target)
    (ht : interior (extChartAt I x).target ∈ 𝓝 (extChartAt I x x))
    (G : ℕ → M ≃ₘ^(↑n)⟮I, I⟯ M)
    (hG : ∀ k, G k = (D.F k).chartExtend x hK hKt (D.eq_self_of_notMem_tsupport k))
    (hC0 : Tendsto (fun k ↦ (G k).toContMDiffMap.toContinuousMap) atTop
      (𝓝 (Diffeomorph.refl I M (↑n : WithTop ℕ∞)).toContMDiffMap.toContinuousMap)) :
    ¬ Topology.IsEmbedding
      (fun f : M ≃ₘ^(↑n)⟮I, I⟯ M ↦ f.toContMDiffMap.toContinuousMap) := by
  have hn' : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  intro hemb
  have hGw : Tendsto G atTop (𝓝 (Diffeomorph.refl I M (↑n : WithTop ℕ∞))) := by
    apply hemb.tendsto_nhds_iff.2
    simpa only [Function.comp_def] using hC0
  have hGmaps : Tendsto (fun k ↦ (G k).toContMDiffMap) atTop
      (𝓝 (Diffeomorph.refl I M (↑n : WithTop ℕ∞)).toContMDiffMap) :=
    continuous_toContMDiffMap.continuousAt.tendsto.comp hGw
  have hvis : (Diffeomorph.refl I M (↑n : WithTop ℕ∞)).toContMDiffMap
      ((extChartAt I x).symm (extChartAt I x x)) ∈ (extChartAt I x).source := by
    simp only [Diffeomorph.coe_toContMDiffMap, extChartAt_to_inv, Diffeomorph.coe_refl]
    exact mem_extChartAt_source x
  have hpair : Tendsto (fun k ↦ ((G k).toContMDiffMap, extChartAt I x x)) atTop
      (𝓝 (Diffeomorph.refl I M (↑n : WithTop ℕ∞)).toContMDiffMap ×ˢ
        𝓝[(extChartAt I x).target] (extChartAt I x x)) := by
    exact hGmaps.prodMk (tendsto_const_nhdsWithin (mem_extChartAt_target x))
  have hderiv := (ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt
    (mem_extChartAt_target x) hvis hn').comp hpair
  have hev := (Metric.tendsto_nhds.1 hderiv) D.c D.hc
  obtain ⟨k, hk⟩ := Filter.Eventually.exists hev
  simp only [Function.comp_apply] at hk
  have hdist := chartExtend_dist_center hx D hK hKt ht k (G k) (hG k)
  rw [hdist] at hk
  exact lt_irrefl D.c hk

/-- On a nonempty compact manifold with a positive-dimensional model, forgetting smoothness
is not a topological embedding for the compact-open topology. -/
theorem not_isEmbedding_toContinuousMap_of_nontrivial {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E] [Nontrivial E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [Nonempty M] [CompactSpace M] [T2Space M]
    {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n) :
    ¬ Topology.IsEmbedding
      (fun f : M ≃ₘ^(↑n)⟮I, I⟯ M ↦ f.toContMDiffMap.toContinuousMap) := by
  let _ : ProperSpace E := ProperSpace.of_locallyCompactSpace ℝ
  let _ : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  let _ : HasContDiffBump E := inferInstance
  have hn0 : (↑n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨y, hy⟩ := interior_extChartAt_target_nonempty I x₀
  let x : M := (extChartAt I x₀).symm y
  have hxsrc : x ∈ (extChartAt I x₀).source :=
    (extChartAt I x₀).map_target (interior_subset hy)
  have hx : I.IsInteriorPoint x := by
    have hxsrc' : x ∈ (chartAt H x₀).source := by simpa only [extChartAt_source] using hxsrc
    apply (I.isInteriorPoint_iff_of_mem_atlas hn0 (chart_mem_atlas H x₀) hxsrc').2
    -- Rewrite the interior-point condition in the extended chart.
    change (extChartAt I x₀) x ∈ interior (extChartAt I x₀).target
    rwa [(extChartAt I x₀).right_inv (interior_subset hy)]
  have ht : interior (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    interior_mem_nhds.2 (mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx))
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
  obtain ⟨D⟩ := exists_modelOscillation hn (extChartAt I x x) hr
  have hK : IsCompact (tsupport (D.ρ.toFun)) := by
    rw [D.ρ.tsupport_eq]
    exact isCompact_closedBall _ _
  have hKt : tsupport (D.ρ.toFun) ⊆ interior (extChartAt I x).target :=
    D.tsupport_subset_ball.trans hrt
  let G : ℕ → M ≃ₘ^(↑n)⟮I, I⟯ M := fun k ↦
    (D.F k).chartExtend x hK hKt (D.eq_self_of_notMem_tsupport k)
  have hC0 : Tendsto (fun k ↦ (G k).toContMDiffMap.toContinuousMap) atTop
      (𝓝 (Diffeomorph.refl I M (↑n : WithTop ℕ∞)).toContMDiffMap.toContinuousMap) :=
    tendsto_chartExtend_oscillationMap D.hc oscillationRate_pos tendsto_oscillationRate
      (fun z : E ↦ ⟨D.ρ.nonneg, D.ρ.le_one⟩) D.ℓ D.v (extChartAt I x x) hK hKt D.F
      D.apply_eq D.eq_self_of_notMem_tsupport
  -- `G` is the chart-extension family used by the derivative computation.
  exact not_isEmbedding_of_modelOscillation hn hx D hK hKt ht G (fun _ ↦ rfl) hC0

/-- For a nonempty compact manifold with a locally compact model, the forgetful map to
compact-open maps is an embedding exactly when the model is zero-dimensional. -/
theorem isEmbedding_toContinuousMap_iff_subsingleton {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [Nonempty M] [CompactSpace M] [T2Space M]
    {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n) :
    Topology.IsEmbedding
      (fun f : M ≃ₘ^(↑n)⟮I, I⟯ M ↦ f.toContMDiffMap.toContinuousMap) ↔ Subsingleton E := by
  by_cases hE : Subsingleton E
  · constructor
    · exact fun _ ↦ hE
    · intro _
      let _ := hE
      exact isEmbedding_toContinuousMap_of_subsingleton
  · let _ : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    constructor
    · intro hemb
      exact (not_isEmbedding_toContinuousMap_of_nontrivial hn hemb).elim
    · intro h
      exact (hE h).elim

end Diffeomorph
