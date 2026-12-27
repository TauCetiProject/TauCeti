/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth
import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Duality
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The Sobolev embedding of `H^s` sections into continuous sections

Let `V` be a smooth real vector bundle over a compact manifold `M` without boundary, and let
`H^s(V)` be the Sobolev space of distributional sections of a square chart partition of the
dual-density bundle (`TauCeti.SquareChartPartition.sobolevSpace`). For `dim M < 2 s` every element
`w` of `H^s(V)` is a continuous section
(`TauCeti.SquareChartPartition.continuousSection`): this is the unique continuous section with the
distributional section represented by `w`.

A manifold carries no canonical norm on the fibres of `V`, so the boundedness of the embedding is
stated without one: `(w, x) ↦ w x` is continuous from `H^s(V) × M` to the total space of `V`
(`TauCeti.SquareChartPartition.continuous_continuousSection`). If `w n → w` in `H^s(V)`, then
`w n x → w x` jointly in `n` and `x`, that is, locally uniformly.

The components of `w` along a square chart partition `(cᵢ, χᵢ)` with preferred frames `tᵢ` are
elements of `H^s(ℝⁿ)`, so they have continuous representatives by the Sobolev embedding on `ℝⁿ`
(`BesselPotentialSpace.toZeroAtInfty`). For a smooth section `σ` the component `(i, j)` is
`c χᵢ bⱼ(tᵢ σ)`, read in the chart `cᵢ`, with a constant `c` and a basis `(bⱼ)` of the dual of the
model fibre. As `∑ᵢ χᵢ² = 1`, multiplying by `c⁻¹ χᵢ` and summing against the frame gives `σ` back,
and the same formula defines the representative of `w`. That it represents `w` holds for smooth
sections and passes to limits, since both sides, tested on a fixed density, are continuous in `w`.

## Main definitions

* `TauCeti.SquareChartPartition.continuousSection`: the continuous representative.

## Main results

* `TauCeti.SquareChartPartition.continuous_continuousSection`: joint continuity.
* `TauCeti.SquareChartPartition.continuousSection_ofContMDiffSection`: on smooth sections the
  embedding is the identity.
* `TauCeti.SquareChartPartition.ofSection_continuousSection`,
  `TauCeti.SquareChartPartition.eq_continuousSection`: the characterization by distributional
  sections.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §§1, 3
  (the embedding `H^s ⊆ C⁰` for `s > n / 2`, on `ℝⁿ` and on compact manifolds).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped Manifold ContDiff Topology SchwartzMap BesselPotentialSpace

universe u

namespace TauCeti.SquareChartPartition

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {s : ℝ}

section Atlas

variable (A : FiniteBundleAtlas E M F V)
  (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, E) M univ) (hρ : ρ.IsSubordinate A.dom)

local notation "𝒫" => A.dualDensitySquareChartPartition ρ hρ

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- The cutoffs are supported in the base sets of the frames of `V` at the centres. -/
private theorem tsupport_cutoff_subset_baseSet (i : Fin A.n) :
    tsupport ((𝒫).cutoff i) ⊆ (trivializationAt F V (A.center i)).baseSet :=
  ((𝒫).tsupport_cutoff_subset i).trans
    (by simpa using A.dualDensityCenterChart_source_subset_baseSet i)

variable (E) in
/-- The factor between the Haar measure of the fixed basis of `E` and `volume`. -/
private abbrev haarFactor : ℝ :=
  (Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E) : ℝ)

/-- The section `∑ᵢ ∑ⱼ c⁻¹ Re wᵢⱼ(cᵢ x) χᵢ(x) tᵢ⁻¹ eⱼ` assembled from the continuous representatives
of the components `wᵢⱼ` of an element of `H^s`, with `eⱼ` predual to the fixed basis of the dual of
the model fibre. -/
private def atlasSection (hs : finrank ℝ E < 2 * s) (w : (𝒫).sobolevSpace s) (x : M) : V x :=
  ∑ k : Fin A.n × Fin (finrank ℝ (F →L[ℝ] ℝ)),
    ((haarFactor E)⁻¹ * (BesselPotentialSpace.toZeroAtInfty hs (w.val k)
      (A.dualDensityCenterChart k.1 x)).re) •
      (trivializationAt F V (A.center k.1)).cutoffFrameSection ((𝒫).cutoff k.1)
        (tsupport_cutoff_subset_baseSet A ρ hρ k.1) ((finBasis ℝ (F →L[ℝ] ℝ)).predualVector k.2) x

omit [CompactSpace M] in
/-- The assembled section depends jointly continuously on the element of `H^s` and the point. -/
private theorem continuous_atlasSection (hs : finrank ℝ E < 2 * s) :
    Continuous fun p : (𝒫).sobolevSpace s × M ↦
      TotalSpace.mk' F p.2 (atlasSection A ρ hρ hs p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuous_snd.continuousAt, ?_⟩
  set t := trivializationAt F V p₀.2
  have ht : p₀.2 ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  let σ (k : Fin A.n × Fin (finrank ℝ (F →L[ℝ] ℝ))) :=
    (trivializationAt F V (A.center k.1)).cutoffFrameSection ((𝒫).cutoff k.1)
        (tsupport_cutoff_subset_baseSet A ρ hρ k.1) ((finBasis ℝ (F →L[ℝ] ℝ)).predualVector k.2)
  have key : ContinuousAt (fun p : (𝒫).sobolevSpace s × M ↦
      ∑ k : Fin A.n × Fin (finrank ℝ (F →L[ℝ] ℝ)),
        ((haarFactor E)⁻¹ * (BesselPotentialSpace.toZeroAtInfty hs (p.1.val k)
          (A.dualDensityCenterChart k.1 p.2)).re) • (t ⟨p.2, σ k p.2⟩).2) p₀ := by
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    by_cases hk : p₀.2 ∈ tsupport ((𝒫).cutoff k.1)
    · have hsrc : p₀.2 ∈ (A.dualDensityCenterChart k.1).source := by
        simpa using (𝒫).tsupport_cutoff_subset k.1 hk
      have h1 : ContinuousAt (fun p : (𝒫).sobolevSpace s × M ↦
          (p.1.val k, A.dualDensityCenterChart k.1 p.2)) p₀ :=
        ((PiLp.continuous_apply 2 _ k).comp
          (continuous_subtypeVal.comp continuous_fst)).continuousAt.prodMk
          (((A.dualDensityCenterChart k.1).continuousAt hsrc).comp continuous_snd.continuousAt)
      have h2 := (BesselPotentialSpace.continuous_toZeroAtInfty_apply (F := ℂ) hs).continuousAt.comp
        h1
      have h3 : ContinuousAt (fun x ↦ (t ⟨x, σ k x⟩).2) p₀.2 :=
        ((FiberBundle.continuousAt_totalSpace _ _).1
          (σ k).contMDiff.continuous.continuousAt).2
      exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp h2)).smul
        (h3.comp continuous_snd.continuousAt)
    · have h0 : ∀ᶠ p : (𝒫).sobolevSpace s × M in 𝓝 p₀,
          ((haarFactor E)⁻¹ * (BesselPotentialSpace.toZeroAtInfty hs (p.1.val k)
          (A.dualDensityCenterChart k.1 p.2)).re) • (t ⟨p.2, σ k p.2⟩).2 = 0 := by
        filter_upwards [continuous_snd.continuousAt.eventually
          ((isClosed_tsupport _).isOpen_compl.mem_nhds hk),
          continuous_snd.continuousAt.eventually (t.open_baseSet.mem_nhds ht)] with p hp hpt
        have : σ k p.2 = 0 := by
          simp only [σ, Trivialization.cutoffFrameSection_apply]
          rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
        rw [this, ← t.continuousLinearMapAt_apply_of_mem (R := ℝ) hpt, map_zero, smul_zero]
      exact (continuousAt_const (y := (0 : F))).congr (h0.mono fun p hp ↦ hp.symm)
  refine key.congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually (t.open_baseSet.mem_nhds ht)] with p hp
  simp only [atlasSection, TotalSpace.mk']
  simp only [← t.continuousLinearMapAt_apply_of_mem (R := ℝ) hp, map_sum, map_smul, σ]

/-- The cancellation of the Haar factor in the components of a smooth section. -/
private theorem inv_mul_re_mul_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    c⁻¹ * ((c : ℂ) * a * b).re * a = a ^ 2 * b := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp

/-- The components of a smooth section, at the point of the chart `cᵢ` corresponding to `x`. -/
private theorem toZeroAtInfty_ofContMDiffSection_apply (hs : finrank ℝ E < 2 * s)
    (σ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) {x : M}
    (hsrc : x ∈ (A.dualDensityCenterChart i).source) :
    BesselPotentialSpace.toZeroAtInfty hs (((𝒫).ofContMDiffSection s σ).val (i, j))
        (A.dualDensityCenterChart i x) =
      (haarFactor E : ℂ) * (𝒫).cutoff i x *
        finBasis ℝ (F →L[ℝ] ℝ) j (trivializationAt F V (A.center i) ⟨x, σ x⟩).2 := by
  have hv : BesselPotentialSpace.toZeroAtInfty hs (((𝒫).ofContMDiffSection s σ).val (i, j)) =
      (A.ofSectionLocalization ρ hρ i j
        (BundleTest.ofCompactSpace 𝓘(ℝ, E) F V σ)).toZeroAtInfty := by
    rw [← BesselPotentialSpace.toZeroAtInfty_toBesselPotentialSpaceCLM (hs := hs)]
    refine BesselPotentialSpace.toZeroAtInfty_congr ?_
    rw [← (𝒫).localization_toDistribution, toDistribution_ofContMDiffSection,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM, ← A.localization_ofSection ρ hρ i j]
    congr 2
    exact congrArg DFunLike.coe (BundleTest.coe_ofCompactlySupported_symm_ofCompactSpace σ).symm
  have hy : A.dualDensityCenterChart i x ∈ ((𝒫).chartData i).chart.target := by
    simpa using (A.dualDensityCenterChart i).map_source hsrc
  have hsx : x ∈ (chartAt E (A.center i)).source := by
    have h := ((𝒫).chartData i).source_subset
      (by simpa using hsrc : x ∈ ((𝒫).chartData i).chart.source)
    rw [A.dualDensitySquareChartPartition_chartData_trivialization,
      baseSet_trivializationAt_dualDensity] at h
    exact h.1
  have hcut : (𝒫).chartCutoff i (A.dualDensityCenterChart i x) = (𝒫).cutoff i x := by
    rw [(𝒫).chartCutoff_apply_of_mem hy, A.dualDensitySquareChartPartition_chartData_chart,
      (A.dualDensityCenterChart i).left_inv hsrc]
  have hloc : FirstJetBundle.localRep 𝓘(ℝ, E) F (BundleTest.ofCompactSpace 𝓘(ℝ, E) F V σ)
      (A.center i) (A.dualDensityCenterChart i x) =
        (trivializationAt F V (A.center i) ⟨x, σ x⟩).2 := by
    rw [A.dualDensityCenterChart_apply, FirstJetBundle.localRep_extChartAt _ _ _ hsx,
      BundleTest.ofCompactSpace_apply]
  rw [hv, SchwartzMap.toZeroAtInfty_apply, A.ofSectionLocalization_apply, hcut, hloc]

/-- On a smooth section the assembled section is the section itself, as `∑ᵢ χᵢ² = 1`. -/
private theorem atlasSection_ofContMDiffSection (hs : finrank ℝ E < 2 * s)
    (σ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) (x : M) :
    atlasSection A ρ hρ hs ((𝒫).ofContMDiffSection s σ) x = σ x := by
  have hc : haarFactor E ≠ 0 :=
    NNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hterm (i : Fin A.n) (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) :
      ((haarFactor E)⁻¹ * (BesselPotentialSpace.toZeroAtInfty hs
        (((𝒫).ofContMDiffSection s σ).val (i, j)) (A.dualDensityCenterChart i x)).re) •
      (trivializationAt F V (A.center i)).cutoffFrameSection ((𝒫).cutoff i)
        (tsupport_cutoff_subset_baseSet A ρ hρ i) ((finBasis ℝ (F →L[ℝ] ℝ)).predualVector j) x =
      (𝒫).cutoff i x ^ 2 • (trivializationAt F V (A.center i)).symmL ℝ x
        (finBasis ℝ (F →L[ℝ] ℝ) j (trivializationAt F V (A.center i) ⟨x, σ x⟩).2 •
          (finBasis ℝ (F →L[ℝ] ℝ)).predualVector j) := by
    rw [Trivialization.cutoffFrameSection_apply]
    by_cases hx : (𝒫).cutoff i x = 0
    · simp only [hx, zero_smul, smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hsrc : x ∈ (A.dualDensityCenterChart i).source := by
      simpa using (𝒫).tsupport_cutoff_subset i (subset_tsupport _ hx)
    rw [toZeroAtInfty_ofContMDiffSection_apply A ρ hρ hs σ i j hsrc, map_smul, smul_smul, smul_smul]
    refine congrArg₂ _ (inv_mul_re_mul_mul hc _ _) (Trivialization.symmL_apply _
      (tsupport_cutoff_subset_baseSet A ρ hρ i (subset_tsupport _ hx)) _).symm
  have hsum (i : Fin A.n) : ∑ j, (𝒫).cutoff i x ^ 2 • (trivializationAt F V (A.center i)).symmL ℝ x
        (finBasis ℝ (F →L[ℝ] ℝ) j (trivializationAt F V (A.center i) ⟨x, σ x⟩).2 •
          (finBasis ℝ (F →L[ℝ] ℝ)).predualVector j) = (𝒫).cutoff i x ^ 2 • σ x := by
    by_cases hx : (𝒫).cutoff i x = 0
    · simp only [hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul,
        Finset.sum_const_zero]
    have hb := tsupport_cutoff_subset_baseSet A ρ hρ i (subset_tsupport _ hx)
    rw [← Finset.smul_sum, ← map_sum, Basis.sum_apply_smul_predualVector,
      Trivialization.symmL_apply _ hb, Trivialization.symm_apply_apply_mk _ hb]
  rw [atlasSection, Fintype.sum_prod_type]
  simp only [hterm, hsum]
  rw [← Finset.sum_smul, (𝒫).sum_sq_cutoff, one_smul]

end Atlas

/-! ### The continuous representative -/

/-- The evaluation of smooth sections extends to a jointly continuous map on `H^s × M`. -/
private theorem exists_continuous_eval (hs : finrank ℝ E < 2 * s) :
    ∃ r : B.sobolevSpace s → ∀ x, V x,
      (Continuous fun p : B.sobolevSpace s × M ↦ TotalSpace.mk' F p.2 (r p.1 p.2)) ∧
        ∀ σ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯, r (B.ofContMDiffSection s σ) = σ := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := E) (M := M) (F := F) (V := V)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ A.dom
    A.isOpen_dom fun x _ ↦ A.iUnion_dom.symm ▸ mem_univ x
  let e := B.sobolevSpaceCongr (A.dualDensitySquareChartPartition ρ hρ) s
  refine ⟨fun w ↦ atlasSection A ρ hρ hs (e w),
    (continuous_atlasSection A ρ hρ hs).comp (e.continuous.prodMap continuous_id), fun σ ↦ ?_⟩
  have he : e (B.ofContMDiffSection s σ) =
      (A.dualDensitySquareChartPartition ρ hρ).ofContMDiffSection s σ :=
    toDistribution_injective _ s <| by
      rw [toDistribution_sobolevSpaceCongr_apply, toDistribution_ofContMDiffSection,
        toDistribution_ofContMDiffSection]
  funext x
  exact (congrArg (fun w ↦ atlasSection A ρ hρ hs w x) he).trans
    (atlasSection_ofContMDiffSection A ρ hρ hs σ x)

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ F]
  [T2Space M] [CompactSpace M] in
/-- A family of sections which is jointly continuous is continuous in the parameter, in the fibre
over each point. -/
private theorem continuous_apply_at {X : Type*} [TopologicalSpace X] {f : X → ∀ x, V x}
    (hf : Continuous fun p : X × M ↦ TotalSpace.mk' F p.2 (f p.1 p.2)) (x : M) :
    Continuous fun y ↦ (trivializationAt F V x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x) (f y x) := by
  have h : Continuous fun y ↦ TotalSpace.mk' F x (f y x) := hf.comp (Continuous.prodMk_left x)
  exact continuous_iff_continuousAt.2 fun y ↦
    ((FiberBundle.continuousAt_totalSpace _ _).1 h.continuousAt).2

/-- The extension of `exists_continuous_eval` is linear, as it is linear on smooth sections. -/
private theorem exists_continuousSection (hs : finrank ℝ E < 2 * s) :
    ∃ r : B.sobolevSpace s →ₗ[ℝ] ∀ x, V x,
      (Continuous fun p : B.sobolevSpace s × M ↦ TotalSpace.mk' F p.2 (r p.1 p.2)) ∧
        ∀ σ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯, r (B.ofContMDiffSection s σ) = σ := by
  obtain ⟨r, hc, hr⟩ := B.exists_continuous_eval hs
  let e (x : M) := (trivializationAt F V x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  have h (x : M) : Continuous fun w ↦ e x (r w x) := continuous_apply_at hc x
  refine ⟨⟨⟨r, fun u v ↦ funext fun x ↦ (e x).injective ?_⟩,
    fun c u ↦ funext fun x ↦ (e x).injective ?_⟩, hc, hr⟩
  · rw [Pi.add_apply, map_add]
    refine B.eq_of_forall_ofContMDiffSection B (f := fun u v ↦ e x (r (u + v) x))
      (f' := fun u v ↦ e x (r u x) + e x (r v x)) ((h x).comp continuous_add)
      (((h x).comp continuous_fst).add ((h x).comp continuous_snd)) (fun φ ψ ↦ ?_) u v
    simp only [← map_add, hr, ContMDiffSection.coe_add, Pi.add_apply]
  · rw [Pi.smul_apply, map_smul]
    refine congrFun ((B.denseRange_ofContMDiffSection s).equalizer
      ((h x).comp (continuous_const_smul c)) ((h x).const_smul c) (funext fun φ ↦ ?_)) u
    simp only [Function.comp_apply, ← map_smul, hr, ContMDiffSection.coe_smul, Pi.smul_apply]

/-- **The Sobolev embedding `H^s(V) ⊆ C⁰(V)`**, `dim M < 2 s`: the continuous representative of an
element of the Sobolev space of distributional sections, as a linear map to the sections of `V`. It
is characterized by `TauCeti.SquareChartPartition.eq_continuousSection`. -/
def continuousSection (hs : finrank ℝ E < 2 * s) : B.sobolevSpace s →ₗ[ℝ] ∀ x, V x :=
  (B.exists_continuousSection hs).choose

/-- **The Sobolev embedding is continuous**, in the form that `(w, x) ↦ w x` is continuous from
`H^s(V) × M` to the total space of `V`. In particular each `continuousSection hs w` is a continuous
section, and convergence in `H^s` implies locally uniform convergence. -/
theorem continuous_continuousSection (hs : finrank ℝ E < 2 * s) :
    Continuous fun p : B.sobolevSpace s × M ↦
      TotalSpace.mk' F p.2 (B.continuousSection hs p.1 p.2) :=
  (B.exists_continuousSection hs).choose_spec.1

/-- The continuous representative of the class of a smooth section is the section. -/
@[simp]
theorem continuousSection_ofContMDiffSection (hs : finrank ℝ E < 2 * s)
    (σ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) : B.continuousSection hs (B.ofContMDiffSection s σ) = σ :=
  (B.exists_continuousSection hs).choose_spec.2 σ

/-- The continuous representative of `w` has the distributional section represented by `w`. -/
@[simp]
theorem ofSection_continuousSection [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    (hs : finrank ℝ E < 2 * s) (w : B.sobolevSpace s) :
    BundleDistribution.ofSection 𝓘(ℝ, E) F (B.continuousSection hs w) = B.toDistribution s w := by
  obtain ⟨gM⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨gM.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle gM
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := ⊤) (F := F) (E := V)
  borelize M
  have hcont (w : B.sobolevSpace s) :
      Continuous fun x ↦ TotalSpace.mk' F x (B.continuousSection hs w x) :=
    (B.continuous_continuousSection hs).comp (Continuous.prodMk_right w)
  ext φ
  let t := (BundleTest.dualDensityCLE g
    (riemannianDensitySection_ne_zero (I := 𝓘(ℝ, E)) (M := M))).symm φ
  have hpair : Continuous fun p : B.sobolevSpace s × M ↦
      g.inner p.2 (t p.2) (B.continuousSection hs p.1 p.2) := by
    let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
    have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V := Bundle.instIsContMDiffRiemannianBundle g
    have : IsContinuousRiemannianBundle F V :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    -- `g.inner` is the inner product of the fibres.
    exact Continuous.inner_bundle (b := Prod.snd) (v := fun p : B.sobolevSpace s × M ↦ t p.2)
      (w := fun p : B.sobolevSpace s × M ↦ B.continuousSection hs p.1 p.2)
      (t.contMDiff.continuous.comp continuous_snd) (B.continuous_continuousSection hs)
  have hint (w : B.sobolevSpace s) :
      BundleDistribution.ofSection 𝓘(ℝ, E) F (B.continuousSection hs w) φ =
        ∫ x, g.inner x (t x) (B.continuousSection hs w x) ∂riemannianVolume 𝓘(ℝ, E) M := by
    refine (BundleDistribution.ofSection_apply ((hcont w).locallyIntegrableSection _) φ).trans
      (.trans ?_ (integral_riemannianVolume_eq_integralDensity_riemannianDensitySection
        (hpair.comp (Continuous.prodMk_right w)) (.of_compactSpace _)).symm)
    congr 1
    funext x
    exact (BundleTest.inner_dualDensityCLE_symm_apply_smul g _ φ x _).symm
  refine (B.denseRange_ofContMDiffSection s).induction_on
    (p := fun w ↦ BundleDistribution.ofSection 𝓘(ℝ, E) F (B.continuousSection hs w) φ =
      B.toDistribution s w φ) w (isClosed_eq ?_ (B.continuous_toDistribution_apply s φ)) fun σ ↦ by
        rw [continuousSection_ofContMDiffSection, toDistribution_ofContMDiffSection]
  simp only [hint]
  exact continuous_parametric_integral_of_compactSpace _ hpair

/-- The continuous representative of `w ∈ H^s(V)` is the only continuous section with the
distributional section represented by `w`. -/
theorem eq_continuousSection [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    (hs : finrank ℝ E < 2 * s) {w : B.sobolevSpace s} {v : ∀ x, V x}
    (hv : Continuous fun x ↦ TotalSpace.mk' F x (v x))
    (h : BundleDistribution.ofSection 𝓘(ℝ, E) F v = B.toDistribution s w) :
    B.continuousSection hs w = v :=
  BundleDistribution.ofSection_injective_of_continuous
    ((B.continuous_continuousSection hs).comp (Continuous.prodMk_right w)) hv
    ((B.ofSection_continuousSection hs w).trans h.symm)

end TauCeti.SquareChartPartition
