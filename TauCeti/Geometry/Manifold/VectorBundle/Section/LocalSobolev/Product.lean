/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev
import TauCeti.Analysis.Sobolev.BesselPotential.Local.Product
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.OfSection
import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Map
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Products of locally `H^{s,p}` sections

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E` of dimension `n`. This file carries the product rules of
`TauCeti/Analysis/Sobolev/BesselPotential/Local/Product.lean` over to the local `H^{s,p}`
regularity of functionals on bundle tests (`TauCeti.BundleTest.IsLocallyMemSobolevAt`), chart by
chart.

Let `Q : W × W' → W₂` be a smooth fibrewise bilinear map of vector bundles, a smooth section of
`Hom(W, Hom(W', W₂))`, and `u`, `v` locally integrable sections of `W` and `W'`. If the
distributional sections of `u` and `v` (`TauCeti.BundleDistribution.ofSection`) are `H^{k,p}` near
`x`, with `1 < p` and `k p > n`, then so is the distributional section of `y ↦ Q y (u y) (v y)`
(`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin`), and also for a real order
`s ≥ 1` with `s p > n`
(`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin_of_one_le`). The same holds
on the `L²` scale for every real order `s` with `n < 2 s`
(`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin_of_finrank_lt_two_mul`). If
they are `L^p` and `L^q` near `x` with `p, q < ∞`, then it is `L^r` near `x` for
`1 / r = 1 / p + 1 / q`, provided `1 < r`
(`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin_zero`).

The products are read in a restriction of the preferred chart at `x` and the preferred frames of
the dual-density bundles. There the local `H^{s,p}` regularity of `ofSection I G u` is that of
the real components of the reading of `u`
(`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_iff`), and the reading of
`y ↦ Q y (u y) (v y)` is the reading of `Q`, a smooth family of bilinear maps, applied to the
readings of `u` and `v` (`TauCeti.FirstJetBundle.localRep_apply_localRep`).

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.39 (products).
-/

public section

noncomputable section

open Set Filter Function Bundle MeasureTheory TopologicalSpace Module
open scoped ENNReal NNReal Manifold ContDiff Distributions Topology CompactConvergenceCLM

namespace TauCeti.BundleDistribution

open BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

variable {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {W' : M → Type*} [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)]
  [∀ x, TopologicalSpace (W' x)] [TopologicalSpace (TotalSpace G' W')]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' I]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, TopologicalSpace (W₂ x)] [TopologicalSpace (TotalSpace G₂ W₂)]
  [FiberBundle G₂ W₂] [VectorBundle ℝ G₂ W₂] [ContMDiffVectorBundle ∞ G₂ W₂ I]
  [∀ x, IsTopologicalAddGroup (W₂ x)] [∀ x, ContinuousSMul ℝ (W₂ x)]

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ G]
  [ContMDiffVectorBundle ∞ G W I] [FiniteDimensional ℝ G'] [ContMDiffVectorBundle ∞ G' W' I]
  [FiniteDimensional ℝ G₂] [ContMDiffVectorBundle ∞ G₂ W₂ I] [∀ x, IsTopologicalAddGroup (W₂ x)]
  [∀ x, ContinuousSMul ℝ (W₂ x)] in
/-- A restriction of the preferred chart at `x` over which the preferred frames of the dual-density
bundles of `W`, `W'` and `W₂` at `x` are all defined. -/
private theorem exists_chart_subset_baseSet (x : M) :
    ∃ c : OpenPartialHomeomorph M E, ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target ∧
      c.source ⊆ (trivializationAt (G →L[ℝ] ℝ)
        (fun x ↦ W x →L[ℝ] DensityBundle I M x) x).baseSet ∧
      c.source ⊆ (trivializationAt (G' →L[ℝ] ℝ)
        (fun x ↦ W' x →L[ℝ] DensityBundle I M x) x).baseSet ∧
      c.source ⊆ (trivializationAt (G₂ →L[ℝ] ℝ)
        (fun x ↦ W₂ x →L[ℝ] DensityBundle I M x) x).baseSet ∧
      (∀ y ∈ c.source, c y = extChartAt I x y) ∧ x ∈ c.source := by
  let c₀ := baseSetChart (G →L[ℝ] ℝ) I (fun x ↦ W x →L[ℝ] DensityBundle I M x) x
  let t' := trivializationAt (G' →L[ℝ] ℝ) (fun x ↦ W' x →L[ℝ] DensityBundle I M x) x
  let t₂ := trivializationAt (G₂ →L[ℝ] ℝ) (fun x ↦ W₂ x →L[ℝ] DensityBundle I M x) x
  let c := c₀.restrOpen (t'.baseSet ∩ t₂.baseSet) (t'.open_baseSet.inter t₂.open_baseSet)
  have hcsrc : c.source = c₀.source ∩ (t'.baseSet ∩ t₂.baseSet) := c₀.restrOpen_source _ _
  have hcoe : ⇑c = c₀ := c₀.coe_restrOpen _
  have hcoe' : ⇑c.symm = c₀.symm := c₀.coe_restrOpen_symm _
  have hsrc : c.source ⊆ c₀.source := hcsrc ▸ inter_subset_left
  have htgt : c.target ⊆ c₀.target := fun z hz ↦ by
    have h : c (c.symm z) = z := c.right_inv hz
    rw [hcoe] at h
    exact h ▸ c₀.map_source (hsrc (c.map_target hz))
  have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source := by
    rw [hcoe]
    exact (contMDiffOn_baseSetChart _ x).mono hsrc
  have hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target := by
    rw [hcoe']
    exact (contMDiffOn_baseSetChart_symm _ x).mono htgt
  have hct := hsrc.trans (baseSetChart_source_subset _ x)
  have hct' : c.source ⊆ t'.baseSet := hcsrc ▸ fun _ hy ↦ hy.2.1
  have hct₂ : c.source ⊆ t₂.baseSet := hcsrc ▸ fun _ hy ↦ hy.2.2
  have hcα : ∀ y ∈ c.source, c y = extChartAt I x y := fun y hy ↦ by
    rw [hcoe]
    exact eqOn_baseSetChart_extChartAt _ x (hsrc hy)
  have hx : x ∈ c.source := hcsrc ▸ ⟨mem_baseSetChart_source _ x,
    FiberBundle.mem_baseSet_trivializationAt' x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  exact ⟨c, hc, hcs, hct, hct', hct₂, hcα, hx⟩

/-- **Products of sections from products of their readings.** Assume that, on open subsets of
`E`, the real components of `y ↦ g y (a y) (b y)` are `H^{s'',r}` near a point whenever those of
`a` are `H^{s,p}` and those of `b` are `H^{s',q}` near it, for a family `g` of bilinear forms
smooth there. Then the distributional section of `y ↦ Q y (u y) (v y)` is `H^{s'',r}` near `x`
whenever those of `u` and `v` are `H^{s,p}` and `H^{s',q}` near `x`. -/
private theorem isLocallyMemSobolevAt_ofSection_bilin_of {p q r : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [Fact (1 ≤ r)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hq : 1 < q)
    (hq_top : q ≠ (∞ : ℝ≥0∞)) (hr : 1 < r) (hr_top : r ≠ (∞ : ℝ≥0∞)) {s s' s'' : ℝ}
    (hmul : ∀ (Ω : Opens E) (a : E → G) (b : E → G') (g : E → G →L[ℝ] G' →L[ℝ] ℝ) (y : E),
      LocallyIntegrableOn a Ω → LocallyIntegrableOn b Ω → ContDiffOn ℝ ∞ g Ω →
      (∀ ℓ : G →L[ℝ] ℝ, (Distribution.ofFun Ω (fun z ↦ (ℓ (a z) : ℂ)) volume
        ⊤).IsLocallyMemSobolevAt s p y) →
      (∀ ℓ : G' →L[ℝ] ℝ, (Distribution.ofFun Ω (fun z ↦ (ℓ (b z) : ℂ)) volume
        ⊤).IsLocallyMemSobolevAt s' q y) →
      (Distribution.ofFun Ω (fun z ↦ (g z (a z) (b z) : ℂ)) volume ⊤).IsLocallyMemSobolevAt
        s'' r y)
    (Q : Cₛ^∞⟮I; G →L[ℝ] G' →L[ℝ] G₂, fun x ↦ W x →L[ℝ] W' x →L[ℝ] W₂ x⟯)
    {u : (x : M) → W x} {v : (x : M) → W' x} (hu : LocallyIntegrableSection I G u)
    (hv : LocallyIntegrableSection I G' v) {x : M}
    (hux : IsLocallyMemSobolevAt s p (ofSection I G u) x)
    (hvx : IsLocallyMemSobolevAt s' q (ofSection I G' v) x) :
    IsLocallyMemSobolevAt s'' r (ofSection I G₂ fun y ↦ Q y (u y) (v y)) x := by
  by_cases hQ : LocallyIntegrableSection I G₂ fun y ↦ Q y (u y) (v y)
  swap
  · rw [ofSection_eq_zero_of_not_locallyIntegrableSection hQ]
    exact isLocallyMemSobolevAt_zero _ _
  obtain ⟨c, hc, hcs, hct, hct', hct₂, hcα, hx⟩ :=
    exists_chart_subset_baseSet (I := I) (G := G) (W := W) (G' := G') (W' := W') (G₂ := G₂)
      (W₂ := W₂) x
  rw [isLocallyMemSobolevAt_ofSection_iff hp hp_top hu hc hcs hct hcα hx] at hux
  rw [isLocallyMemSobolevAt_ofSection_iff hq hq_top hv hc hcs hct' hcα hx] at hvx
  rw [isLocallyMemSobolevAt_ofSection_iff hr hr_top hQ hc hcs hct₂ hcα hx]
  intro w
  -- At a point `z` of the chart target, `y = c⁻¹ z` lies in the chart source at `x` and in the
  -- base sets of `W`, `W'` and `W₂` at `x`.
  have hz (z : E) (hz : z ∈ c.target) :
      (extChartAt I x).symm z ∈ (chartAt H x).source ∩ ((trivializationAt G W x).baseSet ∩
        ((trivializationAt G' W' x).baseSet ∩ (trivializationAt G₂ W₂ x).baseSet)) ∧
      extChartAt I x ((extChartAt I x).symm z) = z := by
    rw [← symm_eq_extChartAt_symm c hct hcα hz, ← hcα _ (c.map_target hz), c.right_inv hz]
    have h₁ := source_subset_of_subset_baseSet c hct (c.map_target hz)
    exact ⟨⟨h₁.1, h₁.2, (source_subset_of_subset_baseSet c hct' (c.map_target hz)).2,
      (source_subset_of_subset_baseSet c hct₂ (c.map_target hz)).2⟩, rfl⟩
  -- The real components of the reading of `Q (u, v)` are those of the bilinear forms `g`.
  let g z := (ContinuousLinearMap.compL ℝ G' G₂ ℝ w).comp
    (FirstJetBundle.localRep I (G →L[ℝ] G' →L[ℝ] G₂) (fun y ↦ Q y) x z)
  have hg : ContDiffOn ℝ ∞ g c.target := fun z hzc ↦ by
    obtain ⟨⟨hC, hW, hW', hW₂⟩, hzz⟩ := hz z hzc
    have h := FirstJetBundle.contDiffAt_localRep I (G →L[ℝ] G' →L[ℝ] G₂) (Q.contMDiff _)
      ((FirstJetBundle.mem_baseSet_iff _ _).2 ⟨by
        rw [hom_trivializationAt_baseSet, hom_trivializationAt_baseSet]
        exact ⟨hW, hW', hW₂⟩, hC⟩)
    rw [hzz] at h
    exact (contDiffAt_const.clm_comp h).contDiffWithinAt
  have hread : ∀ z ∈ c.target,
      (w (FirstJetBundle.localRep I G₂ (fun y ↦ Q y (u y) (v y)) x z) : ℂ) =
        (g z (FirstJetBundle.localRep I G u x z) (FirstJetBundle.localRep I G' v x z) : ℂ) := by
    intro z hzc
    obtain ⟨⟨-, hW, hW', hW₂⟩, -⟩ := hz z hzc
    rw [← FirstJetBundle.localRep_apply_localRep (fun y ↦ Q y (u y)) v hW' hW₂,
      ← FirstJetBundle.localRep_apply_localRep (fun y ↦ Q y) u hW
        (by rw [hom_trivializationAt_baseSet]; exact ⟨hW', hW₂⟩)]
    simp [g]
  have hae : (fun z ↦ (w (FirstJetBundle.localRep I G₂ (fun y ↦ Q y (u y) (v y)) x z) : ℂ))
      =ᵐ[volume.restrict c.target] fun z ↦
        (g z (FirstJetBundle.localRep I G u x z) (FirstJetBundle.localRep I G' v x z) : ℂ) :=
    (ae_restrict_iff' c.open_target.measurableSet).2 (ae_of_all _ hread)
  rw [Distribution.ofFun_congr_ae hae]
  exact hmul _ _ _ g (c x) ((hu.locallyIntegrableOn_target c hct hcα).of_isAddHaarMeasure volume)
    ((hv.locallyIntegrableOn_target c hct' hcα).of_isAddHaarMeasure volume) hg hux hvx

/-- **Products of locally `Lᵖ` sections** (Hölder's inequality). Let `Q : W × W' → W₂` be a smooth
fibrewise bilinear map, and let `1 < r`, `p, q < ∞` with `1 / r = 1 / p + 1 / q`. If the
distributional sections of the locally integrable sections `u` of `W` and `v` of `W'` are `L^p`
and `L^q` near `x`, then the distributional section of `y ↦ Q y (u y) (v y)` is `L^r` near
`x`. -/
theorem isLocallyMemSobolevAt_ofSection_bilin_zero {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ r)] [p.HolderTriple q r] (hr : 1 < r) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hq_top : q ≠ (∞ : ℝ≥0∞))
    (Q : Cₛ^∞⟮I; G →L[ℝ] G' →L[ℝ] G₂, fun x ↦ W x →L[ℝ] W' x →L[ℝ] W₂ x⟯)
    {u : (x : M) → W x} {v : (x : M) → W' x} (hu : LocallyIntegrableSection I G u)
    (hv : LocallyIntegrableSection I G' v) {x : M}
    (hux : IsLocallyMemSobolevAt 0 p (ofSection I G u) x)
    (hvx : IsLocallyMemSobolevAt 0 q (ofSection I G' v) x) :
    IsLocallyMemSobolevAt 0 r (ofSection I G₂ fun y ↦ Q y (u y) (v y)) x :=
  isLocallyMemSobolevAt_ofSection_bilin_of (hr.trans_le (ENNReal.HolderTriple.le p q r)) hp_top
    (hr.trans_le (ENNReal.HolderTriple.le q p r)) hq_top hr
    (ne_top_of_le_ne_top hp_top (ENNReal.HolderTriple.le p q r))
    (fun _ _ _ _ _ ha hb hg ha' hb' ↦
      Distribution.isLocallyMemSobolevAt_ofFun_bilin_zero ha hb hg ha' hb') Q hu hv hux hvx

/-- **Products of locally `H^{s,p}` sections of real order above the critical exponent.** Let
`Q : W × W' → W₂` be a smooth fibrewise bilinear map, `1 < p < ∞` and `s ≥ 1` a real order with
`s p > n`, where `n` is the dimension of `M`. If the distributional sections of the locally
integrable sections `u` of `W` and `v` of `W'` are `H^{s,p}` near `x`, then so is the
distributional section of `y ↦ Q y (u y) (v y)`. -/
theorem isLocallyMemSobolevAt_ofSection_bilin_of_one_le {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) {s : ℝ} (hs : 1 ≤ s) (hsp : (finrank ℝ E : ℝ) < s * p)
    (Q : Cₛ^∞⟮I; G →L[ℝ] G' →L[ℝ] G₂, fun x ↦ W x →L[ℝ] W' x →L[ℝ] W₂ x⟯)
    {u : (x : M) → W x} {v : (x : M) → W' x} (hu : LocallyIntegrableSection I G u)
    (hv : LocallyIntegrableSection I G' v) {x : M}
    (hux : IsLocallyMemSobolevAt s p (ofSection I G u) x)
    (hvx : IsLocallyMemSobolevAt s p (ofSection I G' v) x) :
    IsLocallyMemSobolevAt s p (ofSection I G₂ fun y ↦ Q y (u y) (v y)) x :=
  have hp' : 1 < (p : ℝ≥0∞) := by exact_mod_cast hp
  isLocallyMemSobolevAt_ofSection_bilin_of hp' ENNReal.coe_ne_top hp' ENNReal.coe_ne_top hp'
    ENNReal.coe_ne_top (fun _ _ _ _ _ ha hb hg ha' hb' ↦
      Distribution.isLocallyMemSobolevAt_ofFun_bilin_of_one_le hp hs hsp ha hb hg ha' hb')
    Q hu hv hux hvx

/-- **Products of locally `H^{k,p}` sections above the critical exponent.** Let `Q : W × W' → W₂`
be a smooth fibrewise bilinear map, `1 < p < ∞` and `k` an integer with `k p > n`, where `n` is the
dimension of `M`. If the distributional sections of the locally integrable sections `u` of
`W` and `v` of `W'` are `H^{k,p}` near `x`, then so is the distributional section of
`y ↦ Q y (u y) (v y)`. -/
theorem isLocallyMemSobolevAt_ofSection_bilin {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    {k : ℕ} (hkp : (finrank ℝ E : ℝ) < k * p)
    (Q : Cₛ^∞⟮I; G →L[ℝ] G' →L[ℝ] G₂, fun x ↦ W x →L[ℝ] W' x →L[ℝ] W₂ x⟯)
    {u : (x : M) → W x} {v : (x : M) → W' x} (hu : LocallyIntegrableSection I G u)
    (hv : LocallyIntegrableSection I G' v) {x : M}
    (hux : IsLocallyMemSobolevAt k p (ofSection I G u) x)
    (hvx : IsLocallyMemSobolevAt k p (ofSection I G' v) x) :
    IsLocallyMemSobolevAt k p (ofSection I G₂ fun y ↦ Q y (u y) (v y)) x :=
  isLocallyMemSobolevAt_ofSection_bilin_of_one_le hp
    (Nat.one_le_cast.2 <| Nat.pos_of_ne_zero <| by
      rintro rfl
      simp only [Nat.cast_zero, zero_mul] at hkp
      linarith [(finrank ℝ E).cast_nonneg (α := ℝ)]) hkp Q hu hv hux hvx

/-- **Products of locally `H^s` sections above half the dimension.** Let `Q : W × W' → W₂` be a
smooth fibrewise bilinear map and `n < 2 s`, where `n` is the dimension of `M`, for a real order
`s`. If the distributional sections of the locally integrable sections `u` of `W` and `v` of `W'`
are `H^s` near `x`, then so is the distributional section of `y ↦ Q y (u y) (v y)`. -/
theorem isLocallyMemSobolevAt_ofSection_bilin_of_finrank_lt_two_mul {s : ℝ}
    (hs : finrank ℝ E < 2 * s)
    (Q : Cₛ^∞⟮I; G →L[ℝ] G' →L[ℝ] G₂, fun x ↦ W x →L[ℝ] W' x →L[ℝ] W₂ x⟯)
    {u : (x : M) → W x} {v : (x : M) → W' x} (hu : LocallyIntegrableSection I G u)
    (hv : LocallyIntegrableSection I G' v) {x : M}
    (hux : IsLocallyMemSobolevAt s 2 (ofSection I G u) x)
    (hvx : IsLocallyMemSobolevAt s 2 (ofSection I G' v) x) :
    IsLocallyMemSobolevAt s 2 (ofSection I G₂ fun y ↦ Q y (u y) (v y)) x :=
  isLocallyMemSobolevAt_ofSection_bilin_of ENNReal.one_lt_two ENNReal.ofNat_ne_top
    ENNReal.one_lt_two ENNReal.ofNat_ne_top ENNReal.one_lt_two ENNReal.ofNat_ne_top
    (fun _ _ _ _ _ ha hb hg ha' hb' ↦
      Distribution.isLocallyMemSobolevAt_ofFun_bilin_of_finrank_lt_two_mul hs ha hb hg ha' hb')
    Q hu hv hux hvx

end TauCeti.BundleDistribution
