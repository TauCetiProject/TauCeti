/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Conjugation
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth
import TauCeti.Analysis.Distribution.OfFun
import TauCeti.Analysis.Sobolev.BesselPotential.MatrixMultiplier
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The chart Sobolev space of a bundle is its distributional Sobolev space

Let `M` be a compact manifold modelled on `ℝⁿ` and `E → M` a smooth complex vector bundle with
finite-dimensional model fibre `V`. Two Sobolev scales of sections of `E` are in use:

* the **chart Sobolev space** `H^s(M; E)` of a chart partition `(eᵢ, ψᵢ, tᵢ, ρᵢ, b)`
  (`TauCeti.sectionChartSobolevSpace`), the closure of the chart readings
  `ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)` of the smooth sections `u` in `⨁ᵢₖ H^s(ℝⁿ)`, on which
  pseudodifferential operators between bundles act through their a priori estimates
  (`TauCeti.sectionChartSobolevExtension`);
* the **distributional Sobolev space** `H^s(A)` of a square chart partition `A` of the dual-density
  bundle `Hom(E, |Λ|)` (`TauCeti.SquareChartPartition.sobolevSpace`), the distributional sections
  of `E` whose localizations `χᵢ Tᵢⱼ` in the charts of `A` lie in `H^s(ℝⁿ)`, on which
  pseudodifferential operators act by transposition.

This file identifies the two, for every real order `s`, negative orders included: there is a
continuous real-linear equivalence `H^s(M; E) ≃ H^s(A)`
(`TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv`) sending a smooth section to its
distributional section
(`TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv_toSectionChartSobolevSpace`). It is
compatible with the identification `H^s(A) ≃ H^s(B)` of the spaces of two square chart partitions
(`TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv_trans_sobolevSpaceCongr`). So, up to
this isomorphism, `H^s(M; E)` is the space of distributional sections of `E` that are `H^s` with
respect to `A`, and the two norms are equivalent on smooth sections.

## The argument

Both spaces contain the smooth sections as a dense subspace (`LinearMap.denseRange_toRangeClosure`,
`TauCeti.SquareChartPartition.denseRange_ofContMDiffSection`), so it suffices to give continuous
linear maps in both directions that are mutually inverse on smooth sections. They are built for one
square chart partition `P` whose charts are restrictions of the preferred charts at points `αᵢ` and
whose frames are the preferred frames of `Hom(E, |Λ|)` there, and transported to every square chart
partition by `TauCeti.SquareChartPartition.sobolevSpaceCongr`. In such a chart and frame the
component of the distributional section of a smooth section `u` along a covector `bⱼ` of the model
fibre `V →L[ℝ] ℝ` is the function `y ↦ bⱼ(t_{αᵢ} u(y))` (`TauCeti.chartComponent_ofSection`), for
the Haar measure of the fixed basis of `ℝⁿ`. So, up to the ratio of that measure to the volume, the
localization of `u` in the slot `(i, j)` is `y ↦ χᵢ(y) Re ℓⱼ(t_{αᵢ} u(y))`, where `ℓⱼ` is the
complex-linear functional on `V` with real part `bⱼ` (`StrongDual.extendRCLike`).

* **From `H^s(M; E)` to `H^s(P)`.** Reading an element of `H^s(M; E)` in a chart and a frame through
  a cutoff `θ` and the functional `ℓⱼ` is a bounded map `H^s(M; E) → H^s(ℝⁿ)`
  (`TauCeti.sectionChartSobolevReading`). Its real part (`BesselPotentialSpace.reCLM`), multiplied
  by the cutoff `χᵢ`, gives the localizations. The image lies in the closed subspace `H^s(P)`
  because the image of every smooth section does.
* **From `H^s(P)` to `H^s(M; E)`.** The slot `(i, j)` is pulled back from the chart along the smooth
  section `χᵢ t_{αᵢ}⁻¹ wⱼ` (`TauCeti.sectionChartSobolevPullback`), where `(wⱼ)` are the vectors of
  `V` dual to the covectors `(bⱼ)`. On the localizations of a smooth section `u` the sum of these
  pullbacks is `∑ᵢ χᵢ² u = u`.

The real part `u ↦ (u + conj u) / 2` on `H^{s,p}(E)` for every real order `s`
(`BesselPotentialSpace.reCLM`) is built from the conjugation `BesselPotentialSpace.conjPostcomp`.

## Main definitions

* `BesselPotentialSpace.reCLM`: the real part on `H^{s,p}(E)`, as a real-linear operator.
* `TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv`: the equivalence
  `H^s(M; E) ≃ H^s(A)`.

## Main results

* `TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv_toSectionChartSobolevSpace`,
  `TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv_symm_ofContMDiffSection`: the
  equivalence and its inverse on smooth sections.
* `TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv_trans_sobolevSpaceCongr`:
  compatibility with the change of square chart partition.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds, defined through charts and
  a partition of unity).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, §7.2 (function spaces on manifolds,
  defined through localization in charts, and their independence of the localization).
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Distributions SchwartzMap BesselPotentialSpace ENNReal

namespace BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The **real part** `u ↦ (u + conj u) / 2` on the Bessel-potential space `H^{s,p}(E)`, for every
real order `s`, as a real-linear operator. On Schwartz functions it takes the real part of the
values (`BesselPotentialSpace.reCLM_toBesselPotentialSpaceCLM`). -/
def reCLM : H^{s, p}(E) →L[ℝ] H^{s, p}(E) where
  toFun u := (2⁻¹ : ℂ) • (u + conjPostcomp E s p (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap u)
  map_add' u v := by
    rw [map_add, ← smul_add]
    congr 1
    abel
  map_smul' a u := by
    rw [RingHom.id_apply, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, ← smul_add,
      ← Complex.coe_smul, smul_comm]
  cont := continuous_const_smul _ |>.comp (continuous_id.add (map_continuous _))

/-- The real part on `H^{s,p}(E)` is `(u + conj u) / 2`. -/
theorem reCLM_apply (u : H^{s, p}(E)) :
    reCLM s p u =
      (2⁻¹ : ℂ) • (u + conjPostcomp E s p (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap u) :=
  (rfl)

/-- On a Schwartz function `u`, the real part on `H^{s,p}(E)` is the Schwartz function
`x ↦ (u x).re`. -/
@[simp]
theorem reCLM_toBesselPotentialSpaceCLM (u : 𝓢(E, ℂ)) :
    reCLM s p (SchwartzMap.toBesselPotentialSpaceCLM s p u) =
      SchwartzMap.toBesselPotentialSpaceCLM s p
        (SchwartzMap.postcompCLM (Complex.ofRealCLM ∘L Complex.reCLM) u) := by
  have h : SchwartzMap.postcompCLM (Complex.ofRealCLM ∘L Complex.reCLM) u =
      (2⁻¹ : ℂ) • (u + SchwartzMap.conjCLM u) := by
    ext1 x
    simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.ofRealCLM_apply, smul_apply,
      add_apply, SchwartzMap.conjCLM_apply, smul_eq_mul, Complex.add_conj]
    push_cast
    ring
  rw [h, map_smul, map_add, SchwartzMap.conjCLM_eq_conjPostcompCLM,
    SchwartzMap.toBesselPotentialSpaceCLM_conjPostcompCLM, reCLM_apply]

end BesselPotentialSpace

namespace TauCeti

attribute [local instance] ContMDiffSection.ChartTestData.memTrivializationAtlas

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

/-! ### Components of a smooth section in preferred charts -/

omit [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E] in
/-- The component of the distributional section of a smooth section `u`, in chart data whose frame
is the preferred frame of the dual-density bundle at `α` and whose chart is a restriction of the
extended chart at `α`. -/
private theorem chartComponent_ofSection_of_eq
    (p : ContMDiffSection.ChartTestData 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
      (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) ⊤) {α : M}
    (hpt : p.trivialization = trivializationAt (V →L[ℝ] ℝ)
      (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) α)
    (hpc : ∀ x ∈ p.chart.source, p.chart x = extChartAt 𝓘(ℝ, CoordinateSpace n) α x)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : V →L[ℝ] ℝ) :
    p.trivialization.chartComponent p.chart p.contMDiffOn_chart p.source_subset
        (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V u) v =
      Distribution.ofFun ⟨p.chart.target, p.chart.open_target⟩
        (fun y ↦ (v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) V u α y) : ℂ))
        (Module.finBasis ℝ (CoordinateSpace n)).addHaar ⊤ := by
  obtain ⟨tr, c, hc, hct⟩ := p
  dsimp only at hpt hpc ⊢
  subst hpt
  exact chartComponent_ofSection c hc hct hpc (u.contMDiff.continuous.locallyIntegrableSection _) v

omit [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E] in
/-- The cut-off component of the distributional section of a smooth section `u`, in chart data
whose frame is the preferred frame of the dual-density bundle at `α` and whose chart is a
restriction of the extended chart at `α`, is a constant multiple of any Schwartz function `G` equal
to the cutoff times the component `y ↦ v (u read at y)`. -/
private theorem cutoffTempered_chartComponent_ofSection_of_eq
    (p : ContMDiffSection.ChartTestData 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
      (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) ⊤) {α : M}
    (hpt : p.trivialization = trivializationAt (V →L[ℝ] ℝ)
      (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) α)
    (hpc : ∀ x ∈ p.chart.source, p.chart x = extChartAt 𝓘(ℝ, CoordinateSpace n) α x)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : V →L[ℝ] ℝ)
    (φ : 𝓓(⟨p.chart.target, p.chart.open_target⟩, ℂ)) {G : 𝓢(CoordinateSpace n, ℂ)}
    (hG : ∀ y, φ y * (v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) V u α y) : ℂ) = G y) :
    (p.trivialization.chartComponent p.chart p.contMDiffOn_chart p.source_subset
        (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V u) v).cutoffTempered φ =
      ((Measure.addHaarScalarFactor (Module.finBasis ℝ (CoordinateSpace n)).addHaar volume : ℝ) :
        ℂ) • (G : 𝓢'(CoordinateSpace n, ℂ)) := by
  have hloc : LocallyIntegrableOn
      (fun y ↦ (v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) V u α y) : ℂ)) p.chart.target
      volume := by
    have h : LocallyIntegrableOn
        (fun y ↦ (v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) V u α y) : ℂ))
        p.chart.target (Module.finBasis ℝ (CoordinateSpace n)).addHaar :=
      (Complex.ofRealCLM.comp v).locallyIntegrableOn_comp
        ((u.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, CoordinateSpace n)
          (G := V)).locallyIntegrableOn_target p.chart (hpt ▸ p.source_subset) hpc)
    rw [Measure.isAddLeftInvariant_eq_smul volume (Module.finBasis ℝ (CoordinateSpace n)).addHaar]
    exact h.smul_measure ENNReal.coe_ne_top
  rw [chartComponent_ofSection_of_eq p hpt hpc u v,
    Distribution.ofFun_addHaar_eq_smul _ _ volume, ← Complex.coe_smul,
    Distribution.cutoffTempered_smul,
    Distribution.cutoffTempered_ofFun_eq hloc φ (g := G.toLp 2 volume)
      ((G.coeFn_toLp 2 volume).trans (Filter.Eventually.of_forall fun y ↦ (hG y).symm)),
    Lp.toTemperedDistribution_toLp_eq]

/-! ### A square chart partition in preferred charts -/

/-- The real coordinate functionals of the fixed basis of `V →L[ℝ] ℝ` have dual vectors: every
`v ∈ V` is `∑ⱼ bⱼ(v) wⱼ`. -/
private theorem exists_sum_finBasis_smul_eq :
    ∃ w : Fin (Module.finrank ℝ (V →L[ℝ] ℝ)) → V,
      ∀ v, ∑ j, Module.finBasis ℝ (V →L[ℝ] ℝ) j v • w j = v := by
  set B := Module.finBasis ℝ (V →L[ℝ] ℝ)
  let L : V →ₗ[ℝ] (Fin (Module.finrank ℝ (V →L[ℝ] ℝ)) → ℝ) :=
    LinearMap.pi fun j ↦ (B j : V →L[ℝ] ℝ).toLinearMap
  have hL : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun f ↦ ?_
    rw [← B.sum_repr f, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_zero]
    exact Or.inr (congr_fun hv j)
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective hL
  refine ⟨fun j ↦ g (Pi.single j 1), fun v ↦ ?_⟩
  have hLv : L v = ∑ j, B j v • (Pi.single j 1 : Fin _ → ℝ) := by
    ext k
    simp [L, Finset.sum_apply, Pi.single_apply]
  calc ∑ j, B j v • g (Pi.single j 1) = g (L v) := by rw [hLv, map_sum]; simp [map_smul]
    _ = v := LinearMap.congr_fun hg v

variable (n M V E) in
/-- A square chart partition of the dual-density bundle of `E` whose charts are restrictions of the
preferred charts at points `center i` and whose frames are the preferred frames of the dual-density
bundle there, with the auxiliary cutoffs through which `H^s(M; E)` is compared with it. -/
private structure PreferredPartition where
  m : ℕ
  A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  center : Fin m → M
  trivialization_eq : ∀ i, (A.chartData i).trivialization = trivializationAt (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (center i)
  chart_mem : ∀ i, (A.chartData i).chart ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M
  chart_eq : ∀ i, ∀ x ∈ (A.chartData i).chart.source,
    (A.chartData i).chart x = extChartAt 𝓘(ℝ, CoordinateSpace n) (center i) x
  chart_symm_eq : ∀ i, ∀ y ∈ (A.chartData i).chart.target,
    (A.chartData i).chart.symm y = (extChartAt 𝓘(ℝ, CoordinateSpace n) (center i)).symm y
  source_subset : ∀ i, (A.chartData i).chart.source ⊆ (trivializationAt V E (center i)).baseSet
  θ : ∀ i, 𝓓(⟨(A.chartData i).chart.target, (A.chartData i).chart.open_target⟩, ℝ)
  θ_eq_one : ∀ i, ∀ y ∈ (A.chartSupport i : Set (CoordinateSpace n)), θ i y = 1
  ρ₀ : Fin m → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
  tsupport_ρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (trivializationAt V E (center i)).baseSet
  ρ₀_eq_one : ∀ i, ∀ x ∈ tsupport (A.cutoff i), ρ₀ i x = 1
  w : Fin (Module.finrank ℝ (V →L[ℝ] ℝ)) → V
  sum_smul_w : ∀ v, ∑ j, Module.finBasis ℝ (V →L[ℝ] ℝ) j v • w j = v

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℂ V] [∀ x, Module ℂ (E x)]
  [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- The preferred chart at `x`, restricted to the base sets of the preferred trivializations of `E`
and of its dual-density bundle at `x`. -/
private theorem exists_restr_chartAt (x : M) :
    ∃ c : OpenPartialHomeomorph M (CoordinateSpace n),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M ∧ x ∈ c.source ∧
      c.source ⊆ (trivializationAt (V →L[ℝ] ℝ)
        (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) x).baseSet ∩
          (trivializationAt V E x).baseSet ∧
      (∀ y ∈ c.source, c y = extChartAt 𝓘(ℝ, CoordinateSpace n) x y) ∧
      ∀ z ∈ c.target, c.symm z = (extChartAt 𝓘(ℝ, CoordinateSpace n) x).symm z := by
  set S := (trivializationAt (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) x).baseSet ∩
      (trivializationAt V E x).baseSet
  have hS : IsOpen S := (trivializationAt (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) x).open_baseSet.inter
      (trivializationAt V E x).open_baseSet
  have hsrc := OpenPartialHomeomorph.restr_source' (chartAt (CoordinateSpace n) x) S hS
  refine ⟨(chartAt (CoordinateSpace n) x).restr S,
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hS, ?_,
    hsrc.trans_subset inter_subset_right, fun y _ ↦ by simp, fun z _ ↦ by simp⟩
  rw [hsrc]
  exact ⟨mem_chart_source _ x, FiberBundle.mem_baseSet_trivializationAt' x,
    FiberBundle.mem_baseSet_trivializationAt' x⟩

omit [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
private theorem nonempty_preferredPartition : Nonempty (PreferredPartition n M V E) := by
  choose c hcmem hx hcS hcE hcE' using exists_restr_chartAt (n := n) (M := M) (V := V) (E := E)
  obtain ⟨B, hB⟩ := FiniteBundleAtlas.exists_closure_dom_subset (E := CoordinateSpace n) (F := V)
    (V := E) (fun x ↦ (c x).source) (fun x ↦ (c x).open_source) hx
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, CoordinateSpace n)
    isClosed_univ B.dom B.isOpen_dom fun y _ ↦ B.iUnion_dom.symm ▸ mem_univ y
  set cd : Fin B.n → ContMDiffSection.ChartTestData 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
      (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) ⊤ := fun i ↦
    { trivialization := trivializationAt (V →L[ℝ] ℝ)
        (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (B.center i)
      chart := c (B.center i)
      contMDiffOn_chart := contMDiffOn_of_mem_maximalAtlas (hcmem _)
      source_subset := (hcS _).trans inter_subset_left }
  set A := SquareChartPartition.ofIsSubordinate B ρ hρ cd
    (fun i ↦ contMDiffOn_symm_of_mem_maximalAtlas (hcmem _)) fun i ↦ subset_closure.trans (hB i)
  have hA (i : Fin B.n) : A.chartData i = cd i := by
    simp only [A, SquareChartPartition.ofIsSubordinate_chartData]
  have hsrcE (i : Fin B.n) :
      (A.chartData i).chart.source ⊆ (trivializationAt V E (B.center i)).baseSet := by
    rw [hA]
    exact (hcS _).trans inter_subset_right
  -- The cutoffs `θᵢ` and `ρ₀ᵢ`, and the vectors `wⱼ` dual to the basis of `V →L[ℝ] ℝ`.
  choose θ hθ _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(A.chartData i).chart.target, (A.chartData i).chart.open_target⟩)
    (A.chartSupport i).isCompact (A.chartSupport_subset_target i)
  choose f ρ₀ hf hρ₀ hρ₀O using fun i ↦ IsCompact.exists_nested_contMDiffMap_cutoffs
    𝓘(ℝ, CoordinateSpace n) (A.isCompact_tsupport_cutoff i)
    (trivializationAt V E (B.center i)).open_baseSet
    ((A.tsupport_cutoff_subset i).trans (hsrcE i))
  obtain ⟨w, hw⟩ := exists_sum_finBasis_smul_eq (V := V)
  exact ⟨{
    m := B.n
    A := A
    center := B.center
    trivialization_eq := fun i ↦ by rw [hA]
    chart_mem := fun i ↦ by rw [hA]; exact hcmem _
    chart_eq := fun i ↦ by rw [hA]; exact hcE _
    chart_symm_eq := fun i ↦ by rw [hA]; exact hcE' _
    source_subset := hsrcE
    θ := θ
    θ_eq_one := fun i y hy ↦ (hθ i).self_of_nhdsSet y hy
    ρ₀ := ρ₀
    tsupport_ρ₀ := hρ₀O
    ρ₀_eq_one := fun i x hx ↦ hρ₀ i x (subset_tsupport _ (Function.mem_support.2 (by
      rw [(hf i).self_of_nhdsSet x hx]
      exact one_ne_zero)))
    w := w
    sum_smul_w := hw }⟩

/-! ### The localizations of a smooth section in the preferred partition -/

/-- The complex-linear functional on `V` whose real part is the `j`-th basis vector of
`V →L[ℝ] ℝ`. -/
private def coordFunctional (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ))) : V →L[ℂ] ℂ :=
  StrongDual.extendRCLike (𝕜 := ℂ) (Module.finBasis ℝ (V →L[ℝ] ℝ) j)

namespace PreferredPartition

/-- The ratio of the Haar measure of the fixed basis of the model space to its volume. -/
private abbrev haarFactor : ℝ :=
  (Measure.addHaarScalarFactor (Module.finBasis ℝ (CoordinateSpace n)).addHaar volume : ℝ)

/-- The `i`-th cutoff read in the `i`-th chart, as a Schwartz function. -/
private def chartCutoffSchwartz (P : PreferredPartition n M V E)
    (i : Fin P.m) : 𝓢(CoordinateSpace n, ℂ) :=
  (P.A.chartCutoff i).hasCompactSupport.toSchwartzMap (P.A.chartCutoff i).contDiff

omit [T2Space M] [CompactSpace M] [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
private theorem chartCutoffSchwartz_apply (P : PreferredPartition n M V E)
    (i : Fin P.m) (y : CoordinateSpace n) :
    P.chartCutoffSchwartz i y = P.A.chartCutoff i y :=
  (rfl)

omit [T2Space M] [CompactSpace M] [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
private theorem tsupport_cutoff_subset_baseSet (P : PreferredPartition n M V E) (i : Fin P.m) :
    tsupport (P.A.cutoff i) ⊆ (trivializationAt V E (P.center i)).baseSet :=
  (P.A.tsupport_cutoff_subset i).trans (P.source_subset i)

/-- The Schwartz function `y ↦ χᵢ(cᵢ⁻¹ y) bⱼ(tᵢ u(cᵢ⁻¹ y))`, the localization of the distributional
section of a smooth section `u` in the slot `(i, j)` up to the Haar factor, written through the real
part of a chart reading of a frame coefficient of `u`. -/
private def localSchwartz (P : PreferredPartition n M V E)
    (i : Fin P.m) (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ)))
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) : 𝓢(CoordinateSpace n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (P.chartCutoffSchwartz i : CoordinateSpace n → ℂ)
    (SchwartzMap.postcompCLM (Complex.ofRealCLM ∘L Complex.reCLM)
      ((P.A.chartData i).chart.cutoffPushforwardSchwartz (P.chart_mem i) (P.θ i)
        ((trivializationAt V E (P.center i)).cutoffFrameCoeff (P.ρ₀ i) (P.tsupport_ρ₀ i)
          (coordFunctional j) u)))

omit [T2Space M] [CompactSpace M] [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- Where the `i`-th cutoff read in the chart does not vanish, the point lies in the chart support,
and its preimage in the support of the cutoff. -/
private theorem mem_of_chartCutoff_ne_zero (P : PreferredPartition n M V E)
    {i : Fin P.m} {y : CoordinateSpace n}
    (hy : P.A.chartCutoff i y ≠ 0) :
    y ∈ (P.A.chartData i).chart.target ∧
      (P.A.chartData i).chart.symm y ∈ tsupport (P.A.cutoff i) := by
  by_cases hyt : y ∈ (P.A.chartData i).chart.target
  · refine ⟨hyt, subset_tsupport _ fun h ↦ hy ?_⟩
    rw [SquareChartPartition.chartCutoff_apply_of_mem _ hyt, h, Complex.ofReal_zero]
  · exact absurd (SquareChartPartition.chartCutoff_apply_of_notMem _ hyt) hy

omit [T2Space M] [CompactSpace M] in
private theorem localSchwartz_apply (P : PreferredPartition n M V E)
    (i : Fin P.m) (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ)))
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : CoordinateSpace n) :
    P.localSchwartz i j u y = P.A.chartCutoff i y *
      (Module.finBasis ℝ (V →L[ℝ] ℝ) j
        (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) V u (P.center i) y) : ℂ) := by
  rw [localSchwartz,
    SchwartzMap.smulLeftCLM_apply_apply (P.chartCutoffSchwartz i).hasTemperateGrowth,
    chartCutoffSchwartz_apply, smul_eq_mul]
  by_cases hy : P.A.chartCutoff i y = 0
  · rw [hy, zero_mul, zero_mul]
  obtain ⟨hyt, hys⟩ := P.mem_of_chartCutoff_ne_zero hy
  have hθ : P.θ i y = 1 := P.θ_eq_one i y <| by
    rw [SquareChartPartition.coe_chartSupport]
    exact ⟨_, hys, (P.A.chartData i).chart.right_inv hyt⟩
  have hb := P.source_subset i ((P.A.chartData i).chart.map_target hyt)
  congr 1
  simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearMap.comp_apply,
    OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply, hθ, one_smul,
    Bundle.Trivialization.cutoffFrameCoeff_apply, P.ρ₀_eq_one i _ hys,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) _ hb, Complex.reCLM_apply,
    Complex.ofRealCLM_apply, coordFunctional, FirstJetBundle.localRep_apply]
  rw [← RCLike.re_to_complex, StrongDual.re_extendRCLike_apply, P.chart_symm_eq i y hyt]

/-- **The localization of a smooth section in a preferred chart.** In the slot `(i, j)`, the
distributional section of a smooth section `u` localizes to the Haar factor times
`P.localSchwartz i j u`. -/
private theorem localization_ofSection (P : PreferredPartition n M V E)
    (i : Fin P.m) (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ)))
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    P.A.localization i j (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V u) =
      (haarFactor (n := n) : ℂ) • (P.localSchwartz i j u : 𝓢'(CoordinateSpace n, ℂ)) := by
  rw [SquareChartPartition.localization_apply]
  exact cutoffTempered_chartComponent_ofSection_of_eq _
    (P.trivialization_eq i) (P.chart_eq i) u _ _ fun y ↦ (P.localSchwartz_apply i j u y).symm

end PreferredPartition

section Comparison

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)

namespace PreferredPartition

/-- The tuple of chart readings of `H^s(M; E)` that become the localizations in `P`: in the slot
`(i, j)`, the Haar factor times `χᵢ` times the real part of the reading of the frame coefficient
`ρ₀ᵢ (bⱼ ⊗ ℂ)(tᵢ ·)` through `θᵢ`. -/
private def toSobolev (P : PreferredPartition n M V E) (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℝ]
      PiLp 2 fun _ : Fin P.m × Fin (Module.finrank ℝ (V →L[ℝ] ℝ)) ↦ H^{s}(CoordinateSpace n, ℂ) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun k ↦ (haarFactor (n := n) : ℂ) •
      (((BesselPotentialSpace.smulLeftCLM s (P.chartCutoffSchwartz k.1)).restrictScalars ℝ) ∘L
        BesselPotentialSpace.reCLM s 2 ∘L
          (sectionChartSobolevReading he ψ t ρ hρ b (P.chart_mem k.1) (P.θ k.1)
            (trivializationAt V E (P.center k.1)) (P.ρ₀ k.1) (P.tsupport_ρ₀ k.1)
            (coordFunctional k.2) s).restrictScalars ℝ)

variable {he ψ t ρ hρ b}

omit [CompactSpace M] in
private theorem toSobolev_toSectionChartSobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (k : Fin P.m × Fin (Module.finrank ℝ (V →L[ℝ] ℝ))) :
    P.toSobolev he ψ t ρ hρ b s (toSectionChartSobolevSpace he ψ t ρ hρ b s u) k =
      (haarFactor (n := n) : ℂ) •
        SchwartzMap.toBesselPotentialSpaceCLM s 2 (P.localSchwartz k.1 k.2 u) := by
  simp only [toSobolev, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
    ContinuousLinearMap.pi_apply]
  rw [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.coe_restrictScalars',
    sectionChartSobolevReading_toSectionChartSobolevSpace he ψ t ρ hρ b (P.chart_mem k.1)
      (P.θ k.1) (trivializationAt V E (P.center k.1)) (P.ρ₀ k.1)
      (P.tsupport_ρ₀ k.1) (coordFunctional k.2) hψ hρψ,
    BesselPotentialSpace.reCLM_toBesselPotentialSpaceCLM,
    BesselPotentialSpace.smulLeftCLM_toBesselPotentialSpaceCLM, localSchwartz]

private theorem toSobolev_mem_sobolevSpace_of_smooth (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    P.toSobolev he ψ t ρ hρ b s (toSectionChartSobolevSpace he ψ t ρ hρ b s u) ∈
      P.A.sobolevSpace s := by
  refine (P.A.mem_sobolevSpace_iff_exists_localization s).2
    ⟨BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V u, fun k ↦ ?_⟩
  rw [P.toSobolev_toSectionChartSobolevSpace hψ hρψ, BesselPotentialSpace.toDistr_smul,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, P.localization_ofSection]

private theorem toSobolev_mem_sobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (w : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    P.toSobolev he ψ t ρ hρ b s w ∈ P.A.sobolevSpace s :=
  (LinearMap.denseRange_toRangeClosure (sectionChartReading he ψ t ρ hρ b s)).induction_on w
    ((P.A.isClosed_sobolevSpace s).preimage (P.toSobolev he ψ t ρ hρ b s).continuous)
    (P.toSobolev_mem_sobolevSpace_of_smooth hψ hρψ s)

variable (he ψ t ρ hρ b) in
/-- The comparison map `H^s(M; E) → H^s(P)`, extending `u ↦ ofSection u` on smooth sections
(`PreferredPartition.toSobolevSpace_toSectionChartSobolevSpace`). -/
private def toSobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℝ] P.A.sobolevSpace s :=
  (P.toSobolev he ψ t ρ hρ b s).codRestrict _ (P.toSobolev_mem_sobolevSpace hψ hρψ s)

private theorem toSobolevSpace_toSectionChartSobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    P.toSobolevSpace he ψ t ρ hρ b hψ hρψ s (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      P.A.ofContMDiffSection s u := by
  refine P.A.toDistribution_injective s ?_
  rw [SquareChartPartition.toDistribution_ofContMDiffSection,
    SquareChartPartition.toDistribution_apply,
    ← P.A.reconstruction_localization (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V u)]
  congr 1
  funext k
  rw [toSobolevSpace, ContinuousLinearMap.coe_codRestrict_apply,
    P.toSobolev_toSectionChartSobolevSpace hψ hρψ, BesselPotentialSpace.toDistr_smul,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, P.localization_ofSection]

/-- The cut-off frame section `x ↦ χᵢ(x) tᵢ⁻¹ wⱼ` of `E` along which the slot `(i, j)` of `H^s(P)`
is pulled back into `H^s(M; E)`. -/
private def frameSection (P : PreferredPartition n M V E)
    (i : Fin P.m) (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ))) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
  (trivializationAt V E (P.center i)).cutoffFrameSection (P.A.cutoff i)
    (P.tsupport_cutoff_subset_baseSet i) (P.w j)

variable (he ψ t ρ hρ b) in
/-- The inverse comparison map `H^s(P) → H^s(M; E)`: the sum over the slots `(i, j)` of the
pullbacks through `θᵢ` in the `i`-th chart along `frameSection i j`, divided by the Haar factor. -/
private def ofSobolev (P : PreferredPartition n M V E) (s : ℝ) :
    (PiLp 2 fun _ : Fin P.m × Fin (Module.finrank ℝ (V →L[ℝ] ℝ)) ↦
      H^{s}(CoordinateSpace n, ℂ)) →L[ℝ] sectionChartSobolevSpace he ψ t ρ hρ b s :=
  ((haarFactor (n := n) : ℂ))⁻¹ • ∑ k,
    ((sectionChartSobolevPullback he ψ t ρ hρ b (P.chart_mem k.1) (P.θ k.1)
      (P.frameSection k.1 k.2) s).restrictScalars ℝ) ∘L
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin P.m × Fin (Module.finrank ℝ (V →L[ℝ] ℝ)) ↦
          H^{s}(CoordinateSpace n, ℂ)) k

omit [CompactSpace M] in
/-- In the slot `(i, j)`, the pullback of the localization of a smooth section `u` along the frame
section is `χᵢ² tᵢ⁻¹ (bⱼ(tᵢ u) wⱼ)`. -/
private theorem pullback_smul_frameSection_apply (P : PreferredPartition n M V E)
    (i : Fin P.m) (j : Fin (Module.finrank ℝ (V →L[ℝ] ℝ)))
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    ((P.A.chartData i).chart.complexCutoffPullback (P.chart_mem i) (P.θ i)
        (ContMDiffMap.ofContDiff (P.localSchwartz i j u) ((P.localSchwartz i j u).smooth ⊤)) •
          P.frameSection i j) x =
      ((P.A.cutoff i x : ℂ) ^ 2) • (trivializationAt V E (P.center i)).symmL ℂ x
        ((Module.finBasis ℝ (V →L[ℝ] ℝ) j (trivializationAt V E (P.center i) ⟨x, u x⟩).2 : ℂ) •
          P.w j) := by
  rw [ContMDiffSection.smul_apply_of_normedAlgebra, frameSection,
    Bundle.Trivialization.cutoffFrameSection_apply]
  by_cases hx : P.A.cutoff i x = 0
  · simp [hx]
  have hxs : x ∈ tsupport (P.A.cutoff i) := subset_tsupport _ hx
  have hxc := P.A.tsupport_cutoff_subset i hxs
  have hxb := P.tsupport_cutoff_subset_baseSet i hxs
  have hcx : (P.A.chartData i).chart x ∈ (P.A.chartSupport i : Set (CoordinateSpace n)) := by
    rw [SquareChartPartition.coe_chartSupport]
    exact ⟨x, hxs, rfl⟩
  rw [OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem _ _ _ hxc, P.θ_eq_one i _ hcx,
    one_smul, ContMDiffMap.coe_ofContDiff, localSchwartz_apply,
    SquareChartPartition.chartCutoff_apply_of_mem _ ((P.A.chartData i).chart.map_source hxc),
    (P.A.chartData i).chart.left_inv hxc, FirstJetBundle.localRep_apply,
    ← P.chart_symm_eq i _ ((P.A.chartData i).chart.map_source hxc),
    (P.A.chartData i).chart.left_inv hxc,
    ← Trivialization.symmL_apply (R := ℝ) _ hxb, ← map_smul,
    Trivialization.symmL_apply (R := ℝ) _ hxb, ← Trivialization.symmL_apply (R := ℂ) _ hxb,
    ← map_smul, ← map_smul, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 2
  ring

omit [CompactSpace M] in
/-- **The pullbacks recover a smooth section from its localizations.** Summed over the slots, the
pullbacks of the localizations of a smooth section `u` along the frame sections give back `u`. -/
private theorem sum_pullback_smul_frameSection (P : PreferredPartition n M V E)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∑ k : Fin P.m × Fin (Module.finrank ℝ (V →L[ℝ] ℝ)),
        (P.A.chartData k.1).chart.complexCutoffPullback (P.chart_mem k.1) (P.θ k.1)
          (ContMDiffMap.ofContDiff (P.localSchwartz k.1 k.2 u)
            ((P.localSchwartz k.1 k.2 u).smooth ⊤)) • P.frameSection k.1 k.2 = u := by
  ext x
  rw [ContMDiffSection.coe_sum, Finset.sum_apply, Fintype.sum_prod_type]
  simp_rw [pullback_smul_frameSection_apply, ← Finset.smul_sum,
    ← map_sum, Complex.coe_smul, P.sum_smul_w]
  have hi (i : Fin P.m) : ((P.A.cutoff i x : ℂ) ^ 2) • (trivializationAt V E (P.center i)).symmL ℂ x
      (trivializationAt V E (P.center i) ⟨x, u x⟩).2 = ((P.A.cutoff i x ^ 2 : ℝ) : ℂ) • u x := by
    by_cases hx : P.A.cutoff i x = 0
    · simp [hx]
    rw [Trivialization.symmL_apply (R := ℂ) _
        (P.tsupport_cutoff_subset_baseSet i (subset_tsupport _ hx)),
      Trivialization.symm_apply_apply_mk _
        (P.tsupport_cutoff_subset_baseSet i (subset_tsupport _ hx)), Complex.ofReal_pow]
  simp_rw [hi, ← Finset.sum_smul, ← Complex.ofReal_sum, P.A.sum_sq_cutoff, Complex.ofReal_one,
    one_smul]

private theorem haarFactor_ne_zero : haarFactor (n := n) ≠ 0 :=
  NNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'

omit [CompactSpace M] in
private theorem ofSobolev_toSobolev_toSectionChartSobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    P.ofSobolev he ψ t ρ hρ b s
        (P.toSobolev he ψ t ρ hρ b s (toSectionChartSobolevSpace he ψ t ρ hρ b s u)) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s u := by
  simp only [ofSobolev, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, P.toSobolev_toSectionChartSobolevSpace hψ hρψ,
    ContinuousLinearMap.coe_restrictScalars', map_smul,
    sectionChartSobolevPullback_toBesselPotentialSpaceCLM]
  rw [← Finset.smul_sum, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 haarFactor_ne_zero), one_smul, ← map_sum,
    P.sum_pullback_smul_frameSection]

private theorem ofSobolev_comp_toSobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    (P.ofSobolev he ψ t ρ hρ b s ∘L (P.A.sobolevSpace s).subtypeL) ∘L
        P.toSobolevSpace he ψ t ρ hρ b hψ hρψ s = .id ℝ _ := by
  ext1 w
  refine (LinearMap.denseRange_toRangeClosure (sectionChartReading he ψ t ρ hρ b s)).induction_on
    (p := fun w ↦ ((P.ofSobolev he ψ t ρ hρ b s ∘L (P.A.sobolevSpace s).subtypeL) ∘L
      P.toSobolevSpace he ψ t ρ hρ b hψ hρψ s) w = ContinuousLinearMap.id ℝ _ w) w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    toSobolevSpace, ContinuousLinearMap.coe_codRestrict_apply,
    P.ofSobolev_toSobolev_toSectionChartSobolevSpace hψ hρψ, ContinuousLinearMap.id_apply]

private theorem toSobolevSpace_comp_ofSobolev (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    P.toSobolevSpace he ψ t ρ hρ b hψ hρψ s ∘L
        (P.ofSobolev he ψ t ρ hρ b s ∘L (P.A.sobolevSpace s).subtypeL) = .id ℝ _ := by
  ext1 T
  refine (P.A.denseRange_ofContMDiffSection s).induction_on
    (p := fun T ↦ (P.toSobolevSpace he ψ t ρ hρ b hψ hρψ s ∘L
      (P.ofSobolev he ψ t ρ hρ b s ∘L (P.A.sobolevSpace s).subtypeL)) T =
        ContinuousLinearMap.id ℝ _ T) T
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [← P.toSobolevSpace_toSectionChartSobolevSpace (t := t) (hρ := hρ) (b := b) hψ hρψ,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    toSobolevSpace, ContinuousLinearMap.coe_codRestrict_apply,
    P.ofSobolev_toSobolev_toSectionChartSobolevSpace hψ hρψ, ContinuousLinearMap.id_apply]

variable (he ψ t ρ hρ b) in
/-- The comparison of `H^s(M; E)` with `H^s(P)`, as a continuous linear equivalence. -/
private def equiv (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s ≃L[ℝ] P.A.sobolevSpace s :=
  .ofContinuousLinearMap (P.toSobolevSpace he ψ t ρ hρ b hψ hρψ s)
    (P.ofSobolev he ψ t ρ hρ b s ∘L (P.A.sobolevSpace s).subtypeL)
    (P.toSobolevSpace_comp_ofSobolev hψ hρψ s) (P.ofSobolev_comp_toSobolevSpace hψ hρψ s)

private theorem equiv_toSectionChartSobolevSpace (P : PreferredPartition n M V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    P.equiv he ψ t ρ hρ b hψ hρψ s (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      P.A.ofContMDiffSection s u :=
  P.toSobolevSpace_toSectionChartSobolevSpace hψ hρψ s u

end PreferredPartition

namespace SquareChartPartition

variable {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  (A : SquareChartPartition ι' 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))

/-- **The chart Sobolev space of a bundle is its distributional Sobolev space.** On a compact
manifold, for a chart partition `(eᵢ, ψᵢ, tᵢ, ρᵢ, b)` defining the Sobolev space `H^s(M; E)` of
chart readings (`TauCeti.sectionChartSobolevSpace`) and a square chart partition `A` of the
dual-density bundle of `E`, the continuous linear equivalence `H^s(M; E) ≃ H^s(A)` with the space of
distributional sections of `E` that are `H^s` with respect to `A`, which sends a smooth section to
its distributional section
(`TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv_toSectionChartSobolevSpace`). -/
def sectionChartSobolevSpaceEquiv (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s ≃L[ℝ] A.sobolevSpace s :=
  let P : PreferredPartition n M V E := nonempty_preferredPartition.some
  (P.equiv he ψ t ρ hρ b hψ hρψ s).trans (P.A.sobolevSpaceCongr A s)

variable {he ψ t ρ hρ b}

/-- The equivalence `H^s(M; E) ≃ H^s(A)` sends a smooth section to its distributional section. -/
@[simp]
theorem sectionChartSobolevSpaceEquiv_toSectionChartSobolevSpace
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    A.sectionChartSobolevSpaceEquiv he ψ t ρ hρ b hψ hρψ s
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) = A.ofContMDiffSection s u := by
  refine A.toDistribution_injective s ?_
  rw [sectionChartSobolevSpaceEquiv, ContinuousLinearEquiv.trans_apply,
    PreferredPartition.equiv_toSectionChartSobolevSpace, toDistribution_sobolevSpaceCongr_apply,
    toDistribution_ofContMDiffSection, toDistribution_ofContMDiffSection]

/-- The inverse of the equivalence `H^s(M; E) ≃ H^s(A)` sends the distributional section of a
smooth section to its chart readings. -/
@[simp]
theorem sectionChartSobolevSpaceEquiv_symm_ofContMDiffSection
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (A.sectionChartSobolevSpaceEquiv he ψ t ρ hρ b hψ hρψ s).symm (A.ofContMDiffSection s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s u := by
  rw [ContinuousLinearEquiv.symm_apply_eq,
    sectionChartSobolevSpaceEquiv_toSectionChartSobolevSpace]

/-- The equivalences `H^s(M; E) ≃ H^s(A)` for two square chart partitions `A` and `B` are related by
the identification `H^s(A) ≃ H^s(B)` of `TauCeti.SquareChartPartition.sobolevSpaceCongr`. -/
@[simp]
theorem sectionChartSobolevSpaceEquiv_trans_sobolevSpaceCongr
    (B : SquareChartPartition κ' 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
      (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    (A.sectionChartSobolevSpaceEquiv he ψ t ρ hρ b hψ hρψ s).trans (A.sobolevSpaceCongr B s) =
      B.sectionChartSobolevSpaceEquiv he ψ t ρ hρ b hψ hρψ s := by
  refine ContinuousLinearEquiv.ext <| funext fun w ↦
    (LinearMap.denseRange_toRangeClosure (sectionChartReading he ψ t ρ hρ b s)).induction_on w
      (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ B.toDistribution_injective s ?_
  simp

end SquareChartPartition

end Comparison

end TauCeti
