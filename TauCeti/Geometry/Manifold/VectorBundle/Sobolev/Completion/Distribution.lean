/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
import TauCeti.Analysis.InnerProductSpace.Complex
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Limit

/-!
# Sobolev sections of the chart scale are distributional sections

Let `M` be a compact manifold modelled on `ℝⁿ` and `E → M` a smooth complex vector bundle of finite
rank. The Sobolev space `H^s(M; E)` of chart readings (`TauCeti.sectionChartSobolevSpace`), for
charts `eᵢ` with cutoffs `ψᵢ` whose readings on `M` add up to `1`, trivializations `tᵢ` with
functions `ρᵢ` equal to `1` on `eᵢ⁻¹(supp ψᵢ)` and a basis `(b_k)` of the model fibre, is defined
as the closure of the chart readings of the smooth sections in the Hilbert sum `⨁ᵢₖ H^s(ℝⁿ)`, for
every real order `s`. Its elements are therefore not a priori sections or distributions. This file
shows that they are distributional sections of `E` (`TauCeti.BundleDistribution`), the continuous
linear functionals on the dual-density tests `Γ_c(Hom(E, |Λ|))`.

* **The pairing with a test.** For a dual-density test `φ`, the pairing `u ↦ ∫ φ (u)` of smooth
  sections is bounded in the norm of `H^s(M; E)`, so it extends continuously to `H^s(M; E)`.
  Reading `φ` as `⟪w, ·⟫ ρ` through a smooth fibre metric and a Riemannian density `ρ`
  (`TauCeti.BundleTest.dualDensityCLE`), `∫ φ (u)` is the real part of the `L²` pairing
  `∫ ⟪w, u⟫_ℂ dV`, which is bounded in every Sobolev norm
  (`TauCeti.exists_norm_integral_complexInnerSection_le_norm_sectionChartReading`). The metric and
  the density enter only the proofs.
* **Continuity in the test.** For a fixed `x ∈ H^s(M; E)`, choose smooth sections `uₖ` tending to
  `x`. The extended pairings `φ ↦ ⟨x, φ⟩` are the pointwise limit of the distributional sections of
  the `uₖ`, so they form a distributional section by the Banach–Steinhaus theorem for bundle tests
  (`TauCeti.BundleTest.continuous_of_tendsto`). This is
  `TauCeti.sectionChartSobolevToBundleDistribution`. On smooth sections it is
  `TauCeti.BundleDistribution.ofSection`
  (`TauCeti.sectionChartSobolevToBundleDistribution_toSectionChartSobolevSpace`), its value on a
  test depends continuously on `x`
  (`TauCeti.continuous_sectionChartSobolevToBundleDistribution_apply`), and it commutes with the
  inclusions `H^s(M; E) ⊆ H^r(M; E)`
  (`TauCeti.sectionChartSobolevToBundleDistribution_sectionChartSobolevInclusion`).
* **Injectivity.** Choose a smooth fibre metric invariant under multiplication by `i`. The pairings
  of `x` with the tests `⟪v, ·⟫ ρ` and `⟪i v, ·⟫ ρ` are the real and imaginary parts of the pairing
  `⟨v, x⟩` of `H^s(M; E)` with the smooth section `v` (`TauCeti.sectionChartSobolevPairing`), and
  these pairings determine `x` (`TauCeti.eq_of_forall_sectionChartSobolevPairing_eq`). So the map
  is injective (`TauCeti.sectionChartSobolevToBundleDistribution_injective`).

Thus the operators of the Sobolev scale, such as the extensions of pseudodifferential operators
(`TauCeti.sectionChartSobolevExtension`), act between spaces of distributional sections, and can be
compared with their actions on distributions.

## Main definitions

* `TauCeti.sectionChartSobolevToBundleDistribution`: the distributional section of an element of
  `H^s(M; E)`.

## Main results

* `TauCeti.sectionChartSobolevToBundleDistribution_toSectionChartSobolevSpace`: it extends the
  distributional sections of smooth sections.
* `TauCeti.continuous_sectionChartSobolevToBundleDistribution_apply`: its value on each test is
  continuous on `H^s(M; E)`.
* `TauCeti.sectionChartSobolevToBundleDistribution_sectionChartSobolevInclusion`: it does not depend
  on the order.
* `TauCeti.sectionChartSobolevToBundleDistribution_injective`: it is injective.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles on compact manifolds as spaces of distributional
  sections).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distribution densities and distributional sections on manifolds).
-/

public section

noncomputable section

open Bundle Set MeasureTheory Filter Topology
open scoped ContDiff Manifold Distributions RealInnerProductSpace CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

-- A smooth Riemannian metric on `M` is continuous.
local instance [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞)

/-! ### The pairing with dual-density tests through a fibre metric -/

section Metric

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}

/-- **Dual-density tests through a fibre metric.** For a smooth fibre metric `g` given by the fibre
inner products and the Riemannian density `ρ` of a metric on `M`, a smooth section `u` pairs with
the dual-density test `⟪w, ·⟫ ρ` of a test `w` as the real part of `∫ ⟪w, u⟫_ℂ dV`. -/
private theorem ofSection_dualDensityCLE_apply
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hg : ∀ x (v w : E x), g.inner x v w = ⟪v, w⟫)
    (w : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    BundleDistribution.ofSection _ V (⇑u)
        (BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero w) =
      (∫ x, ContMDiffSection.complexInnerSection
        ((BundleTest.ofCompactlySupported _ V E).symm w).val u x
          ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).re := by
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  set w' := ((BundleTest.ofCompactlySupported _ V E).symm w).val
  have hw' : IsCompact w'.tsupport :=
    ContMDiffSection.mem_compactlySupported.1
      ((BundleTest.ofCompactlySupported _ V E).symm w).property
  rw [BundleDistribution.ofSection_apply (u.contMDiff.continuous.locallyIntegrableSection _)]
  calc integralDensity (fun x ↦ BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero w x
        (u x))
      = integralDensity (fun x ↦ ⟪w' x, u x⟫ •
          riemannianDensitySection 𝓘(ℝ, CoordinateSpace n) M x) := by
        congr 1
        funext x
        rw [BundleTest.dualDensityCLE_apply_apply, hg]
    _ = ∫ x, ⟪w' x, u x⟫ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M :=
        integralDensity_inner_smul_riemannianDensitySection (.inl hw')
    _ = ∫ x, (ContMDiffSection.complexInnerSection w' u x).re
          ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M := integral_congr_ae (.of_forall fun x ↦ by
        simp [ContMDiffSection.complexInnerSection_apply, extendRCLike_innerₗ_apply])
    _ = _ := integral_re (ContMDiffSection.integrable_complexInnerSection (.inl hw'))

/-- **The pairing with a dual-density test is bounded in every Sobolev norm.** Through a fibre
metric `g` given by the fibre inner products, a dual-density test is `⟪w, ·⟫ ρ` for a test `w`, and
the pairing of a smooth section `u` with it is the real part of the `L²` pairing `∫ ⟪w, u⟫_ℂ dV`,
which is bounded by the chart norms of `u` of every real order. -/
private theorem exists_norm_ofSection_apply_le_of_metric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hg : ∀ x (v w : E x), g.inner x v w = ⟪v, w⟫)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖BundleDistribution.ofSection _ V (⇑u) φ‖ ≤ C * ‖sectionChartReading he ψ t ρ hρ b s u‖ := by
  set w := (BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero).symm φ
  obtain ⟨C, hC⟩ := exists_norm_integral_complexInnerSection_le_norm_sectionChartReading he ψ t ρ
    hρ b hasSmoothPositiveDensity_riemannianVolume hψ hρψ s
    ((BundleTest.ofCompactlySupported _ V E).symm w).val
  refine ⟨C, fun u ↦ ?_⟩
  rw [← (BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero).apply_symm_apply φ,
    ofSection_dualDensityCLE_apply g hg]
  exact (Complex.abs_re_le_norm _).trans (hC u)

end Metric

/-! ### The distributional section of an element of `H^s(M; E)` -/

section Distribution

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)

/-- The pairing `u ↦ ∫ φ (u)` of the smooth sections of `E` with a dual-density test `φ`, as a real
linear functional. -/
private def ofSectionApplyₗ (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℝ] ℝ where
  toFun u := BundleDistribution.ofSection _ V (⇑u) φ
  map_add' u u' := by
    rw [ContMDiffSection.coe_add, Pi.add_def,
      BundleDistribution.ofSection_add (u.contMDiff.continuous.locallyIntegrableSection _)
        (u'.contMDiff.continuous.locallyIntegrableSection _), add_apply]
  map_smul' c u := by
    rw [ContMDiffSection.coe_smul, BundleDistribution.ofSection_smul, smul_apply,
      RingHom.id_apply]

variable {he ψ t ρ hρ b}
variable (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

include hψ hρψ in
/-- **The pairing with a dual-density test is bounded in every Sobolev norm**: for every
dual-density test `φ` and real order `s`, `|∫ φ (u)| ≤ C ‖u‖_{H^s(M; E)}` for all smooth sections
`u`. The proof reads `φ` through a smooth fibre metric and a Riemannian density, which do not
appear in the statement. -/
private theorem exists_norm_ofSectionApplyₗ_le (s : ℝ)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E) :
    ∃ C, ∀ u, ‖ofSectionApplyₗ φ u‖ ≤
      C * ‖(toSectionChartSobolevSpace he ψ t ρ hρ b s).restrictScalars ℝ u‖ := by
  suffices h : ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖BundleDistribution.ofSection _ V (⇑u) φ‖ ≤ C * ‖sectionChartReading he ψ t ρ hρ b s u‖ by
    obtain ⟨C, hC⟩ := h
    refine ⟨C, fun u ↦ ?_⟩
    rw [LinearMap.coe_restrictScalars, ← Submodule.norm_coe, LinearMap.coe_toRangeClosure]
    exact hC u
  have : ∀ x, ContinuousConstSMul ℂ (E x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ V E x
    inferInstance
  obtain ⟨g, -⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := V) (V := E)
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E :=
    Bundle.instIsContMDiffRiemannianBundle g
  refine of_forall_riemannianBundle (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) fun {_ _} ↦ ?_
  borelize M
  -- The fibre inner products are those of the metric `g` just installed.
  exact exists_norm_ofSection_apply_le_of_metric (t := t) (hρ := hρ) (b := b) g
    (fun _ _ _ ↦ rfl) hψ hρψ s φ

variable (he ψ t ρ hρ b) in
/-- The continuous extension to `H^s(M; E)` of the pairing `u ↦ ∫ φ (u)` with a dual-density
test `φ`. -/
private def dualDensityPairing (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E) (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℝ] ℝ :=
  (ofSectionApplyₗ φ).extendOfNorm ((toSectionChartSobolevSpace he ψ t ρ hρ b s).restrictScalars ℝ)

include hψ hρψ in
private theorem dualDensityPairing_toSectionChartSobolevSpace
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    dualDensityPairing he ψ t ρ hρ b φ s (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      BundleDistribution.ofSection _ V (⇑u) φ :=
  LinearMap.extendOfNorm_eq (f := ofSectionApplyₗ φ)
    (e := (toSectionChartSobolevSpace he ψ t ρ hρ b s).restrictScalars ℝ)
    (sectionChartReading he ψ t ρ hρ b s).denseRange_toRangeClosure
    (exists_norm_ofSectionApplyₗ_le hψ hρψ s φ) u

omit [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] in
/-- Two continuous real linear functionals on `H^s(M; E)` agreeing on the smooth sections are
equal. -/
private theorem ext_toSectionChartSobolevSpace {s : ℝ}
    {f g : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℝ] ℝ}
    (h : ∀ u, f (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      g (toSectionChartSobolevSpace he ψ t ρ hρ b s u)) : f = g :=
  DFunLike.coe_injective <|
    (sectionChartReading he ψ t ρ hρ b s).denseRange_toRangeClosure.equalizer
    f.continuous g.continuous (funext h)

variable (he ψ t ρ hρ b) in
/-- The pairing of an element of `H^s(M; E)` with the dual-density tests, as a linear functional. -/
private def dualDensityPairingₗ {s : ℝ} (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ] ℝ where
  toFun φ := dualDensityPairing he ψ t ρ hρ b φ s x
  map_add' φ φ' := by
    rw [← add_apply]
    congr 1
    refine ext_toSectionChartSobolevSpace fun u ↦ ?_
    simp only [add_apply, dualDensityPairing_toSectionChartSobolevSpace hψ hρψ,
      map_add]
  map_smul' c φ := by
    rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← smul_apply]
    congr 1
    refine ext_toSectionChartSobolevSpace fun u ↦ ?_
    simp only [smul_apply, dualDensityPairing_toSectionChartSobolevSpace hψ hρψ,
      map_smul]

include hψ hρψ in
/-- The pairing of an element `x` of `H^s(M; E)` with the dual-density tests is continuous: it is
the pointwise limit of the distributional sections of smooth sections `uₖ` tending to `x`, so the
Banach–Steinhaus theorem applies. -/
private theorem continuous_dualDensityPairingₗ {s : ℝ}
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    Continuous (dualDensityPairingₗ he ψ t ρ hρ b hψ hρψ x) := by
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1
    ((sectionChartReading he ψ t ρ hρ b s).denseRange_toRangeClosure.closure_range ▸ mem_univ x)
  choose u hu using hy
  refine BundleTest.continuous_of_tendsto
    (fun k ↦ (BundleDistribution.ofSection _ V ⇑(u k) :
      DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E →L[ℝ] ℝ)) _ fun φ ↦ ?_
  have h := ((dualDensityPairing he ψ t ρ hρ b φ s).continuous.tendsto x).comp hyx
  refine h.congr fun k ↦ ?_
  rw [Function.comp_apply, ← hu k]
  exact dualDensityPairing_toSectionChartSobolevSpace hψ hρψ φ s (u k)

variable (he ψ t ρ hρ b) in
/-- **The distributional section of an element of `H^s(M; E)`**, for chart data whose cutoffs read
on `M` add up to `1` with each `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)`. An element `x` of the Sobolev space
`H^s(M; E)` of chart readings, of any real order `s`, acts on a dual-density test `φ` by the
continuous extension to `H^s(M; E)` of the pairing `u ↦ ∫ φ (u)` of smooth sections. So it extends
`BundleDistribution.ofSection` from smooth sections
(`TauCeti.sectionChartSobolevToBundleDistribution_toSectionChartSobolevSpace`), and its value on
each test depends continuously on `x`
(`TauCeti.continuous_sectionChartSobolevToBundleDistribution_apply`). -/
def sectionChartSobolevToBundleDistribution (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →ₗ[ℝ]
      BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E where
  toFun x :=
    { dualDensityPairingₗ he ψ t ρ hρ b hψ hρψ x with
      cont := continuous_dualDensityPairingₗ hψ hρψ x }
  map_add' x y := by
    ext φ
    exact map_add (dualDensityPairing he ψ t ρ hρ b φ s) x y
  map_smul' c x := by
    ext φ
    exact map_smul (dualDensityPairing he ψ t ρ hρ b φ s) c x

/-- **Smooth sections are distributional sections.** The distributional section of the element of
`H^s(M; E)` given by a smooth section `u` is the distributional section of `u`, the functional
`φ ↦ ∫ φ (u)`. -/
@[simp]
theorem sectionChartSobolevToBundleDistribution_toSectionChartSobolevSpace (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevToBundleDistribution he ψ t ρ hρ b hψ hρψ s
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      BundleDistribution.ofSection _ V ⇑u := by
  ext φ
  exact dualDensityPairing_toSectionChartSobolevSpace hψ hρψ φ s u

/-- The value of the distributional section of `x ∈ H^s(M; E)` on a dual-density test depends
continuously on `x`. -/
theorem continuous_sectionChartSobolevToBundleDistribution_apply (s : ℝ)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E) :
    Continuous fun x ↦ sectionChartSobolevToBundleDistribution he ψ t ρ hρ b hψ hρψ s x φ :=
  (dualDensityPairing he ψ t ρ hρ b φ s).continuous

/-- **The distributional sections do not depend on the order.** For `r ≤ s`, an element of
`H^s(M; E)` and its image under the inclusion `H^s(M; E) ⊆ H^r(M; E)` have the same distributional
section. -/
@[simp]
theorem sectionChartSobolevToBundleDistribution_sectionChartSobolevInclusion {r s : ℝ}
    (h : r ≤ s) (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevToBundleDistribution he ψ t ρ hρ b hψ hρψ r
        (sectionChartSobolevInclusion he ψ t ρ hρ b h x) =
      sectionChartSobolevToBundleDistribution he ψ t ρ hρ b hψ hρψ s x := by
  ext φ
  have := ext_toSectionChartSobolevSpace
    (f := (dualDensityPairing he ψ t ρ hρ b φ r).comp
      ((sectionChartSobolevInclusion he ψ t ρ hρ b h).restrictScalars ℝ))
    (g := dualDensityPairing he ψ t ρ hρ b φ s) fun u ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        LinearMap.rangeClosureMap_toRangeClosure,
        dualDensityPairing_toSectionChartSobolevSpace hψ hρψ]
  exact congrArg (· x) this

end Distribution

/-! ### Injectivity -/

section Injective

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

/-- Through a fibre metric `g` given by the fibre inner products and the Riemannian density `ρ`,
the distributional section of `x ∈ H^s(M; E)` pairs with the dual-density test `⟪v, ·⟫ ρ` of a
smooth section `v` as the real part of the pairing `⟨v, x⟩` of `H^s(M; E)` with `v` for the
Riemannian volume. -/
private theorem sectionChartSobolevToBundleDistribution_dualDensityCLE_apply
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hg : ∀ x (v w : E x), g.inner x v w = ⟪v, w⟫) (s : ℝ)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevToBundleDistribution he ψ t ρ hρ b hψ hρψ s x
        (BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero
          (BundleTest.ofCompactSpace _ V E v)) =
      (sectionChartSobolevPairing (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) he ψ t ρ hρ b v s
        x).re := by
  refine congrFun ((sectionChartReading he ψ t ρ hρ b s).denseRange_toRangeClosure.equalizer
    (continuous_sectionChartSobolevToBundleDistribution_apply hψ hρψ s _)
    (Complex.continuous_re.comp (sectionChartSobolevPairing _ he ψ t ρ hρ b v s).continuous)
    (funext fun u ↦ ?_)) x
  simp only [Function.comp_apply,
    sectionChartSobolevToBundleDistribution_toSectionChartSobolevSpace,
    sectionChartSobolevPairing_toSectionChartSobolevSpace hasSmoothPositiveDensity_riemannianVolume
      hψ hρψ, ofSection_dualDensityCLE_apply g hg,
    BundleTest.coe_ofCompactlySupported_symm_ofCompactSpace]

/-- **Injectivity, through a Hermitian fibre metric.** If the fibre inner products are those of a
smooth fibre metric invariant under multiplication by `i`, an element of `H^s(M; E)` whose
distributional section vanishes is zero: the real parts of its pairings with all smooth sections
vanish, and the imaginary part of the pairing with `v` is the real part of the pairing with
`i v`. -/
private theorem sectionChartSobolevToBundleDistribution_injective_of_metric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hg : ∀ x (v w : E x), g.inner x v w = ⟪v, w⟫)
    (hgI : ∀ x (v w : E x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) (s : ℝ) :
    Function.Injective (sectionChartSobolevToBundleDistribution he ψ t ρ hρ b hψ hρψ s) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have hE (y : M) (v w : E y) : ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫ := by
    rw [← hg, ← hg, hgI]
  have hre (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      (sectionChartSobolevPairing (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) he ψ t ρ hρ b v s
        x).re = 0 := by
    rw [← sectionChartSobolevToBundleDistribution_dualDensityCLE_apply hψ hρψ g hg, hx,
      zero_apply]
  refine eq_of_forall_sectionChartSobolevPairing_eq hasSmoothPositiveDensity_riemannianVolume hψ
    hρψ (y := 0) fun v ↦ ?_
  rw [map_zero]
  refine Complex.ext (hre v) ?_
  have := hre (Complex.I • v)
  rw [sectionChartSobolevPairing_smul hasSmoothPositiveDensity_riemannianVolume hψ hρψ hE] at this
  simpa using this

end Injective

section Injective

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

/-- **Sobolev sections are determined by their distributional sections.** For chart data whose
cutoffs read on `M` add up to `1` with each `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)`, the map sending an element
of `H^s(M; E)` to its distributional section is injective, for every real order `s`. So `H^s(M; E)`
is a space of distributional sections of `E`. -/
theorem sectionChartSobolevToBundleDistribution_injective (s : ℝ) :
    Function.Injective (sectionChartSobolevToBundleDistribution he ψ t ρ hρ b hψ hρψ s) := by
  have : ∀ x, ContinuousConstSMul ℂ (E x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ V E x
    inferInstance
  obtain ⟨g, hgI⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := V) (V := E)
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E :=
    Bundle.instIsContMDiffRiemannianBundle g
  refine of_forall_riemannianBundle (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) fun {_ _} ↦ ?_
  borelize M
  -- The fibre inner products are those of the metric `g` just installed.
  exact sectionChartSobolevToBundleDistribution_injective_of_metric hψ hρψ g (fun _ _ _ ↦ rfl)
    hgI s

end Injective

end TauCeti
