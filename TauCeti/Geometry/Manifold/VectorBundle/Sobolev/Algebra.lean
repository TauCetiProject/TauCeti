/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.Product
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Surjective
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Basic
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The algebra property of Sobolev spaces of sections

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E` of dimension `n`, and let `Q : W × W' → W₂` be a smooth fibrewise bilinear map of vector
bundles over `M`, a smooth section of `Hom(W, Hom(W', W₂))`. On a compact manifold the Sobolev
spaces `H^s` and the Bessel-potential spaces `H^{s,p}` of distributional sections are those of
square chart partitions of the dual-density bundles
(`TauCeti.SquareChartPartition.MemSobolev`, `TauCeti.SquareChartPartition.MemBesselPotential`).
This file proves that `Q` maps these spaces into themselves above the critical order, for locally
integrable sections `u` of `W` and `v` of `W'`:

* if `n < 2 s` and the distributional sections of `u` and `v` are `H^s`, then so is the
  distributional section of `y ↦ Q y (u y) (v y)`
  (`TauCeti.SquareChartPartition.memSobolev_ofSection_bilin_of_finrank_lt_two_mul`);
* if `1 < p < ∞`, `k` is an integer with `k p > n` and the distributional sections of `u` and
  `v` are `H^{k,p}`, then so is that of `y ↦ Q y (u y) (v y)`
  (`TauCeti.SquareChartPartition.memBesselPotential_ofSection_bilin`).

Membership in these spaces with respect to a square chart partition is local regularity at every
point (`TauCeti.SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt`,
`TauCeti.SquareChartPartition.memBesselPotential_iff_forall_isLocallyMemSobolevAt`), and so the
two statements are the pointwise product rules
`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin_of_finrank_lt_two_mul` and
`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin`. They do not depend on the
partitions: the three bundles may carry different ones.

On a compact manifold the multiplication is moreover continuous in the `H^s` norms, in the form in
which coefficients act on sections: for `n < 2 s`, applying sections of the hom bundle
`Hom(V₁, V₂)` to sections of `V₁` pointwise is a continuous bilinear map
`H^s(Hom(V₁, V₂)) × H^s(V₁) → H^s(V₂)` between the Hilbert spaces of square chart partitions
(`TauCeti.SquareChartPartition.sobolevHomMulOfFinrankLtTwoMulL`), so that
`‖α ξ‖_{H^s} ≤ C ‖α‖_{H^s} ‖ξ‖_{H^s}`. It is characterized by its distributional sections
(`TauCeti.SquareChartPartition.toDistribution_sobolevHomMulOfFinrankLtTwoMulL`).

No norm estimate beyond the membership statement is needed: continuity in each variable follows
from the closed graph theorem. As `s ≥ 0`, the `H^s` spaces embed continuously and injectively in
the square-integrable sections `W^{0,2}` of a finite bundle atlas whose charts serve all three
bundles (`TauCeti.SobolevSection.toBesselPotentialSpaceEquiv`), and the chart data of a limit of
products are the products of the chart data of the limits, almost everywhere
(`TauCeti.SectionChartData.chartValueL_ae_eq_of_tendsto`). A section representing the product is
recovered from its distributional section
(`TauCeti.SobolevSection.represents_of_toBundleDistribution_eq`), which needs the product of two
square-integrable sections to be locally integrable (Hölder's inequality).

## Main declarations

* `TauCeti.SquareChartPartition.memSobolev_ofSection_bilin_of_finrank_lt_two_mul` and
  `TauCeti.SquareChartPartition.memBesselPotential_ofSection_bilin`: the algebra properties.
* `TauCeti.SquareChartPartition.sobolevHomMulOfFinrankLtTwoMulL`: continuous multiplication of
  `H^s` sections for `n < 2 s`, with
  `TauCeti.SquareChartPartition.toDistribution_sobolevHomMulOfFinrankLtTwoMulL`.

## References

* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, Proposition 3.7 (the algebra `H^s(ℝⁿ)`,
  `s > n / 2`).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.39 (products).
-/

public section

noncomputable section

open Bundle Module
open scoped ENNReal NNReal Manifold ContDiff

namespace TauCeti.SquareChartPartition

open BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {W' : M → Type*} [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)]
  [∀ x, TopologicalSpace (W' x)] [TopologicalSpace (TotalSpace G' W')]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' I]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, TopologicalSpace (W₂ x)] [TopologicalSpace (TotalSpace G₂ W₂)]
  [FiberBundle G₂ W₂] [VectorBundle ℝ G₂ W₂] [ContMDiffVectorBundle ∞ G₂ W₂ I]
  [∀ x, IsTopologicalAddGroup (W₂ x)] [∀ x, ContinuousSMul ℝ (W₂ x)]
  {κ κ' κ₂ : Type*} [Fintype κ] [Fintype κ'] [Fintype κ₂]
  {A : SquareChartPartition κ I (G →L[ℝ] ℝ) fun x ↦ W x →L[ℝ] DensityBundle I M x}
  {A' : SquareChartPartition κ' I (G' →L[ℝ] ℝ) fun x ↦ W' x →L[ℝ] DensityBundle I M x}
  (A₂ : SquareChartPartition κ₂ I (G₂ →L[ℝ] ℝ) fun x ↦ W₂ x →L[ℝ] DensityBundle I M x)
  (Q : Cₛ^∞⟮I; G →L[ℝ] G' →L[ℝ] G₂, fun x ↦ W x →L[ℝ] W' x →L[ℝ] W₂ x⟯)
  {u : (x : M) → W x} {v : (x : M) → W' x}

/-- **`H^s` sections form an algebra above half the dimension.** Let `Q : W × W' → W₂` be a smooth
fibrewise bilinear map and `n < 2 s`, where `n` is the dimension of `M`, for a real order `s`. If
the distributional sections of the locally integrable sections `u` of `W` and `v` of `W'` are
`H^s` with respect to square chart partitions `A` and `A'`, then the distributional section of
`y ↦ Q y (u y) (v y)` is `H^s` with respect to every square chart partition `A₂`. -/
theorem memSobolev_ofSection_bilin_of_finrank_lt_two_mul {s : ℝ} (hs : finrank ℝ E < 2 * s)
    (hu : LocallyIntegrableSection I G u) (hv : LocallyIntegrableSection I G' v)
    (huA : A.MemSobolev s (ofSection I G u)) (hvA : A'.MemSobolev s (ofSection I G' v)) :
    A₂.MemSobolev s (ofSection I G₂ fun y ↦ Q y (u y) (v y)) := by
  rw [A.memSobolev_iff_forall_isLocallySobolevAt] at huA
  rw [A'.memSobolev_iff_forall_isLocallySobolevAt] at hvA
  rw [A₂.memSobolev_iff_forall_isLocallySobolevAt]
  exact fun x ↦ BundleTest.isLocallyMemSobolevAt_two_iff.1 <|
    isLocallyMemSobolevAt_ofSection_bilin_of_finrank_lt_two_mul hs Q hu hv
      (BundleTest.isLocallyMemSobolevAt_two_iff.2 (huA x))
      (BundleTest.isLocallyMemSobolevAt_two_iff.2 (hvA x))

/-- **`H^{k,p}` sections form an algebra above the critical exponent.** Let `Q : W × W' → W₂` be a
smooth fibrewise bilinear map, `1 < p < ∞` and `k` an integer with `k p > n`, where `n` is the
dimension of `M`. If the distributional sections of the locally integrable sections `u` of `W`
and `v` of `W'` are `H^{k,p}` with respect to square chart partitions `A` and `A'`, then the
distributional section of `y ↦ Q y (u y) (v y)` is `H^{k,p}` with respect to every square chart
partition `A₂`. -/
theorem memBesselPotential_ofSection_bilin {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    {k : ℕ} (hkp : (finrank ℝ E : ℝ) < k * p)
    (hu : LocallyIntegrableSection I G u) (hv : LocallyIntegrableSection I G' v)
    (huA : A.MemBesselPotential k p (ofSection I G u))
    (hvA : A'.MemBesselPotential k p (ofSection I G' v)) :
    A₂.MemBesselPotential k p (ofSection I G₂ fun y ↦ Q y (u y) (v y)) := by
  have hp' : 1 < (p : ℝ≥0∞) := by exact_mod_cast hp
  rw [A.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp' ENNReal.coe_ne_top] at huA
  rw [A'.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp' ENNReal.coe_ne_top] at hvA
  rw [A₂.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp' ENNReal.coe_ne_top]
  exact fun x ↦ isLocallyMemSobolevAt_ofSection_bilin hp hkp Q hu hv (huA x) (hvA x)

end TauCeti.SquareChartPartition

/-! ### Continuous multiplication -/

open Filter MeasureTheory
open scoped Topology

namespace TauCeti.SquareChartPartition

open BundleDistribution FiniteBundleAtlas SobolevSection

section SquareIntegrable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {κ : Type*} [Fintype κ]
  (P : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ) fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (A : FiniteBundleAtlas E M F V) {s : ℝ} (hs : 0 ≤ s)

/-- The inclusion of `H^s(V)`, `s ≥ 0`, in the square-integrable sections `W^{0,2}(V)` of a finite
bundle atlas, preserving the distributional section. -/
private def sobolevToL2 : P.sobolevSpace s →L[ℝ] SobolevSection A volume 2 0 :=
  ((toBesselPotentialSpaceEquiv (A := A) (k := 0) P ENNReal.one_lt_two ENNReal.ofNat_ne_top).symm :
      P.besselPotentialSpace ((0 : ℕ) : ℝ) 2 →L[ℝ] SobolevSection A volume 2 0) ∘L
    ((P.besselPotentialSpaceTwoEquivSobolevSpace ((0 : ℕ) : ℝ)).symm :
      P.sobolevSpace ((0 : ℕ) : ℝ) →L[ℝ] P.besselPotentialSpace ((0 : ℕ) : ℝ) 2) ∘L
    P.inclusion (by simpa using hs)

private theorem toBundleDistribution_sobolevToL2 (u : P.sobolevSpace s) :
    toBundleDistribution A volume 2 0 (sobolevToL2 P A hs u) = P.toDistribution s u := by
  simp [sobolevToL2, toBundleDistribution_toBesselPotentialSpaceEquiv_symm,
    besselPotentialToDistribution_besselPotentialSpaceTwoEquivSobolevSpace_symm,
    toDistribution_inclusion]

private theorem sobolevToL2_injective : Function.Injective (sobolevToL2 P A hs) := fun u v huv ↦
  P.toDistribution_injective s (by
    rw [← toBundleDistribution_sobolevToL2 P A hs, huv, toBundleDistribution_sobolevToL2])

end SquareIntegrable

section HomMul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)]
  {κ₁ κ₂ κ₃ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, E) ((F₁ →L[ℝ] F₂) →L[ℝ] ℝ)
    fun x ↦ (V₁ x →L[ℝ] V₂ x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, E) (F₁ →L[ℝ] ℝ)
    fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, E) (F₂ →L[ℝ] ℝ)
    fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  {s : ℝ}

section Atlas

variable (A : FiniteBundleAtlas E M F₁ V₁)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)

/-- The chart data of `w₀ ∈ W^{0,2}(V₂)` are the pointwise application of those of the hom section
`α₀` to those of the section `ξ₀`. -/
private def HomProduct (α₀ : SobolevSection (A.hom (𝕜 := ℝ) h) volume 2 0)
    (ξ₀ : SobolevSection A volume 2 0) (w₀ : SobolevSection (A.ofBaseSet h) volume 2 0) : Prop :=
  ∀ i : Fin A.n, (A.ofBaseSet h).sectionChartData.chartValueL volume 2 0 i w₀
    =ᵐ[volume.restrict ((A.ofBaseSet h).image i)] fun t ↦
      (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume 2 0 i α₀ t
        (A.sectionChartData.chartValueL volume 2 0 i ξ₀ t)

variable {A h}

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
/-- If `φ` and `σ` represent `α₀` and `ξ₀`, the pointwise application of the chart data is the
reading of `x ↦ φ x (σ x)`. -/
private theorem chartValueL_apply_ae_eq_coord {α₀ : SobolevSection (A.hom (𝕜 := ℝ) h) volume 2 0}
    {ξ₀ : SobolevSection A volume 2 0} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : α₀.Represents φ) (hσ : ξ₀.Represents σ) (i : Fin A.n) :
    (fun t ↦ (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume 2 0 i α₀ t
        (A.sectionChartData.chartValueL volume 2 0 i ξ₀ t))
      =ᵐ[volume.restrict ((A.ofBaseSet h).image i)]
        (A.ofBaseSet h).coord i fun x ↦ φ x (σ x) := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset_image_hom A h i)
      (hφ i), ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset A h i) (hσ i),
    ae_restrict_mem ((A.ofBaseSet h).image i).isOpen.measurableSet] with t h₁ h₂ ht
  rw [h₁, h₂, A.coord_hom_apply h i φ σ (image_ofBaseSet_subset A h i ht)]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
/-- For representatives `φ` and `σ` of `α₀` and `ξ₀`, the chart data of `w₀` are the products of
those of `α₀` and `ξ₀` exactly when `x ↦ φ x (σ x)` represents `w₀`. -/
private theorem homProduct_iff {α₀ : SobolevSection (A.hom (𝕜 := ℝ) h) volume 2 0}
    {ξ₀ : SobolevSection A volume 2 0} {w₀ : SobolevSection (A.ofBaseSet h) volume 2 0}
    {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x} (hφ : α₀.Represents φ) (hσ : ξ₀.Represents σ) :
    HomProduct A h α₀ ξ₀ w₀ ↔ w₀.Represents fun x ↦ φ x (σ x) :=
  forall_congr' fun i ↦ ⟨fun hw ↦ hw.trans (chartValueL_apply_ae_eq_coord hφ hσ i),
    fun hw ↦ hw.trans (chartValueL_apply_ae_eq_coord hφ hσ i).symm⟩

omit [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
/-- The pointwise application of a square-integrable hom section to a square-integrable section is
locally integrable. -/
private theorem locallyIntegrableSection_apply {α₀ : SobolevSection (A.hom (𝕜 := ℝ) h) volume 2 0}
    {ξ₀ : SobolevSection A volume 2 0} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : α₀.Represents φ) (hσ : ξ₀.Represents σ) :
    LocallyIntegrableSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) := by
  refine (locallyIntegrableSection_iff_of_iUnion_eq_univ 𝓘(ℝ, E) F₂ (A.ofBaseSet h).center
    (A.ofBaseSet h).dom (A.ofBaseSet h).isOpen_dom (A.ofBaseSet h).dom_subset_firstJetBaseSet
    (A.ofBaseSet h).iUnion_dom volume).2 fun i ↦ ?_
  rw [(A.ofBaseSet h).localRep_center, (A.ofBaseSet h).image_extChartAt_center]
  -- Hölder's inequality: the application of an `L²` hom section to an `L²` section is `L¹`.
  have hmem := MemLp.of_bilin (p := 2) (q := 2) (r := 1) (fun (f : F₁ →L[ℝ] F₂) (v : F₁) ↦ f v) 1
    ((Lp.memLp ((A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume 2 0 i α₀)).mono_measure
      (Measure.restrict_mono (image_ofBaseSet_subset_image_hom A h i) le_rfl))
    ((Lp.memLp (A.sectionChartData.chartValueL volume 2 0 i ξ₀)).mono_measure
      (Measure.restrict_mono (image_ofBaseSet_subset A h i) le_rfl))
    (continuous_fst.clm_apply continuous_snd)
    (ae_of_all _ fun t ↦ by simpa using ContinuousLinearMap.le_opNNNorm _ _)
  have hint : IntegrableOn
      (fun t ↦ (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume 2 0 i α₀ t
        (A.sectionChartData.chartValueL volume 2 0 i ξ₀ t)) ((A.ofBaseSet h).image i) volume :=
    memLp_one_iff_integrable.1 hmem
  exact hint.locallyIntegrableOn.congr (chartValueL_apply_ae_eq_coord hφ hσ i)


omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
/-- The products of chart data are linear in the hom section. -/
private theorem HomProduct.smul_add_smul_left
    {α₀ α₀' : SobolevSection (A.hom (𝕜 := ℝ) h) volume 2 0} {ξ₀ : SobolevSection A volume 2 0}
    {w₀ w₀' : SobolevSection (A.ofBaseSet h) volume 2 0}
    (a b : ℝ) (h₁ : HomProduct A h α₀ ξ₀ w₀) (h₂ : HomProduct A h α₀' ξ₀ w₀') :
    HomProduct A h (a • α₀ + b • α₀') ξ₀ (a • w₀ + b • w₀') := fun i ↦ by
  have hsub := image_ofBaseSet_subset_image_hom (𝕜 := ℝ) A h i
  filter_upwards [h₁ i, h₂ i,
    Lp.coeFn_add (a • (A.ofBaseSet h).sectionChartData.chartValueL volume 2 0 i w₀)
      (b • (A.ofBaseSet h).sectionChartData.chartValueL volume 2 0 i w₀'),
    Lp.coeFn_smul a ((A.ofBaseSet h).sectionChartData.chartValueL volume 2 0 i w₀),
    Lp.coeFn_smul b ((A.ofBaseSet h).sectionChartData.chartValueL volume 2 0 i w₀'),
    ae_restrict_of_ae_restrict_of_subset hsub
      (Lp.coeFn_add (a • (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume 2 0 i α₀)
        (b • (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume 2 0 i α₀')),
    ae_restrict_of_ae_restrict_of_subset hsub
      (Lp.coeFn_smul a ((A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume 2 0 i α₀)),
    ae_restrict_of_ae_restrict_of_subset hsub
      (Lp.coeFn_smul b ((A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume 2 0 i α₀'))]
    with t e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, e₃, Pi.add_apply, e₄, e₅,
    Pi.smul_apply, e₁, e₂, e₆, e₇, e₈, add_apply,
    smul_apply]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
/-- The products of chart data are linear in the section. -/
private theorem HomProduct.smul_add_smul_right {α₀ : SobolevSection (A.hom (𝕜 := ℝ) h) volume 2 0}
    {ξ₀ ξ₀' : SobolevSection A volume 2 0} {w₀ w₀' : SobolevSection (A.ofBaseSet h) volume 2 0}
    (a b : ℝ) (h₁ : HomProduct A h α₀ ξ₀ w₀) (h₂ : HomProduct A h α₀ ξ₀' w₀') :
    HomProduct A h α₀ (a • ξ₀ + b • ξ₀') (a • w₀ + b • w₀') := fun i ↦ by
  have hsub := image_ofBaseSet_subset A h i
  filter_upwards [h₁ i, h₂ i,
    Lp.coeFn_add (a • (A.ofBaseSet h).sectionChartData.chartValueL volume 2 0 i w₀)
      (b • (A.ofBaseSet h).sectionChartData.chartValueL volume 2 0 i w₀'),
    Lp.coeFn_smul a ((A.ofBaseSet h).sectionChartData.chartValueL volume 2 0 i w₀),
    Lp.coeFn_smul b ((A.ofBaseSet h).sectionChartData.chartValueL volume 2 0 i w₀'),
    ae_restrict_of_ae_restrict_of_subset hsub
      (Lp.coeFn_add (a • A.sectionChartData.chartValueL volume 2 0 i ξ₀)
        (b • A.sectionChartData.chartValueL volume 2 0 i ξ₀')),
    ae_restrict_of_ae_restrict_of_subset hsub
      (Lp.coeFn_smul a (A.sectionChartData.chartValueL volume 2 0 i ξ₀)),
    ae_restrict_of_ae_restrict_of_subset hsub
      (Lp.coeFn_smul b (A.sectionChartData.chartValueL volume 2 0 i ξ₀'))]
    with t e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, e₃, Pi.add_apply, e₄, e₅,
    Pi.smul_apply, e₁, e₂, e₆, e₇, e₈]

variable (A h)

/-- The identity of the hom bundle, as the smooth fibrewise bilinear map `(φ, v) ↦ φ v`. -/
private def homApply : Cₛ^∞⟮𝓘(ℝ, E); (F₁ →L[ℝ] F₂) →L[ℝ] F₁ →L[ℝ] F₂,
    fun x ↦ (V₁ x →L[ℝ] V₂ x) →L[ℝ] V₁ x →L[ℝ] V₂ x⟯ :=
  ⟨fun x ↦ ContinuousLinearMap.id ℝ (V₁ x →L[ℝ] V₂ x), contMDiff_id_endomorphism⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [FiniteDimensional ℝ F₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  [FiniteDimensional ℝ F₂] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
private theorem homApply_apply (x : M) (φ : V₁ x →L[ℝ] V₂ x) (v : V₁ x) :
    homApply (E := E) (F₁ := F₁) (V₁ := V₁) (F₂ := F₂) (V₂ := V₂) x φ v = φ v :=
  rfl

/-- Products exist: for `α ∈ H^s(Hom(V₁, V₂))` and `ξ ∈ H^s(V₁)` with `n < 2 s`, some element of
`H^s(V₂)` has, as a square-integrable section, chart data the pointwise application of those of
`α` to those of `ξ`. -/
private theorem exists_homProduct (hs : finrank ℝ E < 2 * s) (α : P₁.sobolevSpace s)
    (ξ : P₂.sobolevSpace s) :
    ∃ z : P₃.sobolevSpace s, HomProduct A h
      (sobolevToL2 P₁ (A.hom (𝕜 := ℝ) h) (nonneg_of_finrank_lt_two_mul hs) α)
      (sobolevToL2 P₂ A (nonneg_of_finrank_lt_two_mul hs) ξ)
      (sobolevToL2 P₃ (A.ofBaseSet h) (nonneg_of_finrank_lt_two_mul hs) z) := by
  have := A.compactSpace
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  set α₀ := sobolevToL2 P₁ (A.hom (𝕜 := ℝ) h) hs0 α
  set ξ₀ := sobolevToL2 P₂ A hs0 ξ
  have hφ := α₀.represents_representative
  have hσ := ξ₀.represents_representative
  have hφl := SobolevSection.locallyIntegrableSection hφ
  have hσl := SobolevSection.locallyIntegrableSection hσ
  -- The representatives have the distributional sections of `α` and `ξ`, which are `H^s`.
  have hα : P₁.MemSobolev s (ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) α₀.representative) := by
    rw [← toBundleDistribution_eq_ofSection hφ, toBundleDistribution_sobolevToL2]
    exact P₁.memSobolev_toDistribution s α
  have hξ : P₂.MemSobolev s (ofSection 𝓘(ℝ, E) F₁ ξ₀.representative) := by
    rw [← toBundleDistribution_eq_ofSection hσ, toBundleDistribution_sobolevToL2]
    exact P₂.memSobolev_toDistribution s ξ
  have hmem := memSobolev_ofSection_bilin_of_finrank_lt_two_mul P₃ (homApply (V₁ := V₁) (V₂ := V₂))
    hs hφl hσl hα hξ
  refine ⟨P₃.ofMemSobolev s hmem, (homProduct_iff hφ hσ).2 <|
    represents_of_toBundleDistribution_eq (locallyIntegrableSection_apply hφ hσ) ?_⟩
  simp only [toBundleDistribution_sobolevToL2, toDistribution_ofMemSobolev, homApply_apply]

variable (hs : finrank ℝ E < 2 * s)

/-- The product chosen by `exists_homProduct`. -/
private def homMulAux (α : P₁.sobolevSpace s) (ξ : P₂.sobolevSpace s) : P₃.sobolevSpace s :=
  (exists_homProduct P₁ P₂ P₃ A h hs α ξ).choose

/-- The chosen product is the only element of `H^s(V₂)` whose chart data are the products. -/
private theorem eq_homMulAux_iff {α : P₁.sobolevSpace s} {ξ : P₂.sobolevSpace s}
    {z : P₃.sobolevSpace s} :
    z = homMulAux P₁ P₂ P₃ A h hs α ξ ↔ HomProduct A h
      (sobolevToL2 P₁ (A.hom (𝕜 := ℝ) h) (nonneg_of_finrank_lt_two_mul hs) α)
      (sobolevToL2 P₂ A (nonneg_of_finrank_lt_two_mul hs) ξ)
      (sobolevToL2 P₃ (A.ofBaseSet h) (nonneg_of_finrank_lt_two_mul hs) z) := by
  have hspec := (exists_homProduct P₁ P₂ P₃ A h hs α ξ).choose_spec
  refine ⟨fun hz ↦ hz ▸ hspec, fun hz ↦ sobolevToL2_injective P₃ (A.ofBaseSet h) _ <|
    SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ (hz i).trans (hspec i).symm⟩

private theorem homProduct_homMulAux (α : P₁.sobolevSpace s) (ξ : P₂.sobolevSpace s) :
    HomProduct A h (sobolevToL2 P₁ (A.hom (𝕜 := ℝ) h) (nonneg_of_finrank_lt_two_mul hs) α)
      (sobolevToL2 P₂ A (nonneg_of_finrank_lt_two_mul hs) ξ)
      (sobolevToL2 P₃ (A.ofBaseSet h) (nonneg_of_finrank_lt_two_mul hs)
        (homMulAux P₁ P₂ P₃ A h hs α ξ)) :=
  (eq_homMulAux_iff P₁ P₂ P₃ A h hs).1 rfl

/-- The chosen product, as a bilinear map. -/
private def homMulₗ : P₁.sobolevSpace s →ₗ[ℝ] P₂.sobolevSpace s →ₗ[ℝ] P₃.sobolevSpace s :=
  LinearMap.mk₂ ℝ (homMulAux P₁ P₂ P₃ A h hs)
    (fun α α' ξ ↦ ((eq_homMulAux_iff P₁ P₂ P₃ A h hs).2 <| by
      simpa only [map_add, one_smul] using HomProduct.smul_add_smul_left 1 1
        (homProduct_homMulAux P₁ P₂ P₃ A h hs α ξ)
        (homProduct_homMulAux P₁ P₂ P₃ A h hs α' ξ)).symm)
    (fun a α ξ ↦ ((eq_homMulAux_iff P₁ P₂ P₃ A h hs).2 <| by
      simpa only [map_smul, zero_smul, add_zero] using HomProduct.smul_add_smul_left a 0
        (homProduct_homMulAux P₁ P₂ P₃ A h hs α ξ)
        (homProduct_homMulAux P₁ P₂ P₃ A h hs α ξ)).symm)
    (fun α ξ ξ' ↦ ((eq_homMulAux_iff P₁ P₂ P₃ A h hs).2 <| by
      simpa only [map_add, one_smul] using HomProduct.smul_add_smul_right 1 1
        (homProduct_homMulAux P₁ P₂ P₃ A h hs α ξ)
        (homProduct_homMulAux P₁ P₂ P₃ A h hs α ξ')).symm)
    (fun a α ξ ↦ ((eq_homMulAux_iff P₁ P₂ P₃ A h hs).2 <| by
      simpa only [map_smul, zero_smul, add_zero] using HomProduct.smul_add_smul_right a 0
        (homProduct_homMulAux P₁ P₂ P₃ A h hs α ξ)
        (homProduct_homMulAux P₁ P₂ P₃ A h hs α ξ)).symm)

/-- For fixed `α`, the product is continuous in `ξ`, by the closed graph theorem. -/
private def homMulRightL (α : P₁.sobolevSpace s) : P₂.sobolevSpace s →L[ℝ] P₃.sobolevSpace s :=
  ContinuousLinearMap.ofSeqClosedGraph (g := homMulₗ P₁ P₂ P₃ A h hs α) fun u ξ z hu hz ↦
    (eq_homMulAux_iff P₁ P₂ P₃ A h hs).2 fun i ↦
      SectionChartData.chartValueL_ae_eq_of_tendsto (image_ofBaseSet_subset A h i)
        (fun t ↦ (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume 2 0 i
          (sobolevToL2 P₁ (A.hom (𝕜 := ℝ) h) (nonneg_of_finrank_lt_two_mul hs) α) t)
        (((sobolevToL2 P₂ A _).continuous.tendsto ξ).comp hu)
        (((sobolevToL2 P₃ (A.ofBaseSet h) _).continuous.tendsto z).comp hz)
        fun n ↦ homProduct_homMulAux P₁ P₂ P₃ A h hs α (u n) i

private theorem homMulRightL_apply (α : P₁.sobolevSpace s) (ξ : P₂.sobolevSpace s) :
    homMulRightL P₁ P₂ P₃ A h hs α ξ = homMulAux P₁ P₂ P₃ A h hs α ξ := by
  simp only [homMulRightL, ContinuousLinearMap.coeFn_ofSeqClosedGraph, homMulₗ, LinearMap.mk₂_apply]

/-- `α ↦ homMulRightL α` as a linear map into the continuous linear maps. -/
private def homMulRightₗ : P₁.sobolevSpace s →ₗ[ℝ] P₂.sobolevSpace s →L[ℝ] P₃.sobolevSpace s where
  toFun := homMulRightL P₁ P₂ P₃ A h hs
  map_add' α α' := ContinuousLinearMap.ext fun ξ ↦ by
    simpa only [add_apply, homMulRightL_apply, homMulₗ, LinearMap.mk₂_apply] using
      LinearMap.map_add₂ (homMulₗ P₁ P₂ P₃ A h hs) α α' ξ
  map_smul' a α := ContinuousLinearMap.ext fun ξ ↦ by
    simpa only [smul_apply, homMulRightL_apply, homMulₗ, LinearMap.mk₂_apply,
      RingHom.id_apply] using LinearMap.map_smul₂ (homMulₗ P₁ P₂ P₃ A h hs) a α ξ

/-- The graph of `α ↦ homMulRightL α` is sequentially closed. -/
private theorem homMulRightₗ_seqClosedGraph (u : ℕ → P₁.sobolevSpace s) (α : P₁.sobolevSpace s)
    (T : P₂.sobolevSpace s →L[ℝ] P₃.sobolevSpace s) (hu : Tendsto u atTop (𝓝 α))
    (hT : Tendsto (homMulRightₗ P₁ P₂ P₃ A h hs ∘ u) atTop (𝓝 T)) :
    T = homMulRightₗ P₁ P₂ P₃ A h hs α := ContinuousLinearMap.ext fun ξ ↦ by
  refine Eq.trans ?_ (homMulRightL_apply P₁ P₂ P₃ A h hs α ξ).symm
  refine (eq_homMulAux_iff P₁ P₂ P₃ A h hs).2 fun i ↦
    SectionChartData.chartValueL_ae_eq_of_tendsto
      (image_ofBaseSet_subset_image_hom (𝕜 := ℝ) A h i)
      (fun t ↦ ContinuousLinearMap.apply ℝ F₂ (A.sectionChartData.chartValueL volume 2 0 i
        (sobolevToL2 P₂ A (nonneg_of_finrank_lt_two_mul hs) ξ) t))
      (((sobolevToL2 P₁ (A.hom (𝕜 := ℝ) h) _).continuous.tendsto α).comp hu)
      (((sobolevToL2 P₃ (A.ofBaseSet h) _).continuous.tendsto (T ξ)).comp
        (((ContinuousLinearMap.apply ℝ _ ξ).continuous.tendsto T).comp hT)) fun n ↦ ?_
  have hn := homProduct_homMulAux P₁ P₂ P₃ A h hs (u n) ξ i
  rw [← homMulRightL_apply P₁ P₂ P₃ A h hs] at hn
  exact hn

/-- The product as a continuous bilinear map: continuity in `α` is the closed graph theorem
again. -/
private def homMulL : P₁.sobolevSpace s →L[ℝ] P₂.sobolevSpace s →L[ℝ] P₃.sobolevSpace s := by
  -- Naming the normed structures of the Sobolev spaces keeps the instances of the space of
  -- continuous linear maps those of the statement; otherwise unifying the two module structures
  -- on it unfolds the real structure of the Sobolev spaces and does not terminate in time.
  letI : NormedAddCommGroup (P₂.sobolevSpace s) := inferInstance
  letI : NormedSpace ℝ (P₂.sobolevSpace s) := inferInstance
  letI : NormedAddCommGroup (P₃.sobolevSpace s) := inferInstance
  letI : NormedSpace ℝ (P₃.sobolevSpace s) := inferInstance
  exact ContinuousLinearMap.ofSeqClosedGraph (g := homMulRightₗ P₁ P₂ P₃ A h hs)
    (homMulRightₗ_seqClosedGraph P₁ P₂ P₃ A h hs)

private theorem homMulL_apply (α : P₁.sobolevSpace s) (ξ : P₂.sobolevSpace s) :
    homMulL P₁ P₂ P₃ A h hs α ξ = homMulAux P₁ P₂ P₃ A h hs α ξ := by
  rw [homMulL, ContinuousLinearMap.coeFn_ofSeqClosedGraph]
  exact homMulRightL_apply P₁ P₂ P₃ A h hs α ξ

/-- The distributional section of the product is that of the pointwise product of any locally
integrable representatives. -/
private theorem toDistribution_homMulL [SigmaCompactSpace M] {α : P₁.sobolevSpace s}
    {ξ : P₂.sobolevSpace s} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hσ : LocallyIntegrableSection 𝓘(ℝ, E) F₁ σ)
    (hα : P₁.toDistribution s α = ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hξ : P₂.toDistribution s ξ = ofSection 𝓘(ℝ, E) F₁ σ) :
    P₃.toDistribution s (homMulL P₁ P₂ P₃ A h hs α ξ) =
      ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) := by
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  have hφ' : (sobolevToL2 P₁ (A.hom (𝕜 := ℝ) h) hs0 α).Represents φ :=
    represents_of_toBundleDistribution_eq hφ (by rw [toBundleDistribution_sobolevToL2, hα])
  have hσ' : (sobolevToL2 P₂ A hs0 ξ).Represents σ :=
    represents_of_toBundleDistribution_eq hσ (by rw [toBundleDistribution_sobolevToL2, hξ])
  rw [← toBundleDistribution_sobolevToL2 P₃ (A.ofBaseSet h) hs0, homMulL_apply,
    toBundleDistribution_eq_ofSection
      ((homProduct_iff hφ' hσ').1 (homProduct_homMulAux P₁ P₂ P₃ A h hs α ξ))]

end Atlas

variable [CompactSpace M]

/-- **Continuous multiplication of `H^s` sections above half the dimension.** On a compact
manifold of dimension `n`, let `n < 2 s`. Applying sections of the hom bundle `Hom(V₁, V₂)` to
sections of `V₁` pointwise is a continuous bilinear map `H^s(Hom(V₁, V₂)) × H^s(V₁) → H^s(V₂)`,
for any square chart partitions `P₁`, `P₂`, `P₃` of the three dual-density bundles defining the
Sobolev spaces. It is characterized by its distributional sections
(`TauCeti.SquareChartPartition.toDistribution_sobolevHomMulOfFinrankLtTwoMulL`): the product of
elements given by locally integrable sections `φ` and `σ` is given by `x ↦ φ x (σ x)`. -/
def sobolevHomMulOfFinrankLtTwoMulL (hs : finrank ℝ E < 2 * s) :
    P₁.sobolevSpace s →L[ℝ] P₂.sobolevSpace s →L[ℝ] P₃.sobolevSpace s :=
  homMulL P₁ P₂ P₃ (exists_closure_dom_subset_baseSet F₂ V₂).choose
    (exists_closure_dom_subset_baseSet F₂ V₂).choose_spec hs

/-- The product `TauCeti.SquareChartPartition.sobolevHomMulOfFinrankLtTwoMulL` of elements of
`H^s(Hom(V₁, V₂))` and `H^s(V₁)` whose distributional sections are those of locally integrable
sections `φ` and `σ` has the distributional section of `x ↦ φ x (σ x)`. -/
theorem toDistribution_sobolevHomMulOfFinrankLtTwoMulL (hs : finrank ℝ E < 2 * s)
    {α : P₁.sobolevSpace s} {ξ : P₂.sobolevSpace s} {φ : ∀ x, V₁ x →L[ℝ] V₂ x}
    {σ : ∀ x, V₁ x} (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hσ : LocallyIntegrableSection 𝓘(ℝ, E) F₁ σ)
    (hα : P₁.toDistribution s α = ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hξ : P₂.toDistribution s ξ = ofSection 𝓘(ℝ, E) F₁ σ) :
    P₃.toDistribution s (P₁.sobolevHomMulOfFinrankLtTwoMulL P₂ P₃ hs α ξ) =
      ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) :=
  toDistribution_homMulL P₁ P₂ P₃ _ _ hs hφ hσ hα hξ

end HomMul

end TauCeti.SquareChartPartition
