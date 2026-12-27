/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Submersion
public import TauCeti.Geometry.Manifold.ModelWithCorners.ProdWithLp
public import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.LinearEquiv
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ChartFamily
import TauCeti.Analysis.Complex.IntermediateScalars
import TauCeti.Analysis.Normed.Lp.ProdLp.Topology
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Tensor products of scalar distributions on manifolds

Let `M` and `N` be manifolds without boundary modelled on finite-dimensional real inner product
spaces `E` and `E'`, and let `S` and `T` be scalar distributions on `M` and `N` with values in `ℝ`
or in `ℂ`, or more generally in a field `𝕜` between them
(`TauCeti.BundleDistribution I M ℝ (Bundle.Trivial M ℝ) 𝕜`): continuous linear functionals on the
test densities. Their **tensor product** `S ⊗ T` is a scalar distribution on `M × N`, which carries
the Euclidean product model `I.prodWithLp J` on `WithLp 2 (E × E')`
(`TauCeti.BundleDistribution.tensorProduct`). It is the tensor product of distributions on a
manifold of Hörmander (Hörmander I, §6.3 and Theorem 5.1.1), and it is what the product of
distributions on a manifold is a pullback of, along the diagonal.

The tensor product is defined chart by chart. A scalar distribution is a compatible family of chart
distributions (`TauCeti.BundleDistribution.ofChartReadings`): its readings
(`TauCeti.BundleDistribution.chartReading`) in the preferred charts transform like functions under
the chart transitions. The preferred chart of `M × N` at `α` agrees on its source with the product
`c_{α.1} × c_{α.2}` of the preferred charts of `M` and `N`
(`TauCeti.scalarDensityChart_prodWithLp_eqOnSource`), so its target is the product of their
targets, read in `WithLp 2 (E × E')`. The reading of `S ⊗ T` at `α` is the Euclidean tensor product
`S_{α.1} ⊗ T_{α.2}` of the readings (`Distribution.tensorProduct`), moved to `WithLp 2 (E × E')`
and multiplied by the constant `c_W / (c_E c_{E'})`
(`TauCeti.BundleDistribution.tensorProductScale`,
`TauCeti.BundleDistribution.chartReading_tensorProduct`). Here `c_X` is the constant with
`μ_X = c_X • volume` for the Haar measure `μ_X` of the basis `Module.finBasis ℝ X`, in which the
readings pair with functions (`TauCeti.BundleDistribution.chartReading_ofSection`), and
`W = WithLp 2 (E × E')`. Three facts make these a compatible family of distributions
with values in the field `𝕜` between `ℝ` and `ℂ` in which `S` and `T` have their values.

* On a box `U₁ × U₂` of the overlap of two preferred charts of `M × N`, the chart transition is the
  product `σ × τ` of chart transitions of `M` and `N`. The Euclidean tensor product commutes with
  pullback along products of submersions
  (`Distribution.compCLMOfSubmersion_transportCLM_tensorProduct`) and is local
  (`Distribution.restrictCLM_tensorProduct`), so on the box
  `S_β ⊗ T_β = σ^* S_α ⊗ τ^* T_α = (σ × τ)^* (S_α ⊗ T_α)`. Distributions which agree near every
  point agree (`Distribution.eq_of_forall_restrictCLM_eq`).
* For `𝕜 = ℝ` the readings are real, and the tensor product of real distributions is real
  (`Distribution.mapCLM_conj_tensorProduct`); for `𝕜 = ℂ` there is nothing to check.
* The preferred chart at `α` sends `α` into the product of the targets.

The tensor product is bilinear. Its normalization is the one for which the pullback of `S ⊗ T`
along the diagonal of `M` is the product `S T` of scalar distributions
(`TauCeti.BundleDistribution.pullback_diagonalWithLp_tensorProduct_eq_product`).

## Main declarations

* `TauCeti.scalarDensityChart_prodWithLp_eqOnSource`: the preferred chart of `M × N` is the product
  of the preferred charts of `M` and `N`, with `TauCeti.scalarDensityChart_prodWithLp_apply`,
  `TauCeti.scalarDensityChart_prodWithLp_target` and
  `TauCeti.scalarDensityChart_prodWithLp_symm_apply`.
* `TauCeti.BundleDistribution.tensorProduct`: the tensor product `S ⊗ T`.
* `TauCeti.BundleDistribution.chartReading_tensorProduct`,
  `TauCeti.BundleDistribution.eq_tensorProduct_iff`: `S ⊗ T` is the scalar distribution whose
  readings are the scaled Euclidean tensor products of the readings of `S` and `T`.
* `TauCeti.BundleDistribution.add_tensorProduct`, `TauCeti.BundleDistribution.tensorProduct_add`,
  `TauCeti.BundleDistribution.smul_tensorProduct`, `TauCeti.BundleDistribution.tensorProduct_smul`,
  `TauCeti.BundleDistribution.zero_tensorProduct`, `TauCeti.BundleDistribution.tensorProduct_zero`,
  `TauCeti.BundleDistribution.sum_tensorProduct`, `TauCeti.BundleDistribution.tensorProduct_sum`:
  bilinearity.
* `TauCeti.BundleDistribution.tensorProduct_algebraMap_postcomp`,
  `TauCeti.BundleDistribution.tensorProduct_conj_postcomp`: the tensor product does not depend on
  the field of values, and commutes with complex conjugation.
* `TauCeti.BundleDistribution.smulLeftDualCLM_tensorProduct`: multiplying `S ⊗ T` by
  `(x, y) ↦ f x g y` gives `f S ⊗ g T`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 5.1.1 (the tensor product of distributions) and §6.3 (distributions on
  manifolds as compatible families of chart distributions).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, §4.
-/

public section

noncomputable section

open Bundle Function MeasureTheory Set TopologicalSpace WithLp OpenPartialHomeomorph Distribution
  Complex
open scoped Manifold ContDiff Distributions CompactConvergenceCLM

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-! ### The preferred charts of a product -/

/-- The preferred chart of `M × N` at `α`, for the Euclidean product model, agrees on its source
with the product of the preferred charts of `M` at `α.1` and of `N` at `α.2`. -/
theorem scalarDensityChart_prodWithLp_eqOnSource (α : M × N) :
    scalarDensityChart (I.prodWithLp J) α ≈
      (scalarDensityChart I α.1).prodWithLp (scalarDensityChart J α.2) :=
  ⟨by simp [baseSetChart_source], fun q _ ↦ by simp⟩

/-- The preferred chart of `M × N` at `α` reads `(x, y)` as the pair of the readings of `x` and `y`
in the preferred charts at `α.1` and `α.2`. -/
@[simp]
theorem scalarDensityChart_prodWithLp_apply (α q : M × N) :
    scalarDensityChart (I.prodWithLp J) α q =
      toLp 2 (scalarDensityChart I α.1 q.1, scalarDensityChart J α.2 q.2) := by
  simp

/-- The target of the preferred chart of `M × N` at `α` is the product of the targets of the
preferred charts at `α.1` and `α.2`, read in `WithLp 2 (E × E')`. -/
theorem scalarDensityChart_prodWithLp_target (α : M × N) :
    (scalarDensityChart (I.prodWithLp J) α).target =
      ofLp ⁻¹' ((scalarDensityChart I α.1).target ×ˢ (scalarDensityChart J α.2).target) :=
  (scalarDensityChart_prodWithLp_eqOnSource (I := I) (J := J) α).target_eq.trans
    (prodWithLp_target _ _)

/-- On its target, the inverse of the preferred chart of `M × N` at `α` is the product of the
inverses of the preferred charts at `α.1` and `α.2`. -/
theorem scalarDensityChart_prodWithLp_symm_apply (α : M × N) {z : WithLp 2 (E × E')}
    (hz : z ∈ (scalarDensityChart (I.prodWithLp J) α).target) :
    (scalarDensityChart (I.prodWithLp J) α).symm z =
      ((scalarDensityChart I α.1).symm z.fst, (scalarDensityChart J α.2).symm z.snd) :=
  ((scalarDensityChart_prodWithLp_eqOnSource (I := I) (J := J) α).symm_eqOn_target hz).trans
    (prodWithLp_symm_apply _ _ z)

/-- The identification `WithLp 2 (E × E') ≃ E × E'` maps the target of the preferred chart of
`M × N` at `α` into the product of the targets of the preferred charts at `α.1` and `α.2`. -/
theorem mapsTo_scalarDensityChart_prodWithLp_target (α : M × N) :
    MapsTo (prodContinuousLinearEquiv 2 ℝ E E') (scalarDensityChart (I.prodWithLp J) α).target
      (((⟨(scalarDensityChart I α.1).target, (scalarDensityChart I α.1).open_target⟩ : Opens E) ×ˢ
        (⟨(scalarDensityChart J α.2).target, (scalarDensityChart J α.2).open_target⟩ :
          Opens E') : Opens (E × E')) : Set (E × E')) := by
  intro z hz
  rw [scalarDensityChart_prodWithLp_target] at hz
  simpa using hz

namespace BundleDistribution

variable [T2Space M] [T2Space N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E']
  [BorelSpace E']
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-! ### The readings of the tensor product -/

variable (E E') in
/-- The constant `c_W / (c_E c_{E'})` by which the reading of a tensor product of scalar
distributions differs from the Euclidean tensor product of the readings
(`TauCeti.BundleDistribution.chartReading_tensorProduct`). Here `μ_X = c_X • volume` for the Haar
measure `μ_X` of `Module.finBasis ℝ X`, and `W = WithLp 2 (E × E')`. -/
def tensorProductScale : ℝ :=
  (Measure.addHaarScalarFactor (Module.finBasis ℝ (WithLp 2 (E × E'))).addHaar volume : ℝ) /
    (Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume *
      Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume)

variable (E E') in
/-- The defining formula of `TauCeti.BundleDistribution.tensorProductScale`. -/
theorem tensorProductScale_def : tensorProductScale E E' =
    (Measure.addHaarScalarFactor (Module.finBasis ℝ (WithLp 2 (E × E'))).addHaar volume : ℝ) /
      (Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume *
        Measure.addHaarScalarFactor (Module.finBasis ℝ E').addHaar volume) := by
  rw [tensorProductScale]

variable (E E') in
/-- The constant `TauCeti.BundleDistribution.tensorProductScale E E'` is nonzero. -/
theorem tensorProductScale_ne_zero : tensorProductScale E E' ≠ 0 :=
  tensorProductScale_def E E' ▸ div_ne_zero (Measure.coe_addHaarScalarFactor_ne_zero _ _)
    (mul_ne_zero (Measure.coe_addHaarScalarFactor_ne_zero _ _)
      (Measure.coe_addHaarScalarFactor_ne_zero _ _))

/-- The Euclidean tensor product of the readings of `S` at `α.1` and of `T` at `α.2`, moved to the
Euclidean product and multiplied by `c_W / (c_E c_{E'})`
(`TauCeti.BundleDistribution.tensorProductScale`). -/
private def tensorReading (S : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜)
    (T : BundleDistribution J N ℝ (Trivial N ℝ) 𝕜) (α : M × N) :
    𝓓'(⟨(scalarDensityChart (I.prodWithLp J) α).target,
      (scalarDensityChart (I.prodWithLp J) α).open_target⟩, ℂ) :=
  tensorProductScale E E' •
    transportCLM (prodContinuousLinearEquiv 2 ℝ E E')
      (mapsTo_scalarDensityChart_prodWithLp_target α)
      ((S.chartReading α.1).tensorProduct (T.chartReading α.2) (Opens.coe_prod _ _).subset)

/-- The scaled Euclidean tensor products of the readings of `S` and `T` have values in `𝕜`, as `S`
and `T` do. -/
private theorem tensorReading_apply_mem_range (S : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜)
    (T : BundleDistribution J N ℝ (Trivial N ℝ) 𝕜) (α : M × N)
    (φ : 𝓓(⟨(scalarDensityChart (I.prodWithLp J) α).target,
      (scalarDensityChart (I.prodWithLp J) α).open_target⟩, ℝ)) :
    tensorReading S T α φ ∈ range (algebraMap 𝕜 ℂ) := by
  refine mem_range_algebraMap_iff_conj.2 fun h𝕜 ↦ ?_
  have hconj : mapCLM conjCLE.toContinuousLinearMap (tensorReading S T α) =
      tensorReading S T α := by
    rw [tensorReading, map_smul, mapCLM_transportCLM, mapCLM_conj_tensorProduct,
      mapCLM_conj_chartReading h𝕜, mapCLM_conj_chartReading h𝕜]
  simpa only [mapCLM_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply] using congr($hconj φ)

/-- On a box `U₁ × U₂` of the overlap of the preferred charts of `M × N` at `β` and `α`, whose
factors lie in the domains of the chart transitions `σ` of `M` and `τ` of `N`, the scaled tensor
product of the readings at `β` is the pullback of that at `α` along the chart transition, which is
`σ × τ` there. -/
private theorem restrictCLM_tensorReading_eq (S : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜)
    (T : BundleDistribution J N ℝ (Trivial N ℝ) 𝕜) (α β : M × N) {U₁ : Opens E} {U₂ : Opens E'}
    (hU₁ : (U₁ : Set E) ⊆
      ((scalarDensityChart I β.1).symm.trans (scalarDensityChart I α.1)).source)
    (hU₂ : (U₂ : Set E') ⊆
      ((scalarDensityChart J β.2).symm.trans (scalarDensityChart J α.2)).source)
    {Z : Opens (WithLp 2 (E × E'))} (hZ : (Z : Set (WithLp 2 (E × E'))) = ofLp ⁻¹' (U₁ ×ˢ U₂))
    (hZκ : (Z : Set (WithLp 2 (E × E'))) ⊆ ((scalarDensityChart (I.prodWithLp J) β).symm.trans
      (scalarDensityChart (I.prodWithLp J) α)).source)
    (hZα : MapsTo ((scalarDensityChart (I.prodWithLp J) β).symm.trans
      (scalarDensityChart (I.prodWithLp J) α)) Z
      (⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩ : Opens (WithLp 2 (E × E')))) :
    (Distribution.restrictCLM (tensorReading S T β) : 𝓓'(Z, ℂ)) =
      compCLMOfOpenPartialHomeomorph ((scalarDensityChart (I.prodWithLp J) β).symm.trans
          (scalarDensityChart (I.prodWithLp J) α))
        (contDiffOn_scalarDensityChart_symm_trans_and_symm α β).1
        (contDiffOn_scalarDensityChart_symm_trans_and_symm α β).2 hZκ hZα
        (tensorReading S T α) := by
  set σ := (scalarDensityChart I β.1).symm.trans (scalarDensityChart I α.1)
  set τ := (scalarDensityChart J β.2).symm.trans (scalarDensityChart J α.2)
  set κ := (scalarDensityChart (I.prodWithLp J) β).symm.trans
    (scalarDensityChart (I.prodWithLp J) α)
  set L := prodContinuousLinearEquiv 2 ℝ E E'
  have hσ := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := I) α.1 β.1
  have hτ := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := J) α.2 β.2
  have hκ := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := I.prodWithLp J) α β
  have hZL : MapsTo L Z ((U₁ ×ˢ U₂ : Opens (E × E')) : Set (E × E')) := fun z hz ↦ by
    rw [hZ] at hz; simpa [L] using hz
  have hZβ : Z ≤ ⟨(scalarDensityChart (I.prodWithLp J) β).target,
      (scalarDensityChart (I.prodWithLp J) β).open_target⟩ := fun z hz ↦ (hZκ hz).1
  have hU₁β : U₁ ≤ ⟨(scalarDensityChart I β.1).target, (scalarDensityChart I β.1).open_target⟩ :=
    fun x hx ↦ (hU₁ hx).1
  have hU₂β : U₂ ≤ ⟨(scalarDensityChart J β.2).target, (scalarDensityChart J β.2).open_target⟩ :=
    fun x hx ↦ (hU₂ hx).1
  have hUβ : U₁ ×ˢ U₂ ≤ (⟨(scalarDensityChart I β.1).target,
      (scalarDensityChart I β.1).open_target⟩ : Opens E) ×ˢ
      (⟨(scalarDensityChart J β.2).target, (scalarDensityChart J β.2).open_target⟩ : Opens E') :=
    fun p hp ↦ Opens.mem_prod.2 ⟨hU₁β (Opens.mem_prod.1 hp).1, hU₂β (Opens.mem_prod.1 hp).2⟩
  -- On `Z`, the transition `κ` of `M × N` is the product of the transitions `σ` and `τ`.
  have heq : EqOn κ (L.symm ∘ Prod.map σ τ ∘ L) Z := fun z hz ↦ by
    simp only [κ, OpenPartialHomeomorph.trans_apply,
      scalarDensityChart_prodWithLp_symm_apply β (hZβ hz)]
    simp [σ, τ, L, Prod.ext_iff]
  have hκs := surjective_fderiv_scalarDensityChart_symm_trans (I := I.prodWithLp J) α β hZκ
  -- The left side is the tensor product of the pullbacks of the readings at `α.1` and `α.2`, and
  -- so is the right side, by `compCLMOfSubmersion_transportCLM_tensorProduct`.
  rw [tensorReading, map_smul, restrictCLM_transportCLM L _ hZL hZβ hUβ,
    restrictCLM_tensorProduct _ _ _ hU₁β hU₂β hUβ (Opens.coe_prod U₁ U₂).subset,
    restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph S α.1 β.1 hU₁,
    restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph T α.2 β.2 hU₂,
    ← compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hσ.1 hσ.2 hU₁ _
      (hsurj := surjective_fderiv_scalarDensityChart_symm_trans α.1 β.1 hU₁),
    ← compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hτ.1 hτ.2 hU₂ _
      (hsurj := surjective_fderiv_scalarDensityChart_symm_trans α.2 β.2 hU₂),
    ← compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hκ.1 hκ.2 hZκ hZα
      (hsurj := hκs),
    ← compCLMOfSubmersion_congr volume volume (hκ.1.mono hZκ) hZα hκs heq
      (hf₂ := (hκ.1.mono hZκ).congr heq.symm) (hf₂Ω := hZα.congr heq)
      (hsurj₂ := fun q hq ↦ by
        rw [← (Filter.eventuallyEq_of_mem (Z.isOpen.mem_nhds hq) heq).fderiv_eq (𝕜 := ℝ)]
        exact hκs q hq),
    tensorReading, map_smul, compCLMOfSubmersion_transportCLM_tensorProduct]

/-- The scaled Euclidean tensor products of the readings form a compatible family. -/
private theorem isCompatibleChartFamily_tensorReading
    (S : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜) (T : BundleDistribution J N ℝ (Trivial N ℝ) 𝕜) :
    IsCompatibleChartFamily (I.prodWithLp J)
      (fun α ↦ ⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩) (tensorReading S T) := by
  refine isCompatibleChartFamily_iff.2 fun α β B hB hBβ hBα ↦ ?_
  set σ := (scalarDensityChart I β.1).symm.trans (scalarDensityChart I α.1)
  set τ := (scalarDensityChart J β.2).symm.trans (scalarDensityChart J α.2)
  -- Each point of `B` lies in a box `U₁ × U₂ ⊆ B` with `U₁` and `U₂` in the sources of the
  -- transitions `σ` and `τ` of the factors.
  have hbox (z : B) : ∃ U₁ : Opens E, ∃ U₂ : Opens E', ofLp (z : WithLp 2 (E × E')) ∈ U₁ ×ˢ U₂ ∧
      (U₁ : Set E) ⊆ σ.source ∧ (U₂ : Set E') ⊆ τ.source ∧
      ofLp ⁻¹' ((U₁ : Set E) ×ˢ (U₂ : Set E')) ⊆ (B : Set (WithLp 2 (E × E'))) := by
    obtain ⟨hzβ, hzα⟩ := hB z.property
    simp only [OpenPartialHomeomorph.symm_symm] at hzβ hzα
    have hzβ' := hzβ
    rw [scalarDensityChart_prodWithLp_target] at hzβ'
    rw [mem_preimage, scalarDensityChart_prodWithLp_symm_apply β hzβ,
      (scalarDensityChart_prodWithLp_eqOnSource α).source_eq, prodWithLp_source] at hzα
    obtain ⟨u, v, hu, hv, hzu, hzv, hus, hvt, huv⟩ :=
      WithLp.exists_isOpen_prod_preimage_ofLp_subset B.isOpen z.property σ.open_source
        τ.open_source ⟨hzβ'.1, hzα.1⟩ ⟨hzβ'.2, hzα.2⟩
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, Opens.mem_prod.2 ⟨hzu, hzv⟩, hus, hvt, huv⟩
  choose U₁ U₂ hz hU₁ hU₂ hUB using hbox
  let Z (z : B) : Opens (WithLp 2 (E × E')) :=
    ⟨ofLp ⁻¹' ((U₁ z : Set E) ×ˢ (U₂ z : Set E')),
      ((U₁ z).isOpen.prod (U₂ z).isOpen).preimage (prodContinuousLinearEquiv 2 ℝ E E').continuous⟩
  have hcover : ⨆ z, Z z = B := le_antisymm (iSup_le fun z ↦ hUB z) fun z hzB ↦
    Opens.mem_iSup.2 ⟨⟨z, hzB⟩, hz ⟨z, hzB⟩⟩
  refine Distribution.eq_of_forall_restrictCLM_eq hcover fun z ↦ ?_
  have hκ := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := I.prodWithLp J) α β
  have hκs := surjective_fderiv_scalarDensityChart_symm_trans (I := I.prodWithLp J) α β hB
  -- Both sides, restricted to the box `Z z`, are computed by `restrictCLM_tensorReading_eq`.
  rw [Distribution.restrictCLM_restrictCLM (hUB z) hBβ,
    ← compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hκ.1 hκ.2 hB hBα
      (hsurj := hκs),
    restrictCLM_compCLMOfSubmersion volume volume (hκ.1.mono hB) hBα hκs (hUB z),
    compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hκ.1 hκ.2 ((hUB z).trans hB)
      (hBα.mono_left (hUB z))]
  exact restrictCLM_tensorReading_eq S T α β (hU₁ z) (hU₂ z) rfl _ _

/-! ### The tensor product -/

variable (S : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜)
  (T : BundleDistribution J N ℝ (Trivial N ℝ) 𝕜)

/-- **The tensor product of scalar distributions** on a product of manifolds (Hörmander I, §6.3).
For scalar distributions `S` on `M` and `T` on `N`, `S ⊗ T` is the scalar distribution on `M × N`,
with the Euclidean product model, whose reading in the preferred chart at each point `α` is the
Euclidean tensor product `S_{α.1} ⊗ T_{α.2}` of the readings of `S` and `T`, moved to
`WithLp 2 (E × E')` and multiplied by the constant `c_W / (c_E c_{E'})` relating the Haar measures
in which the readings of `M`, `N` and `M × N` pair with functions
(`TauCeti.BundleDistribution.chartReading_tensorProduct`). -/
def tensorProduct : BundleDistribution (I.prodWithLp J) (M × N) ℝ (Trivial (M × N) ℝ) 𝕜 :=
  ofChartReadings (fun _ ↦ le_rfl) extChartAt_mem_scalarDensityChart_target
    (tensorReading_apply_mem_range S T) (isCompatibleChartFamily_tensorReading S T)

/-- **The tensor product in charts.** The reading of `S ⊗ T` in the preferred chart at `α` is the
Euclidean tensor product of the readings of `S` at `α.1` and of `T` at `α.2`, moved to
`WithLp 2 (E × E')` and multiplied by `c_W / (c_E c_{E'})`
(`TauCeti.BundleDistribution.tensorProductScale`), where `μ_X = c_X • volume` for the Haar measure
`μ_X` of `Module.finBasis ℝ X` and `W = WithLp 2 (E × E')`. -/
@[simp]
theorem chartReading_tensorProduct (α : M × N) :
    (S.tensorProduct T).chartReading α =
      tensorProductScale E E' •
        transportCLM (prodContinuousLinearEquiv 2 ℝ E E')
          (mapsTo_scalarDensityChart_prodWithLp_target α)
          ((S.chartReading α.1).tensorProduct (T.chartReading α.2)
            (Opens.coe_prod _ _).subset) := by
  have hα := restrictCLM_chartReading_ofChartReadings (fun _ ↦ le_rfl)
    extChartAt_mem_scalarDensityChart_target (tensorReading_apply_mem_range S T)
    (isCompatibleChartFamily_tensorReading S T) α
  rwa [Distribution.restrictCLM_self] at hα

variable {S T} in
/-- **Characterization of the tensor product.** A scalar distribution on `M × N` is `S ⊗ T` exactly
when its reading in every preferred chart is the scaled Euclidean tensor product of the readings of
`S` and `T` of `TauCeti.BundleDistribution.chartReading_tensorProduct`. -/
theorem eq_tensorProduct_iff
    {P : BundleDistribution (I.prodWithLp J) (M × N) ℝ (Trivial (M × N) ℝ) 𝕜} :
    P = S.tensorProduct T ↔ ∀ α, P.chartReading α =
      tensorProductScale E E' •
        transportCLM (prodContinuousLinearEquiv 2 ℝ E E')
          (mapsTo_scalarDensityChart_prodWithLp_target α)
          ((S.chartReading α.1).tensorProduct (T.chartReading α.2) (Opens.coe_prod _ _).subset) :=
  ⟨fun hP α ↦ hP ▸ chartReading_tensorProduct S T α, fun hP ↦
    (eq_ofChartReadings_iff (fun _ ↦ le_rfl) extChartAt_mem_scalarDensityChart_target
      (tensorReading_apply_mem_range S T) (isCompatibleChartFamily_tensorReading S T)).2
      fun α ↦ by rw [Distribution.restrictCLM_self, hP α, tensorReading]⟩

/-! ### Bilinearity -/

/-- The tensor product is additive in the first factor. -/
@[simp]
theorem add_tensorProduct (S' : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜) :
    (S + S').tensorProduct T = S.tensorProduct T + S'.tensorProduct T := by
  refine ((eq_tensorProduct_iff).2 fun α ↦ ?_).symm
  rw [chartReading_add, chartReading_tensorProduct, chartReading_tensorProduct, chartReading_add,
    Distribution.add_tensorProduct, map_add, smul_add]

/-- The tensor product is additive in the second factor. -/
@[simp]
theorem tensorProduct_add (T' : BundleDistribution J N ℝ (Trivial N ℝ) 𝕜) :
    S.tensorProduct (T + T') = S.tensorProduct T + S.tensorProduct T' := by
  refine ((eq_tensorProduct_iff).2 fun α ↦ ?_).symm
  rw [chartReading_add, chartReading_tensorProduct, chartReading_tensorProduct, chartReading_add,
    Distribution.tensorProduct_add, map_add, smul_add]

/-- The tensor product is homogeneous in the first factor. -/
@[simp]
theorem smul_tensorProduct (a : 𝕜) : (a • S).tensorProduct T = a • S.tensorProduct T := by
  refine ((eq_tensorProduct_iff).2 fun α ↦ ?_).symm
  rw [chartReading_smul, chartReading_tensorProduct, chartReading_smul,
    Distribution.smul_tensorProduct, smul_comm, transportCLM_smul]

/-- The tensor product is homogeneous in the second factor. -/
@[simp]
theorem tensorProduct_smul (a : 𝕜) : S.tensorProduct (a • T) = a • S.tensorProduct T := by
  refine ((eq_tensorProduct_iff).2 fun α ↦ ?_).symm
  rw [chartReading_smul, chartReading_tensorProduct, chartReading_smul,
    Distribution.tensorProduct_smul, smul_comm, transportCLM_smul]

/-- The tensor product with zero on the left is zero. -/
@[simp]
theorem zero_tensorProduct :
    (0 : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜).tensorProduct T = 0 := by
  simpa using add_tensorProduct (0 : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜) T 0

/-- The tensor product with zero on the right is zero. -/
@[simp]
theorem tensorProduct_zero :
    S.tensorProduct (0 : BundleDistribution J N ℝ (Trivial N ℝ) 𝕜) = 0 := by
  simpa using tensorProduct_add S (0 : BundleDistribution J N ℝ (Trivial N ℝ) 𝕜) 0

/-- The tensor product is additive over finite sums in the first factor. -/
theorem sum_tensorProduct {ι : Type*} (s : Finset ι)
    (S : ι → BundleDistribution I M ℝ (Trivial M ℝ) 𝕜) :
    (∑ i ∈ s, S i).tensorProduct T = ∑ i ∈ s, (S i).tensorProduct T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_tensorProduct, ih]

/-- The tensor product is additive over finite sums in the second factor. -/
theorem tensorProduct_sum {ι : Type*} (s : Finset ι)
    (T : ι → BundleDistribution J N ℝ (Trivial N ℝ) 𝕜) :
    S.tensorProduct (∑ i ∈ s, T i) = ∑ i ∈ s, S.tensorProduct (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorProduct_add, ih]

/-! ### Extension of the values and conjugation -/

/-- The tensor product does not depend on the field of values: the tensor product of `S` and `T`,
read as a complex-valued distribution, is that of `S` and `T` read as complex-valued
distributions. -/
theorem tensorProduct_algebraMap_postcomp :
    tensorProduct (((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ S)
        (((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ T) =
      ((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _
        (S.tensorProduct T) := by
  refine (eq_tensorProduct_iff.2 fun α ↦ ?_).symm
  simp only [chartReading_algebraMap_postcomp, chartReading_tensorProduct]

/-- The tensor product commutes with complex conjugation. -/
theorem tensorProduct_conj_postcomp (S : BundleDistribution I M ℝ (Trivial M ℝ) ℂ)
    (T : BundleDistribution J N ℝ (Trivial N ℝ) ℂ) :
    tensorProduct (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ S)
        (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) =
      conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ (S.tensorProduct T) := by
  refine (eq_tensorProduct_iff.2 fun α ↦ ?_).symm
  simp only [chartReading_conj_postcomp, chartReading_tensorProduct, map_smul,
    mapCLM_transportCLM, mapCLM_conj_tensorProduct]

/-! ### Products with smooth functions -/

/-- **Products of a tensor product with smooth functions.** If `h (x, y) = f x * g y` for smooth
functions `f` on `M` and `g` on `N`, then `h (S ⊗ T) = f S ⊗ g T`. -/
theorem smulLeftDualCLM_tensorProduct (f : C^∞⟮I, M; ℝ⟯) (g : C^∞⟮J, N; ℝ⟯)
    (h : C^∞⟮I.prodWithLp J, M × N; ℝ⟯) (hfg : ∀ p, h p = f p.1 * g p.2) :
    BundleTest.smulLeftDualCLM h (S.tensorProduct T) =
      BundleDistribution.tensorProduct (BundleTest.smulLeftDualCLM f S)
        (BundleTest.smulLeftDualCLM g T) := by
  refine ((eq_tensorProduct_iff (S := BundleTest.smulLeftDualCLM f S)
    (T := BundleTest.smulLeftDualCLM g T)).2 fun α ↦ ?_)
  set c₁ := scalarDensityChart I α.1
  set c₂ := scalarDensityChart J α.2
  have hf := f.contDiffOn_comp_scalarDensityChart_symm α.1
  have hg := g.contDiffOn_comp_scalarDensityChart_symm α.2
  -- The product `(u, v) ↦ f (c₁⁻¹ u) * g (c₂⁻¹ v)` of the readings of `f` and `g`.
  have hfg' : ContDiffOn ℝ ∞ (fun z : E × E' ↦ f (c₁.symm z.1) * g (c₂.symm z.2))
      ((⟨c₁.target, c₁.open_target⟩ : Opens E) ×ˢ (⟨c₂.target, c₂.open_target⟩ : Opens E') :
        Opens (E × E')) :=
    (hf.comp contDiffOn_fst fun z hz ↦ (Opens.mem_prod.1 hz).1).mul
      (hg.comp contDiffOn_snd fun z hz ↦ (Opens.mem_prod.1 hz).2)
  rw [chartReading_smulLeftDualCLM, chartReading_tensorProduct, chartReading_smulLeftDualCLM,
    chartReading_smulLeftDualCLM,
    ← smulLeftCLMOfContDiffOn_tensorProduct _ _ (Opens.coe_prod _ _) hf hg hfg' fun _ _ ↦ rfl,
    map_smul]
  congr 1
  ext φ
  rw [smulLeftCLMOfContDiffOn_apply, transportCLM_apply, transportCLM_apply,
    smulLeftCLMOfContDiffOn_apply]
  congr 1
  ext z
  simp only [ContinuousLinearEquiv.transportTestFunction_apply,
    TestFunction.smulLeftCLMOfContDiffOn_apply, Function.comp_apply, smul_eq_mul]
  -- Where `φ` does not vanish, `c⁻¹` is the product of `c₁⁻¹` and `c₂⁻¹`.
  by_cases hz : (prodContinuousLinearEquiv 2 ℝ E E').symm z ∈
    (scalarDensityChart (I.prodWithLp J) α).target
  · rw [scalarDensityChart_prodWithLp_symm_apply α hz, hfg, prodContinuousLinearEquiv_symm_apply,
      toLp_fst, toLp_snd]
  · rw [show φ ((prodContinuousLinearEquiv 2 ℝ E E').symm z) = 0 from φ.zero_on_compl hz,
      mul_zero, mul_zero]

end BundleDistribution

end TauCeti
