/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Geometry.Lie.Distribution.Basic
public import TauCeti.Geometry.Lie.TestFunction.Chart
import TauCeti.Analysis.Distribution.TestFunction.Postcomp

/-!
# Compactly supported distributions in a chart

A compactly supported distribution `T` on a manifold `M` is pulled back to a distribution on the
image of a chart: its value on a test function there is the value of `T` on the extension by zero of
that test function to `M`. Local statements about distributions on `M` are reduced in this way to
statements about distributions on open subsets of a vector space.

## Main definitions

* `TauCeti.CompactlySupportedDistribution.inChart I x`: the distributions in the chart at `x`,
  linearly in the distribution.

## Main results

* `TauCeti.CompactlySupportedDistribution.complexPairing_inChart`: its value on complex test
  functions.
* `TauCeti.CompactlySupportedDistribution.symm_mem_of_mem_dsupport_inChart`: if `T` is supported on
  a closed set `K`, then its support in a chart consists of points of `K`.
-/

public section

noncomputable section

open Distribution Set TopologicalSpace
open scoped ContDiff Distributions Manifold TauCeti.ManifoldWeakWhitney

namespace TauCeti.CompactlySupportedDistribution

open LieTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The distribution `T` in the chart at `x`, before it is made linear in `T`. -/
private def inChartAux (x : M) (T : CompactlySupportedDistribution I M) :
    𝓓'(extChartTargetOpens I x, ℂ) :=
  ((T.ofConv ∘L extendChartCLM I x).restrictScalars ℝ) ∘L
    TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM

private theorem inChartAux_apply (x : M) (T : CompactlySupportedDistribution I M)
    (θ : 𝓓(extChartTargetOpens I x, ℝ)) : inChartAux x T θ =
      T (extendChartCLM I x (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM θ)) :=
  rfl

variable (I) in
/-- A compactly supported distribution `T` on `M` in the chart at `x`, as a complex-valued
distribution on the image of the chart: its value on a real test function there is the value of `T`
on the extension by zero of that function. It is linear in `T`. -/
def inChart (x : M) : CompactlySupportedDistribution I M →ₗ[ℂ] 𝓓'(extChartTargetOpens I x, ℂ) where
  toFun := inChartAux x
  map_add' S T := by ext θ; simp [inChartAux_apply]
  map_smul' c T := by ext θ; simp [inChartAux_apply]

/-- The value of `T` in the chart at a real test function `θ` is the value of `T` at the extension
by zero of `θ` from the chart. -/
@[simp]
theorem inChart_apply (T : CompactlySupportedDistribution I M) (x : M)
    (θ : 𝓓(extChartTargetOpens I x, ℝ)) : inChart I x T θ =
      T (extendChartCLM I x (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM θ)) :=
  inChartAux_apply x T θ

/-- The complex-linear extension of `T` in the chart is the pullback of `T` to complex test
functions. -/
@[simp]
theorem complexPairing_inChart (T : CompactlySupportedDistribution I M) (x : M)
    (φ : 𝓓(extChartTargetOpens I x, ℂ)) :
    (inChart I x T).complexPairing φ = T (extendChartCLM I x φ) := by
  rw [complexPairing_apply, inChart_apply, inChart_apply]
  conv_rhs => rw [← TestFunction.postcompCLM_re_add_I_smul_im φ]
  simp only [map_add, map_smul, smul_eq_mul]

/-- If `T` is supported on `K`, then its support in a chart consists of points of `K`. -/
theorem symm_mem_of_mem_dsupport_inChart {K : Set M} (hK : IsClosed K)
    {T : CompactlySupportedDistribution I M} (hT : T ∈ supportedOn K) {x : M} {z : E}
    (hz : z ∈ (extChartAt I x).target) (hzT : z ∈ dsupport (inChart I x T)) :
    (extChartAt I x).symm z ∈ K := by
  by_contra hzK
  refine (mem_dsupport_iff_not_isVanishingOn _).1 hzT
    ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Kᶜ) ⟨hz, hzK⟩
    ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      hK.isOpen_compl) fun θ hθ ↦ ?_
  -- A test function supported in the chart image of `Kᶜ` extends to one supported in `Kᶜ`.
  let φ : 𝓓(extChartTargetOpens I x, ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM θ
  rw [inChart_apply]
  refine mem_supportedOn_iff.1 hT _ fun p hp ↦ ?_
  rw [coe_extendChartCLM, tsupport_extendByZero] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hqφ : extChartAt I x q ∈ tsupport φ := by
    rw [← (chartEquiv I x).apply_symm_apply φ, tsupport_chartEquiv]
    exact mem_image_of_mem _ (mem_image_of_mem _ hq)
  have := (hθ (tsupport_comp_subset Complex.ofReal_zero θ hqφ)).2
  rwa [mem_preimage, (extChartAt I x).left_inv
    (by simpa using mem_chartSourceOpens.1 q.property)] at this

/-- The support of a distribution supported on `K` meets the support of a test function `a`, both
read in a chart, in points of `K ∩ tsupport a`. -/
theorem tsupport_chartEquiv_inter_dsupport_inChart_subset {K : Set M} (hK : IsClosed K)
    {T : CompactlySupportedDistribution I M} (hT : T ∈ supportedOn K) {x : M}
    {a : LieTestFunction I M} (ha : tsupport a ⊆ chartSourceOpens H x) :
    tsupport (chartEquiv I x (restrict a ha)) ∩ dsupport (inChart I x T) ⊆
      extChartAt I x '' (K ∩ tsupport a) := by
  rintro z ⟨hz, hzT⟩
  rw [tsupport_chartEquiv, tsupport_restrict] at hz
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hz
  have hps : (p : M) ∈ (extChartAt I x).source := by simpa using mem_chartSourceOpens.1 p.property
  have := symm_mem_of_mem_dsupport_inChart hK hT ((extChartAt I x).map_source hps) hzT
  exact mem_image_of_mem _ ⟨by rwa [(extChartAt I x).left_inv hps] at this, hp⟩

end TauCeti.CompactlySupportedDistribution
