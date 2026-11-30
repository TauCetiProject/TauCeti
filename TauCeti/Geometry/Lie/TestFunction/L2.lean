/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Geometry.Lie.TestFunction.Basic
public import TauCeti.MeasureTheory.Function.Lp.CompactlySupported.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.L2

/-!
# Test functions in `L²`

A test function on a manifold `M` (a smooth compactly supported complex function,
`TauCeti.LieTestFunction I M`) is continuous with compact support, hence square integrable for
every measure that is finite on compact sets. This file forgets a test function to a compactly
supported continuous function (`TauCeti.LieTestFunction.toCompactlySupportedContinuousMap`),
defines its class in `L²(M, μ)` as a complex-linear map (`TauCeti.LieTestFunction.toL2`) through
`CompactlySupportedContinuousMap.toLp`, computes the inner product of two classes
(`TauCeti.LieTestFunction.inner_toL2`), and shows that the map is injective when `μ` charges every
nonempty open set (`TauCeti.LieTestFunction.toL2_injective`) and, for a Borel measure, has dense
range on a σ-compact Hausdorff manifold (`TauCeti.LieTestFunction.denseRange_toL2`), by the
fundamental lemma of the calculus of variations on manifolds.
-/

public section

noncomputable section

open MeasureTheory ComplexConjugate
open scoped CompactlySupported ContDiff Manifold InnerProductSpace

namespace TauCeti.LieTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I M) in
/-- A test function as a compactly supported continuous function, as a complex-linear map. -/
def toCompactlySupportedContinuousMap : LieTestFunction I M →ₗ[ℂ] C_c(M, ℂ) where
  toFun u := ⟨⟨u, u.continuous⟩, u.hasCompactSupport⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `toCompactlySupportedContinuousMap` does not change the underlying function. -/
@[simp]
theorem coe_toCompactlySupportedContinuousMap (u : LieTestFunction I M) :
    ⇑(toCompactlySupportedContinuousMap I M u) = u :=
  (rfl)

/-- A test function is determined by the compactly supported continuous function it defines. -/
theorem toCompactlySupportedContinuousMap_injective :
    Function.Injective (toCompactlySupportedContinuousMap I M) :=
  fun _ _ h ↦ ext fun x ↦ congr($h x)

variable [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]

/-- The class in `L²(M, μ)` of a test function, as a complex-linear map. -/
def toL2 : LieTestFunction I M →ₗ[ℂ] Lp ℂ 2 μ :=
  CompactlySupportedContinuousMap.toLp 2 μ ℂ ∘ₗ toCompactlySupportedContinuousMap I M

/-- The class of a test function is the class of its compactly supported continuous function. -/
theorem toL2_apply (u : LieTestFunction I M) :
    toL2 μ u =
      CompactlySupportedContinuousMap.toLp 2 μ ℂ (toCompactlySupportedContinuousMap I M u) :=
  (rfl)

/-- The class of a test function is almost everywhere equal to it. -/
theorem coeFn_toL2 (u : LieTestFunction I M) : toL2 μ u =ᵐ[μ] (u : M → ℂ) :=
  CompactlySupportedContinuousMap.coeFn_toLp ℂ _

/-- The `L²` inner product of the classes of two test functions is `∫ conj(u) v dμ`. -/
theorem inner_toL2 (u v : LieTestFunction I M) :
    ⟪toL2 μ u, toL2 μ v⟫_ℂ = ∫ x, conj (u x) * v x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 μ u, coeFn_toL2 μ v] with x hu hv
  rw [hu, hv, RCLike.inner_apply, mul_comm]

/-- A test function is determined by its class in `L²(M, μ)` when `μ` charges every nonempty open
set. -/
theorem toL2_injective [μ.IsOpenPosMeasure] : Function.Injective (toL2 (I := I) μ) :=
  (CompactlySupportedContinuousMap.toLp_injective 2 μ ℂ).comp
    toCompactlySupportedContinuousMap_injective

/-- **Test functions are dense in `L²`.** On a σ-compact Hausdorff manifold,
the classes of the test functions are dense in `L²(M, μ)` for every Borel measure `μ` that is
finite on compact sets. -/
theorem denseRange_toL2 [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] [BorelSpace M] :
    DenseRange (toL2 (I := I) μ) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  rw [DenseRange, ← LinearMap.coe_range]
  exact (LinearMap.range (toL2 μ)).dense_of_contMDiff_hasCompactSupport I fun g hg hgc ↦
    ⟨_, LinearMap.mem_range_self _ ⟨fun x ↦ (g x : ℂ), Complex.ofRealCLM.contMDiff.comp hg,
      hgc.comp_left Complex.ofReal_zero⟩, coeFn_toL2 μ _⟩

end TauCeti.LieTestFunction
