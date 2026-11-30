/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Geometry.Lie.TestFunction.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.L2

/-!
# Test functions in `L²`

A test function on a manifold `M` (a smooth compactly supported complex function,
`TauCeti.LieTestFunction I M`) is continuous with compact support, hence square integrable for
every measure that is finite on compact sets. This file defines its class in `L²(M, μ)` as a
complex-linear map (`TauCeti.LieTestFunction.toL2`), computes the inner product of two classes
(`TauCeti.LieTestFunction.inner_toL2`), and shows that the map is injective when `μ` charges every
nonempty open set (`TauCeti.LieTestFunction.toL2_injective`) and has dense range on a σ-compact
Hausdorff manifold (`TauCeti.LieTestFunction.denseRange_toL2`), by the
fundamental lemma of the calculus of variations on manifolds.
-/

public section

noncomputable section

open MeasureTheory ComplexConjugate
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.LieTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsLocallyFiniteMeasure μ]

/-- A test function is square integrable for a measure that is finite on compact sets. -/
theorem memLp (u : LieTestFunction I M) : MemLp (u : M → ℂ) 2 μ :=
  u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport

/-- The class in `L²(M, μ)` of a test function, as a complex-linear map. -/
def toL2 : LieTestFunction I M →ₗ[ℂ] Lp ℂ 2 μ where
  toFun u := (memLp μ u).toLp u
  map_add' u v := MemLp.toLp_add (memLp μ u) (memLp μ v)
  map_smul' c u := MemLp.toLp_const_smul c (memLp μ u)

/-- The class of a test function is almost everywhere equal to it. -/
theorem coeFn_toL2 (u : LieTestFunction I M) : toL2 μ u =ᵐ[μ] (u : M → ℂ) :=
  MemLp.coeFn_toLp (memLp μ u)

/-- The `L²` inner product of the classes of two test functions is `∫ conj(u) v dμ`. -/
theorem inner_toL2 (u v : LieTestFunction I M) :
    ⟪toL2 μ u, toL2 μ v⟫_ℂ = ∫ x, conj (u x) * v x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 μ u, coeFn_toL2 μ v] with x hu hv
  rw [hu, hv, RCLike.inner_apply, mul_comm]

/-- A test function is determined by its class in `L²(M, μ)` when `μ` charges every nonempty open
set. -/
theorem toL2_injective [μ.IsOpenPosMeasure] : Function.Injective (toL2 (I := I) μ) := by
  intro u v h
  have h' : (toL2 μ u : M → ℂ) =ᵐ[μ] toL2 μ v := by rw [h]
  have hae : (u : M → ℂ) =ᵐ[μ] v := (coeFn_toL2 μ u).symm.trans (h'.trans (coeFn_toL2 μ v))
  exact DFunLike.coe_injective ((u.continuous.ae_eq_iff_eq μ v.continuous).1 hae)

/-- **Test functions are dense in `L²`.** On a σ-compact Hausdorff manifold,
the classes of the test functions are dense in `L²(M, μ)` for every measure `μ` that is finite on
compact sets. -/
theorem denseRange_toL2 [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] : DenseRange (toL2 (I := I) μ) := by
  rw [DenseRange, ← LinearMap.coe_range]
  exact (LinearMap.range (toL2 μ)).dense_of_contMDiff_hasCompactSupport I fun g hg hgc ↦
    ⟨_, LinearMap.mem_range_self _ ⟨fun x ↦ (g x : ℂ), Complex.ofRealCLM.contMDiff.comp hg,
      hgc.comp_left Complex.ofReal_zero⟩, coeFn_toL2 μ _⟩

end TauCeti.LieTestFunction
