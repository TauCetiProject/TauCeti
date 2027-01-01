/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic
import TauCeti.Geometry.Manifold.Density.Positivity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Trivial
import TauCeti.Topology.Algebra.Module.Complement

/-!
# The integral of Sobolev functions on a compact Riemannian manifold

Let `M` be a compact Riemannian manifold of dimension `n` without boundary. The integral against the
Riemannian volume extends from the smooth functions to a continuous linear functional on `H^s`, for
every real order `s` (`TauCeti.SquareChartPartition.sobolevIntegralL`): it is the value of the
distribution at the Riemannian density, the test `r ↦ r dV`.

## Main definitions

* `TauCeti.SquareChartPartition.sobolevIntegralL`: the integral of `H^s` functions.

## Main results

* `TauCeti.SquareChartPartition.sobolevIntegralL_eq_integralDensity`: on an `H^s` function given by
  a locally integrable function `u`, it is the integral of the density `u dV`.
* `TauCeti.SquareChartPartition.sobolevIntegralL_ofContMDiffSection`: on smooth functions it is the
  integral against the Riemannian volume.
* `TauCeti.SquareChartPartition.sobolevIntegralL_inclusion`: it does not depend on the order `s`.
* `TauCeti.SquareChartPartition.sobolevIntegralL_nonneg`: it is nonnegative on nonnegative
  functions.
* `TauCeti.SquareChartPartition.exists_eq_ofContMDiffSection_trivialConst_add`: every `H^s` function
  is the sum of a constant and a function of mean zero.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped Manifold ContDiff

namespace TauCeti.SquareChartPartition

open BundleDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] {ι : Type*} [Fintype ι]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) {s : ℝ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local instance instIsContinuousRiemannianBundleTangentSpaceSobolevIntegral :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

variable (E M) in
/-- The Riemannian density as a test for functions: `r ↦ r dV`. -/
private def volumeTest : DualDensityTest 𝓘(ℝ, E) M ℝ (Trivial M ℝ) :=
  BundleTest.dualDensityCLE (Trivial.contMDiffRiemannianMetric 𝓘(ℝ, E) ∞ M ℝ)
    riemannianDensitySection_ne_zero
    (BundleTest.ofCompactSpace 𝓘(ℝ, E) ℝ (Trivial M ℝ)
      ⟨fun _ ↦ (1 : ℝ), Trivial.contMDiff_mk_const 1⟩)

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] in
private theorem volumeTest_apply (x : M) (r : ℝ) :
    volumeTest E M x r = r • riemannianDensitySection 𝓘(ℝ, E) M x := by
  simp [volumeTest]

variable (s) in
/-- **The integral of Sobolev functions** against the Riemannian volume, as a continuous linear
functional on `H^s`, for every real order `s`. -/
def sobolevIntegralL : A.sobolevSpace s →L[ℝ] ℝ where
  toFun f := A.toDistribution s f (volumeTest E M)
  map_add' f g := by simp
  map_smul' c f := by simp
  cont := A.continuous_toDistribution_apply s (volumeTest E M)

/-- The integral is the value of the distribution at the Riemannian density. -/
private theorem sobolevIntegralL_apply (f : A.sobolevSpace s) :
    A.sobolevIntegralL s f = A.toDistribution s f (volumeTest E M) :=
  (rfl)

variable {A}

/-- If `f ∈ H^s` is given by a locally integrable function `u`, its integral is the integral of the
density `u dV`. -/
theorem sobolevIntegralL_eq_integralDensity {f : A.sobolevSpace s} {u : M → ℝ}
    (hu : LocallyIntegrableSection 𝓘(ℝ, E) ℝ (W := Trivial M ℝ) u)
    (hf : A.toDistribution s f = ofSection 𝓘(ℝ, E) ℝ (W := Trivial M ℝ) u) :
    A.sobolevIntegralL s f =
      integralDensity fun x ↦ u x • riemannianDensitySection 𝓘(ℝ, E) M x := by
  rw [sobolevIntegralL_apply, hf, ofSection_apply hu]
  simp only [volumeTest_apply]

/-- The integral of a smooth function, as an element of `H^s`, is its integral. -/
@[simp]
theorem sobolevIntegralL_ofContMDiffSection [MeasurableSpace M] [BorelSpace M]
    (u : Cₛ^∞⟮𝓘(ℝ, E); ℝ, Trivial M ℝ⟯) :
    A.sobolevIntegralL s (A.ofContMDiffSection s u) = ∫ x, u x ∂riemannianVolume 𝓘(ℝ, E) M := by
  rw [sobolevIntegralL_eq_integralDensity (u.contMDiff.continuous.locallyIntegrableSection _)
    (A.toDistribution_ofContMDiffSection s u)]
  exact (integral_riemannianVolume_eq_integralDensity_riemannianDensitySection
    u.contMDiff_coe_trivial.continuous (.of_compactSpace _)).symm

/-- The integral does not depend on the order of the Sobolev space. -/
@[simp]
theorem sobolevIntegralL_inclusion {r : ℝ} (h : r ≤ s) (f : A.sobolevSpace s) :
    A.sobolevIntegralL r (A.inclusion h f) = A.sobolevIntegralL s f := by
  rw [sobolevIntegralL_apply, sobolevIntegralL_apply, toDistribution_inclusion]

/-- The integral of a Sobolev function given by a nonnegative function is nonnegative. -/
theorem sobolevIntegralL_nonneg {f : A.sobolevSpace s} {u : M → ℝ} (hu : ∀ x, 0 ≤ u x)
    (hf : A.toDistribution s f = ofSection 𝓘(ℝ, E) ℝ (W := Trivial M ℝ) u) :
    0 ≤ A.sobolevIntegralL s f := by
  by_cases hui : LocallyIntegrableSection 𝓘(ℝ, E) ℝ (W := Trivial M ℝ) u
  · rw [sobolevIntegralL_eq_integralDensity hui hf]
    have : Fact (finrank ℝ E = finrank ℝ E) := ⟨rfl⟩
    refine integralDensity_nonneg fun x c ↦ ?_
    simpa using mul_nonneg (hu x) (riemannianDensity_apply_nonneg x c)
  · rw [sobolevIntegralL_apply, hf, ofSection_eq_zero_of_not_locallyIntegrableSection hui,
      zero_apply]

variable (A) in
/-- **The volume is not zero**: on a nonempty manifold the integral of the constant function `1`
does not vanish. -/
theorem sobolevIntegralL_ofContMDiffSection_trivialConst_one_ne_zero [Nonempty M] :
    A.sobolevIntegralL s
      (A.ofContMDiffSection s (ContMDiffSection.trivialConst 𝓘(ℝ, E) M ∞ 1)) ≠ 0 := by
  borelize M
  rw [sobolevIntegralL_ofContMDiffSection]
  simp [measureReal_eq_zero_iff, NeZero.ne (riemannianVolume 𝓘(ℝ, E) M)]

/-- A function of class `H^s` is the sum of a constant, its mean, and a function of mean zero. -/
theorem exists_eq_ofContMDiffSection_trivialConst_add (f : A.sobolevSpace s) :
    ∃ c : ℝ, ∃ m ∈ (A.sobolevIntegralL s).ker,
      f = A.ofContMDiffSection s (ContMDiffSection.trivialConst 𝓘(ℝ, E) M ∞ c) + m := by
  obtain _ | _ := isEmpty_or_nonempty M
  · -- On the empty manifold every integral vanishes.
    refine ⟨0, f, ?_, by rw [map_zero, map_zero, zero_add]⟩
    refine (A.denseRange_ofContMDiffSection s).induction_on
      (p := fun f ↦ f ∈ (A.sobolevIntegralL s).ker) f (A.sobolevIntegralL s).isClosed_ker
      fun v ↦ ?_
    borelize M
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sobolevIntegralL_ofContMDiffSection,
      integral_of_isEmpty]
  · obtain ⟨m, hm, k, hk, rfl⟩ := Submodule.mem_sup.1
      ((ContinuousLinearMap.isTopCompl_ker_span_singleton
        (sobolevIntegralL_ofContMDiffSection_trivialConst_one_ne_zero A)).isCompl.sup_eq_top ▸
          Submodule.mem_top (x := f))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hk
    exact ⟨c, m, hm, by rw [add_comm, ← map_smul, ← map_smul, smul_eq_mul, mul_one]⟩

end TauCeti.SquareChartPartition
