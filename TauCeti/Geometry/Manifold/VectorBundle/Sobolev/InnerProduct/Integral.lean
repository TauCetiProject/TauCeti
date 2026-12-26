/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.InnerProduct
import TauCeti.Geometry.Manifold.Density.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The integral of Sobolev functions and the `L²` inner product of Sobolev sections

Let `M` be a compact Riemannian manifold of dimension `n` without boundary. The integral against the
Riemannian volume extends from the smooth functions to a continuous linear functional on `H^s`, for
every real order `s` (`TauCeti.SquareChartPartition.sobolevIntegralL`): it is the value of the
distribution at the Riemannian density.

For a bundle `W` with a smooth fibre metric and `n < 2 s`, the form `(χ, φ) ↦ ∫ ⟪χ, φ⟫ dV` on
`H^s(W)` is the `L²` inner product. It is positive semidefinite, and it is definite, since a section
orthogonal to all smooth sections vanishes: every test of `W` with values in the densities is
`⟪σ, ·⟫ dV` for a smooth section `σ`. Since a null vector of a positive semidefinite symmetric form
lies in its kernel, `⟪χ, χ⟫ = 0` only for `χ = 0`.

## Main definitions

* `TauCeti.SquareChartPartition.sobolevIntegralL`: the integral of `H^s` functions.

## Main results

* `TauCeti.SquareChartPartition.sobolevIntegralL_ofContMDiffSection`: on smooth functions it is the
  integral against the Riemannian volume.
* `TauCeti.SquareChartPartition.sobolevIntegralL_sobolevSMulL_sobolevInnerL_self_nonneg`:
  `0 ≤ ∫ P ⟪χ, χ⟫ dV` for a potential `P ≥ 0` in `H^s`.
* `TauCeti.SquareChartPartition.eq_zero_of_forall_sobolevIntegralL_sobolevInnerL_eq_zero`: an `H^s`
  section that is `L²`-orthogonal to the smooth sections is zero.
* `TauCeti.SquareChartPartition.sobolevInnerL_self_eq_zero_iff`: `⟪χ, χ⟫ = 0` exactly when `χ = 0`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti.SquareChartPartition

open BundleDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) {s : ℝ}

/-! ### Integration against the Riemannian volume -/

section Integral

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle F W] [VectorBundle ℝ F W]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F W]
  {B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}

/-- **Nonnegative potentials.** If `P ∈ H^s` is given by a nonnegative function, then
`0 ≤ ∫ P ⟪χ, χ⟫ dV` for every `χ ∈ H^s(W)`. -/
theorem sobolevIntegralL_sobolevSMulL_sobolevInnerL_self_nonneg (hs : finrank ℝ E < 2 * s)
    {P : A.sobolevSpace s} {p : M → ℝ} (hp₀ : ∀ x, 0 ≤ p x)
    (hP : A.toDistribution s P = ofSection 𝓘(ℝ, E) ℝ (W := Trivial M ℝ) p)
    (χ : B.sobolevSpace s) :
    0 ≤ A.sobolevIntegralL s (A.sobolevSMulL A hs P (A.sobolevInnerL B hs χ χ)) := by
  by_cases hp : LocallyIntegrableSection 𝓘(ℝ, E) ℝ (W := Trivial M ℝ) p
  swap
  · have hP₀ : P = 0 := A.toDistribution_injective s <| by
      rw [hP, ofSection_eq_zero_of_not_locallyIntegrableSection hp, map_zero]
    rw [hP₀, map_zero, zero_apply, map_zero]
  refine (B.denseRange_ofContMDiffSection s).induction_on
    (p := fun χ ↦ 0 ≤ A.sobolevIntegralL s (A.sobolevSMulL A hs P (A.sobolevInnerL B hs χ χ))) χ
    (isClosed_le continuous_const (by fun_prop)) fun σ ↦ ?_
  rw [sobolevInnerL_ofContMDiffSection]
  set q := ((ContMDiffRiemannianMetric.ofInnerProductSpace 𝓘(ℝ, E) ∞ F
    W).toBilinearSection.clmApply σ).clmApply σ
  refine sobolevIntegralL_nonneg (fun x ↦ ?_) (toDistribution_sobolevSMulL hs hp
    (q.contMDiff.continuous.locallyIntegrableSection _) hP
    (A.toDistribution_ofContMDiffSection s q))
  exact mul_nonneg (hp₀ x) (by simp [q])

/-- The `L²` inner product is positive semidefinite on `H^s(W)`: `0 ≤ ∫ ⟪χ, χ⟫ dV`. -/
theorem sobolevIntegralL_sobolevInnerL_self_nonneg (hs : finrank ℝ E < 2 * s)
    (χ : B.sobolevSpace s) : 0 ≤ A.sobolevIntegralL s (A.sobolevInnerL B hs χ χ) := by
  obtain ⟨u, hu, hχ⟩ := B.exists_ofSection_eq_toDistribution (nonneg_of_finrank_lt_two_mul hs) χ
  exact sobolevIntegralL_nonneg (fun x ↦ real_inner_self_nonneg)
    (toDistribution_sobolevInnerL hs hu hu hχ.symm hχ.symm)

/-- An `H^s` section of `W` that is `L²`-orthogonal to all smooth sections is zero. -/
theorem eq_zero_of_forall_sobolevIntegralL_sobolevInnerL_eq_zero (hs : finrank ℝ E < 2 * s)
    {χ : B.sobolevSpace s}
    (h : ∀ σ : Cₛ^∞⟮𝓘(ℝ, E); F, W⟯,
      A.sobolevIntegralL s (A.sobolevInnerL B hs (B.ofContMDiffSection s σ) χ) = 0) : χ = 0 := by
  obtain ⟨u, hu, hχ⟩ := B.exists_ofSection_eq_toDistribution (nonneg_of_finrank_lt_two_mul hs) χ
  refine B.toDistribution_injective s ?_
  rw [map_zero, ← hχ]
  -- Every dual-density test is `⟪σ, ·⟫ dV` for a smooth section `σ`.
  let g := ContMDiffRiemannianMetric.ofInnerProductSpace 𝓘(ℝ, E) ∞ F W
  ext ψ
  obtain ⟨φ, rfl⟩ := (BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero).surjective ψ
  obtain ⟨σ, rfl⟩ := (BundleTest.ofCompactSpace 𝓘(ℝ, E) F W).surjective φ
  rw [ofSection_apply hu]
  have h1 := h σ
  rw [sobolevIntegralL_eq_integralDensity (u := fun x ↦ ⟪σ x, u x⟫) ?_
    (toDistribution_sobolevInnerL hs (σ.contMDiff.continuous.locallyIntegrableSection _) hu
      (B.toDistribution_ofContMDiffSection s σ) hχ.symm)] at h1
  · refine Eq.trans (congrArg integralDensity (funext fun x ↦ ?_)) h1
    rw [BundleTest.dualDensityCLE_apply_apply, BundleTest.ofCompactSpace_apply,
      ContMDiffRiemannianMetric.ofInnerProductSpace_inner]
  · simpa [g] using hu.clm_bundle_apply (g.toBilinearSection.clmApply σ).contMDiff.continuous

/-- **Definiteness**: `⟪χ, χ⟫` vanishes in `H^s` exactly when `χ` vanishes. -/
@[simp]
theorem sobolevInnerL_self_eq_zero_iff (hs : finrank ℝ E < 2 * s) {χ : B.sobolevSpace s} :
    A.sobolevInnerL B hs χ χ = 0 ↔ χ = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact (A.sobolevInnerL B hs 0).map_zero⟩
  -- The integral of `⟪χ, φ⟫` is a nonnegative symmetric form, so `χ` lies in its kernel.
  let G : LinearMap.BilinForm ℝ (B.sobolevSpace s) :=
    (A.sobolevInnerL B hs).toLinearMap₁₂.compr₂ (A.sobolevIntegralL s).toLinearMap
  have hG (φ ψ : B.sobolevSpace s) : G φ ψ = A.sobolevIntegralL s (A.sobolevInnerL B hs φ ψ) := by
    simp [G]
  have hG₀ (φ : B.sobolevSpace s) : 0 ≤ G φ φ := by
    rw [hG]
    exact sobolevIntegralL_sobolevInnerL_self_nonneg hs φ
  have hχ := (G.apply_apply_same_eq_zero_iff hG₀ (LinearMap.isSymm_def.2 fun φ ψ ↦ by
    rw [hG, hG, sobolevInnerL_comm, RingHom.id_apply])).1 (by rw [hG, h, map_zero])
  refine eq_zero_of_forall_sobolevIntegralL_sobolevInnerL_eq_zero (A := A) hs fun σ ↦ ?_
  rw [sobolevInnerL_comm hs, ← hG]
  exact LinearMap.congr_fun hχ (B.ofContMDiffSection s σ)

end Integral

end TauCeti.SquareChartPartition
