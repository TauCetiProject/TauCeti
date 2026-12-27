/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Geometry.Manifold.SmoothApprox
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Topology.ContinuousMap.Bounded.ZeroAtInfty
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Schwartz functions in `Lᵖ`: extension of functionals, `L^∞`, uniform approximation, pairings

A Schwartz function is bounded and continuous, so it has two canonical embeddings into `L^∞(μ)` for
any measure `μ` of temperate growth: directly via `SchwartzMap.toLp ∞ μ` and via
`BoundedContinuousFunction.toLpTop μ 𝕜` applied to `SchwartzMap.toBoundedContinuousFunction`. The
two classes coincide (`SchwartzMap.toLp_top_eq_toLpTop`).

Schwartz functions are dense in `Lᵖ(μ)` for `p < ∞` (`SchwartzMap.denseRange_toLpCLM`), so a
linear functional on them bounded by a multiple of the `Lᵖ` norm extends to a continuous linear
functional on `Lᵖ(μ)` with the same bound
(`SchwartzMap.exists_strongDual_apply_toLp_eq_and_norm_le`). They are not dense in `L^∞(μ)`. On
bounded continuous functions, for any temperate measure `μ`
positive on nonempty open sets, a bounded continuous function lies in the `L^∞(μ)` closure of the
Schwartz functions exactly when it vanishes at infinity along `cocompact E`
(`BoundedContinuousFunction.toLpTop_mem_closure_range_schwartz_toLp_top_iff`): uniform limits of
Schwartz functions vanish at infinity, and conversely cutting off a function vanishing at infinity
by a smooth bump and taking a support-preserving smooth approximation produces a Schwartz uniform
approximant (`Continuous.exists_schwartzMap_norm_sub_le`).

In `L²`, the pairing `∫ ⟪χ, h⟫` of a Schwartz function `χ` with `h ∈ L²` is the `L²` inner product
`⟪χ, h⟫` of the class of `χ` with `h` (`SchwartzMap.integral_inner_eq_inner_toLp`). More generally,
for `u ∈ Lᵖ(μ)`, `1 ≤ p ≤ ∞`, the pairing `φ ↦ ∫ φ • u` is continuous on `𝓢(E, 𝕜)` for any
`RCLike 𝕜` (`MeasureTheory.MemLp.continuous_integral_schwartzMap_smul`).

Every classical derivative of a Schwartz function lies in `Lᵖ(μ)`
(`SchwartzMap.memLp_iteratedFDeriv`), by the decay bounds of the Schwartz seminorms. Hence a
function agreeing on an open set `Ω` with a real-linear combination `∑ⱼ Lⱼ ∘ Gⱼ` of Schwartz
functions has derivatives bounded in `Lᵖ(Ω)` by `∑ⱼ ‖Lⱼ‖ ‖Dᵃ Gⱼ‖_{Lᵖ}`
(`SchwartzMap.lpNorm_iteratedFDeriv_restrict_le_sum`).

## Main declarations

* `SchwartzMap.zero_toLp`, `SchwartzMap.toLp_smul`: `SchwartzMap.toLp` sends `0` to `0` and
  commutes with scalar multiplication, for every exponent `p`.
* `SchwartzMap.toLp_top_eq_toLpTop`: `g.toLp ∞ μ` agrees with
  `BoundedContinuousFunction.toLpTop μ 𝕜 g.toBoundedContinuousFunction`.
* `SchwartzMap.exists_strongDual_apply_toLp_eq_and_norm_le`: a linear functional on the Schwartz
  functions bounded in `Lᵖ(μ)`, `p < ∞`, extends to `Lᵖ(μ)` with the same bound.
* `ContinuousLinearMap.ext_schwartzMap_toLp`: continuous linear maps from `Lᵖ(μ)`, `p < ∞`, that
  agree on Schwartz functions are equal.
* `Continuous.exists_schwartzMap_norm_sub_le`: a continuous function vanishing at infinity can be
  uniformly approximated by Schwartz functions.
* `SchwartzMap.denseRange_toZeroAtInftyCLM`: Schwartz functions are dense in `C₀`.
* `BoundedContinuousFunction.toLpTop_mem_closure_range_schwartz_toLp_top_iff`: a bounded continuous
  function lies in the `L^∞(μ)` closure of the Schwartz functions iff it vanishes at infinity.
* `SchwartzMap.integral_inner_eq_inner_toLp`: the pairing `∫ ⟪χ, h⟫` of a Schwartz function with
  `h ∈ L²` is the `L²` inner product.
* `SchwartzMap.inner_toLp`: the `L²` inner product of two Schwartz functions is the integral
  of their pointwise inner product.
* `MeasureTheory.MemLp.continuous_integral_schwartzMap_smul`: for `u ∈ Lᵖ(μ)`, `1 ≤ p ≤ ∞`, the
  pairing `φ ↦ ∫ φ • u` is continuous on the Schwartz functions.
* `SchwartzMap.memLp_iteratedFDeriv`: the derivatives of a Schwartz function are in `Lᵖ`.
* `SchwartzMap.lpNorm_iteratedFDeriv_restrict_le_sum`: on an open set where a function agrees with
  a real-linear combination `∑ⱼ Lⱼ ∘ Gⱼ` of Schwartz functions, its derivatives are bounded in `Lᵖ`
  by those of the `Gⱼ`.
* `ContinuousLinearMap.toSchwartzBilinear`, `ContinuousLinearMap.toSchwartzBilinear_apply`,
  `ContinuousLinearMap.norm_toSchwartzBilinear_le`,
  `ContinuousLinearMap.toSchwartzBilinear_injective`: the continuous Schwartz bilinear form
  `(f, g) ↦ ∫ x, T (f.toLp 2 μ) x * g x ∂μ` induced by an `L²`-bounded linear operator `T` over
  any `RCLike 𝕜`, its Bochner-integral evaluation formula, its Cauchy–Schwarz bound, and its
  injectivity on finite-dimensional spaces with the Borel σ-algebra.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., §2.2 (Schwartz functions and approximation).
* G. B. Folland, *Real Analysis*, 2nd ed., §8.1 (density of smooth compactly supported functions in
  `C₀`).
* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. **120** (1984), 371–397.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal SchwartzMap Topology

namespace SchwartzMap

section Linear

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopologyEither E F]
  {μ : Measure E} [μ.HasTemperateGrowth] {p : ℝ≥0∞}

/-- The `Lᵖ` class of the zero Schwartz function is zero, for every exponent `p`. -/
@[simp] theorem zero_toLp : (0 : 𝓢(E, F)).toLp p μ = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact toLp_zero _
  · rw [toLp_of_ne_zero _ hp]
    exact MemLp.toLp_zero _

/-- `SchwartzMap.toLp` commutes with scalar multiplication, for every exponent `p`. -/
@[simp] theorem toLp_smul [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (f : 𝓢(E, F)) : (c • f).toLp p μ = c • f.toLp p μ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [toLp_of_ne_zero _ hp, toLp_of_ne_zero _ hp]
    exact MemLp.toLp_const_smul c _

/-- Postcomposition by a continuous linear map commutes with taking the `Lᵖ` class. -/
@[simp] theorem toLp_postcompCLM {G : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
    [SecondCountableTopologyEither E G] (f : 𝓢(E, F)) (L : F →L[𝕜] G) :
    (f.postcompCLM L).toLp p μ = L.compLp (f.toLp p μ) := by
  by_cases hp : p = 0
  · subst p
    simp
  apply Lp.ext
  filter_upwards [(f.postcompCLM L).coeFn_toLp hp μ, L.coeFn_compLp (f.toLp p μ),
    f.coeFn_toLp hp μ] with x hx hy hz
  simp [hx, hy, hz]

end Linear

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopologyEither E F]
  [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]

/-- The `L^∞` class of a Schwartz function agrees with `BoundedContinuousFunction.toLpTop` of its
underlying bounded continuous function. -/
theorem toLp_top_eq_toLpTop {μ : Measure E} [μ.HasTemperateGrowth] (g : 𝓢(E, F)) :
    g.toLp ∞ μ = BoundedContinuousFunction.toLpTop μ 𝕜 g.toBoundedContinuousFunction :=
  Lp.ext <| (g.coeFn_toLp ENNReal.top_ne_zero μ).trans
    (BoundedContinuousFunction.coeFn_toLpTop (𝕜 := 𝕜) μ g.toBoundedContinuousFunction).symm

variable [FiniteDimensional ℝ E] {μ : Measure E} [μ.HasTemperateGrowth] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Extension from the Schwartz functions.** A linear functional `S` on the Schwartz functions
with `‖S g‖ ≤ B ‖g‖_p`, `p < ∞`, extends from the dense Schwartz functions to a continuous linear
functional on `Lᵖ(μ)` of norm at most `B`. -/
theorem exists_strongDual_apply_toLp_eq_and_norm_le (hp_top : p ≠ ∞) (S : 𝓢(E, ℂ) →ₗ[ℂ] ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hS : ∀ g : 𝓢(E, ℂ), ‖S g‖ ≤ B * ‖g.toLp p μ‖) :
    ∃ Λ : StrongDual ℂ (Lp ℂ p μ), (∀ g : 𝓢(E, ℂ), Λ (g.toLp p μ) = S g) ∧ ‖Λ‖ ≤ B := by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  set e : 𝓢(E, ℂ) →ₗ[ℂ] Lp ℂ p μ := (toLpCLM ℂ ℂ p μ).toLinearMap
  have he : DenseRange e := by
    have hcoe : ⇑e = ⇑(toLpCLM ℝ ℂ p μ) := by
      ext g : 1
      simp [e]
    rw [DenseRange, hcoe]
    exact denseRange_toLpCLM hp_top
  have hS' : ∀ g, ‖S g‖ ≤ B * ‖e g‖ := fun g ↦ by simpa [e] using hS g
  refine ⟨S.extendOfNorm e, fun g ↦ ?_, (S.extendOfNorm e).opNorm_le_bound hB
    (LinearMap.norm_extendOfNorm_apply_le he B hS')⟩
  simpa [e] using LinearMap.extendOfNorm_eq he ⟨B, hS'⟩ g

/-- **Extensionality from the Schwartz functions.** Two continuous linear maps from `Lᵖ(μ)`,
`p < ∞`, to a Hausdorff space that agree on the classes of Schwartz functions are equal, since
Schwartz functions are dense in `Lᵖ(μ)`. -/
theorem _root_.ContinuousLinearMap.ext_schwartzMap_toLp (hp_top : p ≠ ∞) {M : Type*}
    [TopologicalSpace M] [T2Space M] [AddCommMonoid M] [Module 𝕜 M] {A B : Lp F p μ →L[𝕜] M}
    (h : ∀ φ : 𝓢(E, F), A (φ.toLp p μ) = B (φ.toLp p μ)) : A = B := by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  exact ContinuousLinearMap.ext fun f ↦
    congrFun ((denseRange_toLpCLM hp_top).equalizer A.continuous B.continuous (funext h)) f

end SchwartzMap

/-- **Uniform approximation of `C₀` functions by Schwartz functions.** Any continuous function
vanishing at infinity along `cocompact E` can be uniformly approximated by Schwartz functions. -/
theorem Continuous.exists_schwartzMap_norm_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hfc : Continuous f) (hf : Tendsto f (cocompact E) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : 𝓢(E, F), ∀ x, ‖f x - g x‖ ≤ ε := by
  -- Outside a compact set `K`, `‖f x‖ < ε / 2`.
  obtain ⟨K, hK, hKε⟩ := hasBasis_cocompact.mem_iff.1
    (Metric.tendsto_nhds.1 hf (ε / 2) (by positivity))
  obtain ⟨χ, hχ_smooth, hχ_range, hχ_one, hχ_supp, -⟩ :=
    hK.exists_contDiff_cutoff isOpen_univ (Set.subset_univ K)
  set fcut : E → F := fun x ↦ χ x • f x
  have hfcut_cont : Continuous fcut := hχ_smooth.continuous.smul hfc
  have hfcut_supp : HasCompactSupport fcut := hχ_supp.smul_right
  have hfcut_dist : ∀ x, ‖f x - fcut x‖ ≤ ε / 2 := fun x ↦ by
    by_cases hx : x ∈ K
    · have h1 : χ x = 1 := interior_subset (hχ_one hx)
      simp only [fcut, h1, one_smul, sub_self, norm_zero]
      positivity
    · have hfx : ‖f x‖ < ε / 2 := by simpa [dist_zero_right] using hKε hx
      have hχx : χ x ∈ Set.Icc (0 : ℝ) 1 := hχ_range ⟨x, rfl⟩
      have hsub : f x - fcut x = (1 - χ x) • f x := by simp only [fcut, sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hχx.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hχx.1])).trans hfx.le
  -- Smoothly approximate `fcut` within `ε / 2` while preserving compact support.
  obtain ⟨g₀, hg₀_smooth, hg₀_approx, hg₀_supp⟩ := hfcut_cont.exists_contDiff_approx ⊤
    (ε := fun _ ↦ ε / 2) continuous_const fun _ ↦ by positivity
  refine ⟨(hfcut_supp.mono hg₀_supp).toSchwartzMap hg₀_smooth, fun x ↦ ?_⟩
  have hg : ((hfcut_supp.mono hg₀_supp).toSchwartzMap hg₀_smooth) x = g₀ x :=
    HasCompactSupport.toSchwartzMap_toFun _ _ x
  calc ‖f x - ((hfcut_supp.mono hg₀_supp).toSchwartzMap hg₀_smooth) x‖
      ≤ ‖f x - fcut x‖ + ‖fcut x - g₀ x‖ := by
        rw [hg]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖f x - fcut x‖ + dist (g₀ x) (fcut x) := by rw [dist_comm, dist_eq_norm]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hfcut_dist x) (hg₀_approx x).le
    _ = ε := add_halves ε

/-- Schwartz functions are dense in the continuous functions vanishing at infinity,
with respect to the uniform norm. -/
theorem SchwartzMap.denseRange_toZeroAtInftyCLM (𝕜 E F : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] :
    DenseRange (SchwartzMap.toZeroAtInftyCLM 𝕜 E F) := by
  apply Metric.denseRange_iff.mpr
  intro f ε hε
  obtain ⟨g, hg⟩ := (map_continuous f).exists_schwartzMap_norm_sub_le
    f.zero_at_infty' (half_pos hε)
  refine ⟨g, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [dist_eq_norm]
  apply (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr
  intro x
  simpa only [FunLike.coe_sub, Pi.sub_apply,
    SchwartzMap.toZeroAtInftyCLM_apply] using hg x

namespace BoundedContinuousFunction

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]

/-- **The `L^∞` closure of the Schwartz functions on bounded continuous functions.** For any
temperate measure `μ` that is positive on nonempty open sets, a bounded continuous function
`f : E →ᵇ F` lies in the `L^∞(μ)` closure of the Schwartz functions exactly when `f` vanishes at
infinity along `cocompact E`. -/
theorem toLpTop_mem_closure_range_schwartz_toLp_top_iff {μ : Measure E}
    [μ.HasTemperateGrowth] [μ.IsOpenPosMeasure] (f : E →ᵇ F) :
    toLpTop μ 𝕜 f ∈ closure (Set.range fun g : 𝓢(E, F) ↦ g.toLp ∞ μ) ↔
      Tendsto f (cocompact E) (𝓝 0) := by
  constructor
  · intro hf
    have hiso : Isometry (toLpTop μ 𝕜 : (E →ᵇ F) →L[𝕜] Lp F ∞ μ) :=
      AddMonoidHomClass.isometry_of_norm _ (norm_toLpTop μ)
    have him :
        ((toLpTop μ 𝕜 : (E →ᵇ F) →L[𝕜] Lp F ∞ μ) ''
            Set.range fun g : 𝓢(E, F) ↦ g.toBoundedContinuousFunction) =
          Set.range fun g : 𝓢(E, F) ↦ g.toLp ∞ μ := by
      ext y
      simp [SchwartzMap.toLp_top_eq_toLpTop (𝕜 := 𝕜)]
    have hmem : f ∈ closure (Set.range fun g : 𝓢(E, F) ↦ g.toBoundedContinuousFunction) := by
      rwa [hiso.isUniformInducing.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
        him]
    refine BoundedContinuousFunction.tendsto_cocompact_of_mem_closure ?_ hmem
    rintro _ ⟨g, rfl⟩
    exact g.toZeroAtInfty.zero_at_infty'
  · intro hf
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨g, hpt⟩ := f.continuous.exists_schwartzMap_norm_sub_le hf (half_pos hε)
    refine ⟨g.toLp ∞ μ, ⟨g, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    refine (Lp.norm_le_of_ae_bound_top (C := ε / 2) (by positivity) ?_).trans_lt (half_lt_self hε)
    filter_upwards [Lp.coeFn_sub (toLpTop μ 𝕜 f) (g.toLp ∞ μ),
      coeFn_toLpTop (𝕜 := 𝕜) μ f, g.coeFn_toLp ENNReal.top_ne_zero μ] with x hsub hf' hg'
    rw [hsub, Pi.sub_apply, hf', hg']
    exact hpt x

end BoundedContinuousFunction

/-! ### Pairing Schwartz functions with `L²` functions -/

namespace SchwartzMap

open scoped InnerProductSpace in
/-- The `L²` inner product of two Schwartz functions is the integral of their pointwise
inner product, over either the real or the complex scalars. -/
theorem inner_toLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.HasTemperateGrowth]
    {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [OpensMeasurableSpace E]
    [SecondCountableTopologyEither E F] (f g : 𝓢(E, F)) :
    ⟪f.toLp 2 μ, g.toLp 2 μ⟫_𝕜 = ∫ x, ⟪f x, g x⟫_𝕜 ∂μ := by
  rw [f.toLp_of_ne_zero two_ne_zero]
  exact L2.toLp_inner_of_ae_eq _ (g.coeFn_toLp two_ne_zero μ)

open scoped ComplexInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [SecondCountableTopologyEither E F]
  {μ : Measure E} [μ.HasTemperateGrowth]

/-- The pairing `∫ ⟪χ(x), h(x)⟫ dμ` of a Schwartz function `χ` with `h ∈ L²(μ)` is the `L²` inner
product `⟪χ, h⟫`. -/
theorem integral_inner_eq_inner_toLp (χ : 𝓢(E, F)) (h : Lp F 2 μ) :
    ∫ x, ⟪χ x, h x⟫ ∂μ = ⟪χ.toLp 2 μ, h⟫ := by
  rw [χ.toLp_of_ne_zero two_ne_zero]
  exact (L2.toLp_inner_of_ae_eq (χ.memLp 2 two_ne_zero μ) (EventuallyEq.refl _ _)).symm

end SchwartzMap

/-! ### Derivatives of Schwartz functions in `Lᵖ` -/

namespace SchwartzMap

section IteratedFDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The derivatives of a Schwartz function are in `Lᵖ`.** Every classical derivative of a
Schwartz function lies in `Lᵖ(μ)` for every `p` and every measure `μ` of temperate growth. -/
theorem memLp_iteratedFDeriv (u : 𝓢(E, F)) (i : ℕ) (p : ℝ≥0∞) (hp : p ≠ 0)
    (μ : Measure E := by volume_tac)
    [hμ : μ.HasTemperateGrowth] :
    MemLp (iteratedFDeriv ℝ i u) p μ := by
  -- As for `SchwartzMap.eLpNorm_le_seminorm`, write `Dⁱ u = (1 + ‖x‖) ^ (-k) • (1 + ‖x‖) ^ k Dⁱ u`
  -- with `(1 + ‖x‖) ^ (-k)` in `Lᵖ(μ)` and the second factor bounded.
  obtain ⟨k, hk⟩ := hμ.exists_eLpNorm_lt_top p
  have h_one_add (x : E) : 0 < 1 + ‖x‖ := lt_add_of_pos_of_le zero_lt_one (norm_nonneg x)
  have hc : Continuous (iteratedFDeriv ℝ i u) :=
    (u.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hf' : AEStronglyMeasurable (fun x : E ↦ (1 + ‖x‖) ^ k • iteratedFDeriv ℝ i u x) μ :=
    ((continuous_const.add continuous_norm).pow k).smul hc |>.aestronglyMeasurable
  refine (memLp_iff_eLpNorm_of_ne_zero hp).2 ?_
  calc eLpNorm (iteratedFDeriv ℝ i u) p μ
      = eLpNorm ((fun x : E ↦ (1 + ‖x‖) ^ (-k : ℝ)) •
          fun x ↦ (1 + ‖x‖) ^ k • iteratedFDeriv ℝ i u x) p μ := by
        refine congrArg (eLpNorm · p μ) (funext fun x ↦ ?_)
        simp [(h_one_add x).ne']
    _ ≤ eLpNorm (fun x ↦ (1 + ‖x‖) ^ (-k : ℝ)) p μ *
          eLpNorm (fun x ↦ (1 + ‖x‖) ^ k • iteratedFDeriv ℝ i u x) ⊤ μ :=
        eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top p hf'
    _ < ⊤ := by
        refine ENNReal.mul_lt_top hk ?_
        refine (memLp_top_of_bound hf' (2 ^ k *
          (Finset.Iic (k, i)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) u)
          (ae_of_all μ fun x ↦ ?_)).eLpNorm_lt_top
        rw [norm_smul, norm_pow, Real.norm_of_nonneg (h_one_add x).le]
        exact one_add_le_sup_seminorm_apply (m := (k, i)) le_rfl le_rfl u x

/-- **Derivatives of a function agreeing with combinations of Schwartz functions.** If a function
`f` agrees on an open set `Ω` with a real-linear combination `∑ⱼ Lⱼ ∘ Gⱼ` of Schwartz functions,
then for `1 ≤ p` each of its derivatives is bounded in `Lᵖ(Ω)` by `∑ⱼ ‖Lⱼ‖ ‖Dᵃ Gⱼ‖_{Lᵖ}`. -/
theorem lpNorm_iteratedFDeriv_restrict_le_sum {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure E} [μ.HasTemperateGrowth]
    {ι : Type*} [Fintype ι] {Ω : TopologicalSpace.Opens E} {f : E → F'} (G : ι → 𝓢(E, F))
    (L : ι → F →L[ℝ] F') (hf : Set.EqOn f (fun y ↦ ∑ j, L j (G j y)) Ω) (a : ℕ) :
    lpNorm (iteratedFDeriv ℝ a f) p (μ.restrict Ω) ≤
      ∑ j, ‖L j‖ * lpNorm (iteratedFDeriv ℝ a (G j)) p μ := by
  have hcoe (j : ι) : ⇑(postcompCLM (L j) (G j)) = L j ∘ G j :=
    funext fun y ↦ postcompCLM_apply _ _ y
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hmem (j : ι) : MemLp (iteratedFDeriv ℝ a (L j ∘ G j)) p μ := by
    rw [← hcoe]
    exact memLp_iteratedFDeriv _ a p hp0 μ
  have hD : iteratedFDeriv ℝ a (fun y ↦ ∑ j, (L j ∘ G j) y) = ∑ j, iteratedFDeriv ℝ a (L j ∘ G j) :=
    iteratedFDeriv_sum fun j _ ↦
      ((L j).contDiff.comp ((G j).smooth ⊤)).of_le (by exact_mod_cast le_top)
  -- On the open set `Ω` the derivatives of `f` are those of the combination.
  have hae : iteratedFDeriv ℝ a f =ᵐ[μ.restrict Ω]
      iteratedFDeriv ℝ a (fun y ↦ ∑ j, (L j ∘ G j) y) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    exact ((Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hy) hf).iteratedFDeriv ℝ a).eq_of_nhds
  rw [lpNorm_congr_ae hae, hD]
  calc lpNorm (∑ j, iteratedFDeriv ℝ a (L j ∘ G j)) p (μ.restrict Ω)
      ≤ lpNorm (∑ j, iteratedFDeriv ℝ a (L j ∘ G j)) p μ :=
        lpNorm_mono_measure (memLp_finsetSum' _ fun j _ ↦ hmem j) Measure.restrict_le_self
    _ ≤ ∑ j, lpNorm (iteratedFDeriv ℝ a (L j ∘ G j)) p μ :=
        lpNorm_sum_le (fun j _ ↦ hmem j) Fact.out
    _ ≤ ∑ j, ‖L j‖ * lpNorm (iteratedFDeriv ℝ a (G j)) p μ :=
        Finset.sum_le_sum fun j _ ↦ lpNorm_le_mul_lpNorm_of_ae_le_mul (hmem j).aestronglyMeasurable
          (memLp_iteratedFDeriv (G j) a p hp0 μ) (ae_of_all _ fun y ↦
            (L j).norm_iteratedFDeriv_comp_left ((G j).smooth ⊤).contDiffAt
              (by exact_mod_cast le_top))

end IteratedFDeriv

/-! ### Pairing with `Lᵖ` functions -/

section Pairing

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {μ : Measure E} [μ.HasTemperateGrowth] {p : ℝ≥0∞}

/-- **Pairing a Schwartz function with an `Lᵖ` function is continuous.** For `u ∈ Lᵖ(μ)`,
`1 ≤ p ≤ ∞`, the pairing `φ ↦ ∫ φ • u` is continuous on the Schwartz functions. This generalises
the construction of `MeasureTheory.Lp.toTemperedDistribution` from `ℂ` to any `RCLike 𝕜`, and
from the class of `u` in `Lᵖ(μ)` to a function `u` with `MemLp u p μ`. -/
theorem _root_.MeasureTheory.MemLp.continuous_integral_schwartzMap_smul {u : E → F}
    (hu : MemLp u p μ) (hp : 1 ≤ p) : Continuous fun φ : 𝓢(E, 𝕜) ↦ ∫ x, φ x • u x ∂μ := by
  by_cases hF : CompleteSpace F
  swap
  · simpa only [integral_of_not_completeSpace hF] using continuous_const
  have : Fact (1 ≤ p) := ⟨hp⟩
  have := ENNReal.HolderConjugate.inv_one_sub_inv' hp
  have : Fact (1 ≤ (1 - p⁻¹)⁻¹) := by simp [fact_iff]
  refine (((ContinuousLinearMap.lsmul 𝕜 𝕜).flip.lpPairing μ p (1 - p⁻¹)⁻¹ (hu.toLp u)).comp
    (toLpCLM 𝕜 𝕜 (1 - p⁻¹)⁻¹ μ)).continuous.congr fun φ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, toLpCLM_apply,
    ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp,
    φ.coeFn_toLp (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top)) μ] with x hux hφx
  rw [hux, hφx]

end Pairing

end SchwartzMap

/-! ### Schwartz bilinear form of an `L²`-bounded operator -/

namespace ContinuousLinearMap

section SchwartzBilinear

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [OpensMeasurableSpace V]
  {μ : Measure V} [μ.HasTemperateGrowth]

/-- The continuous bilinear form `𝓢(V, 𝕜) →L[𝕜] StrongDual 𝕜 𝓢(V, 𝕜)` induced by a bounded
linear operator `T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ`, given by
`T.toSchwartzBilinear f g = ∫ x, T (f.toLp 2 μ) x * g x ∂μ`. -/
noncomputable def toSchwartzBilinear (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) :
    𝓢(V, 𝕜) →L[𝕜] StrongDual 𝕜 𝓢(V, 𝕜) :=
  ((SchwartzMap.toLpCLM 𝕜 𝕜 2 μ).precomp 𝕜).comp
    (((mul 𝕜 𝕜).lpPairing μ 2 2).comp
      (T.comp (SchwartzMap.toLpCLM 𝕜 𝕜 2 μ)))

/-- Evaluating `T.toSchwartzBilinear f g` as a Bochner integral. -/
@[simp]
theorem toSchwartzBilinear_apply (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (f g : 𝓢(V, 𝕜)) :
    T.toSchwartzBilinear f g = ∫ x, T (f.toLp 2 μ) x * g x ∂μ := by
  simp only [toSchwartzBilinear, comp_apply, precomp_apply, SchwartzMap.toLpCLM_apply]
  rw [SchwartzMap.toLp_of_ne_zero g two_ne_zero]
  exact lpPairing_mul_toLp_right_eq_integral (T (f.toLp 2 μ)) (g.memLp 2 two_ne_zero μ)

/-- The Schwartz bilinear form of the zero operator is zero. -/
@[simp]
theorem toSchwartzBilinear_zero :
    (0 : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ).toSchwartzBilinear = 0 := by
  simp only [toSchwartzBilinear, zero_comp, comp_zero]

/-- `toSchwartzBilinear` preserves addition of operators. -/
@[simp]
theorem toSchwartzBilinear_add (T S : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) :
    (T + S).toSchwartzBilinear = T.toSchwartzBilinear + S.toSchwartzBilinear := by
  simp only [toSchwartzBilinear, add_comp, comp_add]

/-- `toSchwartzBilinear` preserves scalar multiplication of operators. -/
@[simp]
theorem toSchwartzBilinear_smul (c : 𝕜) (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) :
    (c • T).toSchwartzBilinear = c • T.toSchwartzBilinear := by
  simp only [toSchwartzBilinear, smul_comp, comp_smul]

/-- `toSchwartzBilinear` preserves negation of operators. -/
@[simp]
theorem toSchwartzBilinear_neg (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) :
    (-T).toSchwartzBilinear = -T.toSchwartzBilinear := by
  simp only [toSchwartzBilinear, neg_comp, comp_neg]

/-- `toSchwartzBilinear` preserves subtraction of operators. -/
@[simp]
theorem toSchwartzBilinear_sub (T S : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) :
    (T - S).toSchwartzBilinear = T.toSchwartzBilinear - S.toSchwartzBilinear := by
  simp only [toSchwartzBilinear, sub_comp, comp_sub]

/-- Cauchy–Schwarz bound for `T.toSchwartzBilinear`: the pairing of `f, g ∈ 𝓢(V, 𝕜)` through a
bounded operator `T` on `L²(μ)` is controlled by `‖T‖ * ‖f.toLp 2 μ‖ * ‖g.toLp 2 μ‖`. -/
theorem norm_toSchwartzBilinear_le (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (f g : 𝓢(V, 𝕜)) :
    ‖T.toSchwartzBilinear f g‖ ≤ ‖T‖ * ‖f.toLp 2 μ‖ * ‖g.toLp 2 μ‖ := by
  calc ‖T.toSchwartzBilinear f g‖
      = ‖(mul 𝕜 𝕜).lpPairing μ 2 2 (T (f.toLp 2 μ)) (g.toLp 2 μ)‖ := by
        simp only [toSchwartzBilinear, comp_apply, precomp_apply, SchwartzMap.toLpCLM_apply]
    _ ≤ ‖mul 𝕜 𝕜‖ * ‖T (f.toLp 2 μ)‖ * ‖g.toLp 2 μ‖ :=
        (mul 𝕜 𝕜).norm_lpPairing_apply_apply_le _ _
    _ ≤ 1 * (‖T‖ * ‖f.toLp 2 μ‖) * ‖g.toLp 2 μ‖ := by
        gcongr
        · exact opNorm_mul_le 𝕜 𝕜
        · exact T.le_opNorm _
    _ = ‖T‖ * ‖f.toLp 2 μ‖ * ‖g.toLp 2 μ‖ := by rw [one_mul]

end SchwartzBilinear

section SchwartzBilinearInj

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.HasTemperateGrowth]

/-- On a finite-dimensional real normed space with the Borel σ-algebra, the Schwartz bilinear form
`T.toSchwartzBilinear` uniquely determines the `L²(μ)`-bounded operator `T`. -/
theorem toSchwartzBilinear_injective :
    Function.Injective (toSchwartzBilinear (𝕜 := 𝕜) (V := V) (μ := μ)) := by
  intro T S h
  refine ext_schwartzMap_toLp ENNReal.ofNat_ne_top fun f ↦ Lp.ext ?_
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two)
    ((Lp.memLp _).locallyIntegrable one_le_two) fun ψ hψ hψc ↦ ?_
  have hψ₁ : HasCompactSupport (RCLike.ofRealCLM (K := 𝕜) ∘ ψ) := hψc.comp_left (map_zero _)
  have hψ₂ := (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp hψ
  simpa only [toSchwartzBilinear_apply, HasCompactSupport.toSchwartzMap_toFun, Function.comp_apply,
    RCLike.ofRealCLM_apply, RCLike.real_smul_eq_coe_mul, mul_comm] using
    congr($h f (hψ₁.toSchwartzMap hψ₂))

/-- Two `L²(μ)`-bounded operators on a finite-dimensional real normed space with the Borel
σ-algebra induce the same Schwartz bilinear form if and only if they are equal. -/
@[simp]
theorem toSchwartzBilinear_inj {T S : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ} :
    T.toSchwartzBilinear = S.toSchwartzBilinear ↔ T = S :=
  toSchwartzBilinear_injective.eq_iff

end SchwartzBilinearInj

end ContinuousLinearMap
