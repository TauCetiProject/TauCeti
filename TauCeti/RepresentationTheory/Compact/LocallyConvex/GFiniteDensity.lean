/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.MeasureTheory.Integral.LocallyConvex.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity

/-!
# Density of the `G`-finite vectors in a locally convex representation of a compact group

Let `π` be a representation of a compact group `G` on a complete Hausdorff locally convex space
`E` over `ℝ` or `ℂ`, with continuous orbits `g ↦ π g v`. This file proves that the `G`-finite
vectors, those whose orbit spans a finite-dimensional subspace, are dense in `E`
(`ContRepresentation.dense_gFiniteSubmodule_of_locallyConvexSpace`). This applies for instance to
the Fréchet space of smooth vectors of a Banach representation of a compact Lie group; the Banach
theorem `ContRepresentation.dense_gFiniteSubmodule` is the special case of a Banach space.

The proof smooths a vector against continuous functions on `G`, using the integral
`ContinuousMap.compactIntegral` of continuous maps into a complete locally convex space and
continuous seminorms in place of a norm. For `a ∈ C(G, 𝕜)` and `v ∈ E` put

`T_a v = ∫ g, a g • π g⁻¹ v`,

against normalized Haar measure. Right invariance of Haar measure gives
`π h (T_a v) = T_{a(· h)} v`, so `T_a v` is `G`-finite when `a` is a representative function, whose
right translates span a finite-dimensional space. A locally convex space is polynormable, so every
neighbourhood of `v` contains a translate `v + {x | p x < 1}` of the unit ball of a continuous
seminorm `p` (`PolynormableSpace.hasBasis_zero_ball`). For a continuous seminorm,
`p (∫ f) ≤ ∫ g, p (f g)`, so:

* if `u` is a mollifying kernel supported where `p (π g⁻¹ v - v) < 1 / 2`, then
  `p (T_u v - v) ≤ 1 / 2`, since `u` is a probability density;
* if `M` bounds `p (π g⁻¹ v)` on the compact group, then `p (T_a v - T_u v) ≤ ‖a - u‖ M`, and
  representative functions are uniformly dense in `C(G, 𝕜)`.

Only continuity of each orbit is used. Neither joint continuity of `(g, v) ↦ π g v` nor any bound on
the operators `π g` enters.

## Main statements

* `ContRepresentation.exists_isGFinite_compactIntegral_mem`: every neighbourhood of `v` contains a
  `G`-finite vector of the form `∫ g, a g • π g⁻¹ v` with `a ∈ C(G, 𝕜)`.
* `ContRepresentation.dense_gFiniteSubmodule_of_locallyConvexSpace`: the `G`-finite vectors of a
  representation of a compact group with continuous orbits on a complete Hausdorff locally convex
  space are dense.
* `ContRepresentation.continuousLinearMap_ext_of_isGFinite_of_locallyConvexSpace`: two continuous
  linear maps out of such a representation that agree on the `G`-finite vectors are equal.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), §4.1, pp. 20–22.
* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan–Gross–Prasad conjecture for
  unitary groups: the endoscopic case*, Publ. Math. IHÉS 135 (2022), Appendix A.
-/

public section

open MeasureTheory Filter Topology TauCeti
open scoped ComplexOrder

namespace ContRepresentation

variable {𝕜 G E : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]

section Smoothing

variable [ContinuousSMul ℝ E] [MeasurableSpace G] [BorelSpace G] (π : ContRepresentation 𝕜 G E)
  (hπ : ∀ v, Continuous fun g ↦ π g v)

/-- The continuous map `g ↦ a g • π g⁻¹ v` whose integral smooths `v` against `a`. -/
private noncomputable def weightedOrbit (a : C(G, 𝕜)) (v : E) : C(G, E) :=
  ⟨fun g ↦ a g • π g⁻¹ v, a.continuous.smul ((hπ v).comp continuous_inv)⟩

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
private theorem weightedOrbit_apply (a : C(G, 𝕜)) (v : E) (g : G) :
    weightedOrbit π hπ a v g = a g • π g⁻¹ v :=
  (rfl)

variable [CompleteSpace E] [T2Space E]

/-- Smoothing a vector against continuous functions: `a ↦ ∫ g, a g • π g⁻¹ v`. -/
private noncomputable def smoothing (v : E) : C(G, 𝕜) →ₗ[𝕜] E where
  toFun a := (weightedOrbit π hπ a v).compactIntegral (haarProb G)
  map_add' a b := by
    rw [← ContinuousMap.compactIntegral_add]
    congr 1
    ext g
    simp only [weightedOrbit_apply, add_apply, add_smul]
  map_smul' c a := by
    rw [RingHom.id_apply, ← ContinuousMap.compactIntegral_smul]
    congr 1
    ext g
    simp only [weightedOrbit_apply, smul_apply, smul_eq_mul, mul_smul]

private theorem smoothing_apply (v : E) (a : C(G, 𝕜)) :
    smoothing π hπ v a = (weightedOrbit π hπ a v).compactIntegral (haarProb G) :=
  (rfl)

/-- Translating a smoothed vector translates the smoothing function on the right. -/
private theorem apply_smoothing (v : E) (a : C(G, 𝕜)) (h : G) :
    π h (smoothing π hπ v a) = smoothing π hπ v (a.comp (ContinuousMap.mulRight h)) := by
  rw [smoothing_apply, smoothing_apply, ← (π h).compactIntegral_comp_comm]
  conv_rhs => rw [← ContinuousMap.compactIntegral_comp_mulRight _ h⁻¹]
  congr 1
  ext g
  simp [weightedOrbit_apply, map_mul]

/-- Smoothing against a representative function produces a `G`-finite vector. -/
private theorem isGFinite_smoothing (v : E) {a : C(G, 𝕜)}
    (ha : a ∈ representativeSubmodule 𝕜 G) :
    π.toRepresentation.IsGFinite (smoothing π hπ v a) := by
  have := finiteDimensional_span_range_comp_mulRight ha
  exact Representation.IsGFinite.of_apply_eq (smoothing π hπ v) (apply_smoothing π hπ v a)

/-- If a continuous seminorm is bounded by `M` along the orbit of `v`, smoothing `v` against `a`
gives a vector of seminorm at most `‖a‖ * M`. -/
private theorem seminorm_smoothing_le (p : Seminorm 𝕜 E) (hp : Continuous p) (v : E) {M : ℝ}
    (hM : ∀ g, p (π g⁻¹ v) ≤ M) (a : C(G, 𝕜)) : p (smoothing π hπ v a) ≤ ‖a‖ * M := by
  refine ((p.restrictScalars ℝ).apply_compactIntegral_le hp _).trans ?_
  calc ∫ g, (p.restrictScalars ℝ) (weightedOrbit π hπ a v g) ∂haarProb G
      ≤ ∫ _g, ‖a‖ * M ∂haarProb G := by
        refine integral_mono (integrable_continuousMap G
          ⟨_, hp.comp (weightedOrbit π hπ a v).continuous⟩) (integrable_const _) fun g ↦ ?_
        simp only [Seminorm.coe_restrictScalars, weightedOrbit_apply, map_smul_eq_mul]
        exact mul_le_mul (a.norm_coe_le_norm g) (hM g) (apply_nonneg p _) (norm_nonneg _)
    _ = ‖a‖ * M := by simp

/-- Smoothing against a mollifying kernel supported where the orbit stays `δ`-close to `v` in a
continuous seminorm moves `v` by at most `δ` in that seminorm. -/
private theorem seminorm_smoothing_sub_le (p : Seminorm 𝕜 E) (hp : Continuous p) (v : E)
    {U : Set G} {u : C(G, 𝕜)} (hu : IsMollifier U u) {δ : ℝ} (hU : ∀ g ∈ U, p (π g⁻¹ v - v) ≤ δ) :
    p (smoothing π hπ v u - v) ≤ δ := by
  have hcont : Continuous fun g ↦ π g⁻¹ v - v := ((hπ v).comp continuous_inv).sub continuous_const
  have hsub : smoothing π hπ v u - v = (⟨fun g ↦ u g • (π g⁻¹ v - v),
      u.continuous.smul hcont⟩ : C(G, E)).compactIntegral (haarProb G) := by
    have hv : (∫ g, u g ∂haarProb G) • v = v := by rw [hu.integral_eq_one, one_smul]
    rw [smoothing_apply]
    conv_lhs => arg 2; rw [← hv]
    rw [← ContinuousMap.compactIntegral_smul_const, ← ContinuousMap.compactIntegral_sub]
    congr 1
    ext g
    simp [weightedOrbit_apply, smul_sub]
  rw [hsub]
  refine ((p.restrictScalars ℝ).apply_compactIntegral_le hp _).trans ?_
  calc ∫ g, (p.restrictScalars ℝ) (u g • (π g⁻¹ v - v)) ∂haarProb G
      ≤ ∫ g, ‖u g‖ * δ ∂haarProb G := by
        refine integral_mono (integrable_continuousMap G
          ⟨_, hp.comp (u.continuous.smul hcont)⟩)
          (integrable_continuousMap G ⟨fun g ↦ ‖u g‖ * δ, by fun_prop⟩) fun g ↦ ?_
        simp only [Seminorm.coe_restrictScalars, map_smul_eq_mul]
        by_cases hg : g ∈ U
        · exact mul_le_mul_of_nonneg_left (hU g hg) (norm_nonneg _)
        · simp [hu.eq_zero_of_notMem g hg]
    _ = δ := by rw [integral_mul_const, hu.integral_norm_eq_one, one_mul]

include hπ in
/-- Every vector `v` is within `1`, in a given continuous seminorm, of a `G`-finite vector obtained
by smoothing it: take a representative function uniformly close to a mollifying kernel. -/
private theorem exists_isGFinite_smoothing_seminorm_sub_lt_one (p : Seminorm 𝕜 E)
    (hp : Continuous p) (v : E) :
    ∃ a : C(G, 𝕜), π.toRepresentation.IsGFinite (smoothing π hπ v a) ∧
      p (smoothing π hπ v a - v) < 1 := by
  -- A bound `M` for the seminorm along the orbit of `v`.
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hp.comp ((hπ v).comp continuous_inv)).continuousOn
  set M := p (π g₀⁻¹ v)
  -- A mollifying kernel supported where the orbit of `v` stays `1 / 2`-close to `v`.
  have hU : {g : G | p (π g⁻¹ v - v) < 1 / 2} ∈ 𝓝 (1 : G) :=
    (isOpen_lt (hp.comp (((hπ v).comp continuous_inv).sub continuous_const)) continuous_const)
      |>.mem_nhds (by simp)
  obtain ⟨u, hu⟩ := exists_isMollifier 𝕜 hU
  -- A representative function uniformly close to the kernel.
  obtain ⟨a, ha, hau⟩ := Metric.mem_closure_iff.1 (dense_representativeSubmodule 𝕜 G u)
    (1 / 2 / (M + 1)) (by positivity)
  refine ⟨a, isGFinite_smoothing π hπ v ha, ?_⟩
  have hdiff : p (smoothing π hπ v a - smoothing π hπ v u) < 1 / 2 := by
    rw [← map_sub]
    calc p (smoothing π hπ v (a - u))
        ≤ ‖a - u‖ * M := seminorm_smoothing_le π hπ p hp v (fun g ↦ hg₀ (Set.mem_univ g)) _
      _ ≤ ‖a - u‖ * (M + 1) := by gcongr; linarith
      _ < 1 / 2 / (M + 1) * (M + 1) := by
          gcongr
          rwa [← dist_eq_norm, dist_comm]
      _ = 1 / 2 := div_mul_cancel₀ _ (by positivity)
  calc p (smoothing π hπ v a - v)
      ≤ p (smoothing π hπ v a - smoothing π hπ v u) + p (smoothing π hπ v u - v) := by
        simpa using map_add_le_add p (smoothing π hπ v a - smoothing π hπ v u)
          (smoothing π hπ v u - v)
    _ < 1 / 2 + 1 / 2 :=
        add_lt_add_of_lt_of_le hdiff (seminorm_smoothing_sub_le π hπ p hp v hu fun _ hg ↦ hg.le)
    _ = 1 := by norm_num

/-- **`G`-finite averages of a vector.** Let `π` be a representation of a compact group with
continuous orbits on a complete Hausdorff locally convex space. Every neighbourhood of a vector `v`
contains a `G`-finite vector of the form `∫ g, a g • π g⁻¹ v`, where `a` is a continuous function on
`G` and the integral is against normalized Haar measure.

This refines `ContRepresentation.dense_gFiniteSubmodule_of_locallyConvexSpace`: properties of `v`
that pass to averages over its orbit hold for some `G`-finite vectors near `v`. -/
theorem exists_isGFinite_compactIntegral_mem (v : E) {s : Set E} (hs : s ∈ 𝓝 v) :
    ∃ a : C(G, 𝕜),
      π.toRepresentation.IsGFinite ((⟨fun g ↦ a g • π g⁻¹ v,
        a.continuous.smul ((hπ v).comp continuous_inv)⟩ : C(G, E)).compactIntegral (haarProb G)) ∧
      (⟨fun g ↦ a g • π g⁻¹ v,
        a.continuous.smul ((hπ v).comp continuous_inv)⟩ : C(G, E)).compactIntegral (haarProb G) ∈
          s := by
  have _ : LocallyConvexSpace 𝕜 E := locallyConvexSpace_RCLike_iff.2 ‹_›
  have hT : (v + ·) ⁻¹' s ∈ 𝓝 (0 : E) := (continuous_const_add v).tendsto' 0 v (add_zero v) hs
  obtain ⟨p, hp, hps⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.1 hT
  obtain ⟨a, ha, hav⟩ := exists_isGFinite_smoothing_seminorm_sub_lt_one π hπ p hp v
  have h := hps ((Seminorm.mem_ball_zero _).2 hav)
  rw [Set.mem_preimage, add_sub_cancel] at h
  have horbit : weightedOrbit π hπ a v =
      ⟨fun g ↦ a g • π g⁻¹ v, a.continuous.smul ((hπ v).comp continuous_inv)⟩ := by
    ext g
    simp only [weightedOrbit_apply, ContinuousMap.coe_mk]
  rw [smoothing_apply, horbit] at ha h
  exact ⟨a, ha, h⟩

end Smoothing

/-- **The `G`-finite vectors are dense**, for a representation `π` of a compact group with
continuous orbits on a complete Hausdorff locally convex space: the vectors whose orbit spans a
finite-dimensional subspace are dense.

Only continuity of each orbit `g ↦ π g v` is assumed, not joint continuity of the action. -/
theorem dense_gFiniteSubmodule_of_locallyConvexSpace [CompleteSpace E] [T2Space E]
    (π : ContRepresentation 𝕜 G E) (hπ : ∀ v, Continuous fun g ↦ π g v) :
    Dense (π.toRepresentation.gFiniteSubmodule : Set E) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine fun v ↦ mem_closure_iff_nhds.2 fun t ht ↦ ?_
  obtain ⟨a, ha, hat⟩ := exists_isGFinite_compactIntegral_mem π hπ v ht
  exact ⟨_, hat, (Representation.mem_gFiniteSubmodule _).2 ha⟩

/-- Two continuous linear maps out of a representation of a compact group with continuous orbits
on a complete Hausdorff locally convex space that agree on the `G`-finite vectors are equal, since
those vectors are dense. -/
theorem continuousLinearMap_ext_of_isGFinite_of_locallyConvexSpace [CompleteSpace E] [T2Space E]
    (π : ContRepresentation 𝕜 G E) (hπ : ∀ v, Continuous fun g ↦ π g v) {F : Type*}
    [TopologicalSpace F] [T2Space F] [AddCommMonoid F] [Module 𝕜 F] {T T' : E →L[𝕜] F}
    (h : ∀ v, π.toRepresentation.IsGFinite v → T v = T' v) : T = T' :=
  ContinuousLinearMap.coeFn_injective <| T.continuous.ext_on
    (dense_gFiniteSubmodule_of_locallyConvexSpace π hπ) T'.continuous
    fun v hv ↦ h v ((Representation.mem_gFiniteSubmodule _).1 hv)

end ContRepresentation
