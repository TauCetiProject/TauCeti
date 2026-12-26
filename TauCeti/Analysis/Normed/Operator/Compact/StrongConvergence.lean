/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic

/-!
# Strong convergence after a compact operator

A uniformly norm-bounded family of operators converging strongly converges uniformly on every
compact set (`ContinuousLinearMap.tendstoUniformlyOn_of_isCompact`): the family is equicontinuous,
and Arzelà–Ascoli upgrades pointwise to uniform convergence on compact sets. On a Banach space no
bound has to be assumed for strong convergence along a countably generated filter, for instance of
a sequence (`ContinuousLinearMap.tendstoUniformlyOn_of_tendsto_pointwise`). For a strongly null
family an eventual bound suffices, and then the norms tend to zero uniformly on compact sets
(`ContinuousLinearMap.tendstoUniformlyOn_norm_apply_of_isCompact`). Consequently a
uniformly norm-bounded family converging strongly to zero converges in operator norm after
precomposition with a compact operator. More generally, if an eventually norm-bounded family `A i`
converges strongly to `A₀` and `K` is compact, then `A i ∘L K` converges to `A₀ ∘L K` in operator
norm (`ContinuousLinearMap.tendsto_comp_of_isCompactOperator`). This is the compact-set uniformity
principle used to control compact remainders in finite-section methods.

For a continuous monoid action, `IsCompactOperator.eventually_norm_smul_sub_lt` gives uniform
convergence to the identity on images of bounded balls, even when the action is nonlinear.
-/

public section

open Filter Metric Set Topology

namespace ContinuousLinearMap

variable {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Uniformly norm-bounded operators converging pointwise converge uniformly on every compact
set. No completeness assumption is needed. -/
theorem tendstoUniformlyOn_of_isCompact {l : Filter ι} {A : ι → F →L[𝕜] G} {A₀ : F →L[𝕜] G}
    {C : ℝ} (hA : ∀ i, ‖A i‖ ≤ C) (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {s : Set F} (hs : IsCompact s) :
    TendstoUniformlyOn (fun i ↦ ⇑(A i)) A₀ l s := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hequi : Equicontinuous (fun i (x : s) ↦ A i x) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ C.toNNReal
    intro i
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact ((A i).lipschitzWith.dist_le_mul (x : F) (y : F)).trans
      (mul_le_mul_of_nonneg_right ((hA i).trans (Real.le_coe_toNNReal C)) dist_nonneg)
  have hu := (hequi.tendsto_uniformFun_iff_pi l (fun x : s ↦ A₀ x)).mpr
    (tendsto_pi_nhds.mpr fun x ↦ hlim x)
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact UniformFun.tendsto_iff_tendstoUniformly.mp hu

/-- **Banach–Steinhaus on compact sets.** On a Banach space, continuous linear maps that converge
pointwise along a countably generated filter, for instance a sequence, converge uniformly on every
compact set. The limit `f` need not be assumed linear or continuous. -/
theorem tendstoUniformlyOn_of_tendsto_pointwise [CompleteSpace F] {l : Filter ι}
    [l.IsCountablyGenerated] {A : ι → F →L[𝕜] G} {f : F → G}
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (f x))) {s : Set F} (hs : IsCompact s) :
    TendstoUniformlyOn (fun i ↦ ⇑(A i)) f l s := by
  -- Along each sequence tending to `l` the Banach–Steinhaus theorem makes the limit a continuous
  -- linear map and gives a common norm bound.
  refine tendstoUniformlyOn_of_seq_tendstoUniformlyOn fun u hu ↦ ?_
  have hu' (x : F) : Tendsto (fun n ↦ A (u n) x) atTop (𝓝 (f x)) := (hlim x).comp hu
  obtain ⟨A₀, rfl⟩ : ∃ A₀ : F →L[𝕜] G, ⇑A₀ = f :=
    ⟨continuousLinearMapOfTendsto (fun n ↦ A (u n)) (tendsto_pi_nhds.2 hu'), rfl⟩
  obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto_pointwise hu'
  exact tendstoUniformlyOn_of_isCompact hC hu' hs

/-- Operators that are eventually norm-bounded and strongly null, `‖A i x‖ → 0` for every `x`,
are null uniformly on every compact set: `‖A i x‖ → 0` uniformly for `x` in the set. -/
theorem tendstoUniformlyOn_norm_apply_of_isCompact {l : Filter ι} {A : ι → F →L[𝕜] G} {C : ℝ}
    (hA : ∀ᶠ i in l, ‖A i‖ ≤ C) (hlim : ∀ x, Tendsto (fun i ↦ ‖A i x‖) l (𝓝 0))
    {s : Set F} (hs : IsCompact s) :
    TendstoUniformlyOn (fun i x ↦ ‖A i x‖) 0 l s := by
  classical
  -- Replace the operators by `0` where the bound fails, so that it holds for every index.
  set A' : ι → F →L[𝕜] G := fun i ↦ if ‖A i‖ ≤ C then A i else 0
  have hAA' : ∀ᶠ i in l, A' i = A i := hA.mono fun i hi ↦ by simp only [A', hi, ite_true]
  have hA' (i : ι) : ‖A' i‖ ≤ max C 0 := by
    by_cases hi : ‖A i‖ ≤ C
    · simpa only [A', hi, ite_true] using hi.trans (le_max_left C 0)
    · simp only [A', hi, ite_false, norm_zero, le_max_right]
  have hlim' (x : F) : Tendsto (fun i ↦ A' i x) l (𝓝 ((0 : F →L[𝕜] G) x)) := by
    rw [zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    refine (hlim x).congr' ?_
    filter_upwards [hAA'] with i hi
    rw [hi]
  have hu := uniformContinuous_norm.comp_tendstoUniformlyOn
    (tendstoUniformlyOn_of_isCompact hA' hlim' hs)
  refine (hu.congr ?_).congr_right fun x _ ↦ by simp
  filter_upwards [hAA'] with i hi x _
  simp only [Function.comp_apply, hi]

/-- Uniformly bounded, strongly null operators converge in norm after precomposition
with a compact operator. No completeness assumption is needed. -/
theorem tendsto_comp_zero_of_isCompactOperator {l : Filter ι} {A : ι → F →L[𝕜] G} {C : ℝ}
    (hA : ∀ i, ‖A i‖ ≤ C)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 0))
    (K : E →L[𝕜] F) (hK : IsCompactOperator K) :
    Tendsto (fun i ↦ A i ∘L K) l (𝓝 0) := by
  obtain ⟨s, hs, hKs⟩ := hK.image_closedBall_subset_compact (f := K.toLinearMap) 1
  have hunif := tendstoUniformlyOn_of_isCompact (A₀ := 0) hA hlim hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hcpos : 0 < ‖c‖ := lt_trans zero_lt_one hc
  have he := Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2 / ‖c‖)
    (div_pos (half_pos hε) hcpos)
  filter_upwards [he] with i hi
  rw [dist_zero_right, norm_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply opNorm_le_of_shell one_pos (le_of_lt (half_pos hε)) hc
  intro x hcx hx
  have hmem : K x ∈ s := hKs (mem_image_of_mem K (by
    simpa only [mem_closedBall, dist_zero_right] using hx.le))
  calc
    ‖(A i ∘L K) x‖ ≤ ε / 2 / ‖c‖ :=
      le_of_lt (by simpa using hi (K x) hmem)
    _ = (ε / 2) * (1 / ‖c‖) := by ring
    _ ≤ (ε / 2) * ‖x‖ := mul_le_mul_of_nonneg_left hcx (le_of_lt (half_pos hε))

/-- If the operators `A i` are eventually norm-bounded and converge strongly to `A₀`, and `K` is a
compact operator, then `A i ∘L K` converges to `A₀ ∘L K` in operator norm. No completeness
assumption is needed. -/
theorem tendsto_comp_of_isCompactOperator {l : Filter ι} {A : ι → F →L[𝕜] G} {A₀ : F →L[𝕜] G}
    {C : ℝ} (hA : ∀ᶠ i in l, ‖A i‖ ≤ C) (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {K : E →L[𝕜] F} (hK : IsCompactOperator K) :
    Tendsto (fun i ↦ A i ∘L K) l (𝓝 (A₀ ∘L K)) := by
  -- Restrict to the indices at which the bound holds.
  have hs : range ((↑) : {i | ‖A i‖ ≤ C} → ι) ∈ l := by rwa [Subtype.range_coe]
  rw [← tendsto_sub_nhds_zero_iff, ← tendsto_comap'_iff hs]
  simp only [Function.comp_def, ← sub_comp]
  refine tendsto_comp_zero_of_isCompactOperator (C := C + ‖A₀‖)
    (fun i ↦ (norm_sub_le _ _).trans (add_le_add_left i.property _)) (fun x ↦ ?_) K hK
  simpa using ((hlim x).comp tendsto_comap).sub_const (A₀ x)

end ContinuousLinearMap

/-- As `g` tends to the identity, a continuous monoid action moves points by less than `ε`
uniformly on the image of a closed ball under a compact semilinear map. -/
theorem IsCompactOperator.eventually_norm_smul_sub_lt
    {𝕜 𝕜' E F G : Type*} [NontriviallyNormedField 𝕜] [SeminormedRing 𝕜'] {σ : 𝕜 →+* 𝕜'}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [Module 𝕜' F] [ContinuousConstSMul 𝕜' F]
    [Monoid G] [TopologicalSpace G] [MulAction G F] [ContinuousSMul G F]
    {K : E →ₛₗ[σ] F} (hK : IsCompactOperator K) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : G in 𝓝 1, ∀ x : E, ‖x‖ ≤ R → ‖g • K x - K x‖ < ε := by
  obtain ⟨s, hs, hKs⟩ := hK.image_closedBall_subset_compact R
  have hnear : ∀ᶠ g : G in 𝓝 1, ∀ y ∈ s, ‖g • y - y‖ < ε := by
    refine hs.eventually_forall_of_forall_eventually fun y _ ↦ ?_
    have hcont : Continuous fun u : G × F ↦ ‖u.1 • u.2 - u.2‖ := by fun_prop
    exact (hcont.tendsto (1, y)).eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hnear] with g hg x hx
  exact hg (K x) (hKs (mem_image_of_mem K (by simpa using hx)))
