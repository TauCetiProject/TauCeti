/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.L2
import TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm

/-!
# Sobolev domains of the powers of a positive elliptic operator on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `P` an elliptic classical pseudodifferential operator of order `m ≥ 0` whose
realization `A` in `L²(M, μ)`, with domain the Sobolev space `H^m(M)`
(`TauCeti.chartSobolevRealization`), is self-adjoint with compact resolvent, as it is when
`n ≠ 0`, `m > 0` and `P` is formally self-adjoint
(`TauCeti.IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization`,
`TauCeti.IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization`). This file locates the
spectral powers of `A` on the Sobolev scale.

* **Elliptic regularity in `L²`.** For `y` in the domain of `A` and `t ≥ 0`, `A y ∈ H^t(M)`
  exactly when `y ∈ H^{t + m}(M)`
  (`TauCeti.IsClassicalElliptic.chartSobolevRealization_apply_mem_range_iff`). The Green operator
  `G` of `A` (`LinearPMap.greenOperator`), which inverts `A` on the orthogonal complement of its
  kernel, therefore gains exactly `m` orders: `G f ∈ H^{t + m}(M)` if and only if `f ∈ H^t(M)`,
  and `G ^ k` gains exactly `k m` orders
  (`TauCeti.IsClassicalElliptic.greenOperator_pow_chartSobolevRealization_mem_range_iff`). Since
  `A` vanishes on its kernel, the kernel lies in every `H^t(M)`, so no hypothesis on it is needed
  here.
* **Integer powers.** If moreover `A` is strictly positive, `0 ≤ re ⟪A u, u⟫` on its domain and
  `ker A = 0`, then `G = A⁻¹` and the range of `G ^ k = A^{-k}` is exactly `H^{k m}(M)`
  (`TauCeti.IsClassicalElliptic.range_greenOperator_pow_chartSobolevRealization`). So the
  domain of the spectral power `A ^ k` (`LinearPMap.posPow`) is `H^{k m}(M)` for every natural
  number `k` (`TauCeti.IsClassicalElliptic.domain_posPow_natCast_chartSobolevRealization`).
* **Real powers.** For real `s ≥ 0`, the domain of `A ^ s` is contained in `H^{j m}(M)` for
  natural `j ≤ s` and contains `H^{k m}(M)` for natural `k ≥ s`
  (`TauCeti.IsClassicalElliptic.domain_posPow_chartSobolevRealization_subset_range` and
  `TauCeti.IsClassicalElliptic.range_chartSobolevToLp_subset_domain_posPow_chartSobolevRealization`
  ).
* **Smooth functions.** If `m > 0`, every power `A^{-s}` and `A^s`, `s ≥ 0`, maps smooth
  functions to smooth functions, and smooth functions lie in the domain of every `A^s`
  (`TauCeti.IsClassicalElliptic.exists_negPow_chartSobolevRealization_toLp_eq`,
  `TauCeti.IsClassicalElliptic.toLp_mem_domain_posPow_chartSobolevRealization`,
  `TauCeti.IsClassicalElliptic.exists_posPow_chartSobolevRealization_toLp_eq`): a smooth function
  lies in every `H^{k m}(M)`, so it is `A^{-k} g` for some `g ∈ L²(M, μ)`, and the powers of `A`
  commute.

For instance, on the circle `L = 1 - ∂²` has domain `H²`, and `L ^ k` has domain `H^{2 k}` for
every natural number `k`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (the realization of an elliptic operator on a compact manifold), and Chapter II,
  §10 (powers of a positive elliptic operator).
-/

public section

noncomputable section

open MeasureTheory Set OpenPartialHomeomorph
open scoped ENNReal NNReal ContDiff Manifold Distributions BesselPotentialSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {ι : Type*} [Fintype ι]
  {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}

/-- Equal Sobolev orders have equal images in `L²(M, μ)`. -/
private theorem range_chartSobolevToLp_congr {s s' : ℝ} (h : s = s') (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    range (chartSobolevToLp μ hc ψ hμ hψ hs) = range (chartSobolevToLp μ hc ψ hμ hψ hs') := by
  subst h
  rfl

/-! ### Elliptic regularity in `L²` -/

omit [MeasurableSpace M] [BorelSpace M] in
include hψ in
/-- Elliptic regularity on the Sobolev scale
(`TauCeti.IsClassicalElliptic.exists_chartSobolevInclusion_eq`), with the orders `s - m` and
`T - m` written as `r` and `t`. -/
private theorem IsClassicalElliptic.exists_chartSobolevInclusion_eq_of_add_eq
    (hPe : IsClassicalElliptic m P) {r s t T : ℝ} (hrs : r + m = s) (htT : t + m = T)
    (hrt : r ≤ t) {x : chartSobolevSpace hc ψ s} {z : chartSobolevSpace hc ψ t}
    (hxz : chartSobolevExtension hc ψ hc ψ P s r x = chartSobolevInclusion hc ψ hrt z) :
    ∃ x' : chartSobolevSpace hc ψ T, chartSobolevInclusion hc ψ (by linarith) x' = x := by
  obtain rfl : r = s - m := by linarith
  obtain rfl : t = T - m := by linarith
  exact hPe.exists_chartSobolevInclusion_eq
    (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)) hψ hψ _ hxz

/-- **Elliptic regularity in `L²`.** On a compact manifold, let `P` be an elliptic classical
pseudodifferential operator of order `m ≥ 0`, with realization `A` in `L²(M, μ)` of domain
`H^m(M)`. For `y` in the domain of `A` and `t ≥ 0`, `A y ∈ H^t(M)` if and only if
`y ∈ H^{t + m}(M)`. -/
theorem IsClassicalElliptic.chartSobolevRealization_apply_mem_range_iff
    (hPe : IsClassicalElliptic m P) (hm : 0 ≤ m) {t : ℝ} (ht : 0 ≤ t)
    (y : (chartSobolevRealization hμ hc ψ hψ P hm).domain) :
    chartSobolevRealization hμ hc ψ hψ P hm y ∈ range (chartSobolevToLp μ hc ψ hμ hψ ht) ↔
      (y : Lp ℂ 2 μ) ∈ range (chartSobolevToLp μ hc ψ hμ hψ (add_nonneg ht hm)) := by
  obtain ⟨x, hx⟩ := (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ P hm).1 y.property
  rw [chartSobolevRealization_apply hμ hc ψ hψ P hm hx]
  constructor
  · -- If `P x ∈ H^t(M)`, then `x ∈ H^{t + m}(M)`.
    rintro ⟨z, hz⟩
    rw [chartSobolevToLp_apply] at hz
    obtain ⟨x', rfl⟩ := hPe.exists_chartSobolevInclusion_eq_of_add_eq hc ψ hψ (zero_add m) rfl ht
      ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).injective hz).symm
    exact ⟨x', by rw [← hx, chartSobolevToLp_chartSobolevInclusion]⟩
  · -- If `x ∈ H^{t + m}(M)`, then `P x ∈ H^t(M)`.
    rintro ⟨x', hx'⟩
    have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
    have hxx' : chartSobolevInclusion hc ψ (le_add_of_nonneg_left ht : m ≤ t + m) x' = x :=
      chartSobolevToLp_injective hc ψ hμ hψ hm (by rw [chartSobolevToLp_chartSobolevInclusion,
        hx', hx])
    refine ⟨chartSobolevExtension hc ψ hc ψ P (t + m) t x', ?_⟩
    rw [chartSobolevToLp_apply, ← hxx']
    congr 1
    exact (DFunLike.congr_fun
      (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem hP hψ
        (le_add_of_nonneg_left ht) ht (by simp) (by simp)) x').symm

/-- The kernel of the realization of an elliptic operator lies in every `H^t(M)`. -/
private theorem IsClassicalElliptic.ker_chartSobolevRealization_subset
    (hPe : IsClassicalElliptic m P) (hm : 0 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).ker : Set (Lp ℂ 2 μ)) ⊆
      range (chartSobolevToLp μ hc ψ hμ hψ ht) := by
  intro f hf
  obtain ⟨y, rfl, hy⟩ := LinearPMap.mem_ker_iff.1 hf
  -- `A y = 0` lies in `H^t(M)`, so `y ∈ H^{t + m}(M) ⊆ H^t(M)`.
  refine range_chartSobolevToLp_subset hc ψ hμ hψ ht (le_add_of_nonneg_right hm) ?_
  exact (hPe.chartSobolevRealization_apply_mem_range_iff hμ hc ψ hψ hm ht y).1
    ⟨0, by rw [hy, map_zero]⟩

/-! ### The Green operator -/

section Green

variable {hμ hc ψ hψ}
variable (hm : 0 ≤ m) (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent)

/-- **The Green operator gains `m` orders.** On a compact manifold, let `P` be an elliptic
classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(M, μ)` is
self-adjoint with compact resolvent, and let `G` be its Green operator. For `f ∈ L²(M, μ)` and
`t ≥ 0`, `G f ∈ H^{t + m}(M)` if and only if `f ∈ H^t(M)`. -/
theorem IsClassicalElliptic.greenOperator_chartSobolevRealization_mem_range_iff
    (hPe : IsClassicalElliptic m P) {t : ℝ} (ht : 0 ≤ t) (f : Lp ℂ 2 μ) :
    (chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h f ∈
        range (chartSobolevToLp μ hc ψ hμ hψ (add_nonneg ht hm)) ↔
      f ∈ range (chartSobolevToLp μ hc ψ hμ hψ ht) := by
  have := h.hasOrthogonalProjection_ker
  set A := chartSobolevRealization hμ hc ψ hψ P hm
  -- `A (G f) = f - Π f`, where the projection `Π f` onto the kernel of `A` is smooth.
  rw [← hPe.chartSobolevRealization_apply_mem_range_iff hμ hc ψ hψ hm ht
      ⟨_, A.greenOperator_mem_domain hA h f⟩, LinearPMap.apply_greenOperator]
  obtain ⟨w, hw⟩ := hPe.ker_chartSobolevRealization_subset hμ hc ψ hψ hm ht
    (A.ker.starProjection_apply_mem f)
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z + w, by rw [map_add, hz, hw, sub_add_cancel]⟩
  · rintro ⟨z, hz⟩
    exact ⟨z - w, by rw [map_sub, hz, hw]⟩

/-- **The powers of the Green operator.** On a compact manifold, let `P` be an elliptic classical
pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(M, μ)` is self-adjoint
with compact resolvent, and let `G` be its Green operator. For `f ∈ L²(M, μ)`, `t ≥ 0` and every
natural number `k`, `G ^ k f ∈ H^{t + k m}(M)` if and only if `f ∈ H^t(M)`. -/
theorem IsClassicalElliptic.greenOperator_pow_chartSobolevRealization_mem_range_iff
    (hPe : IsClassicalElliptic m P) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (f : Lp ℂ 2 μ) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h ^ k) f ∈
        range (chartSobolevToLp μ hc ψ hμ hψ
          (add_nonneg ht (mul_nonneg k.cast_nonneg hm))) ↔
      f ∈ range (chartSobolevToLp μ hc ψ hμ hψ ht) := by
  induction k generalizing t f with
  | zero =>
    rw [pow_zero, one_apply_eq_self,
      range_chartSobolevToLp_congr hμ hc ψ hψ (show t + ((0 : ℕ) : ℝ) * m = t by simp) _ ht]
  | succ k ih =>
    -- `G ^ (k + 1) f = G ^ k (G f)`, and `t + (k + 1) m = (t + m) + k m`.
    rw [pow_succ, mul_apply_eq_comp,
      range_chartSobolevToLp_congr hμ hc ψ hψ
        (show t + ((k + 1 : ℕ) : ℝ) * m = t + m + k * m by push_cast; ring) _
        (add_nonneg (add_nonneg ht hm) (mul_nonneg k.cast_nonneg hm)),
      ih (add_nonneg ht hm), hPe.greenOperator_chartSobolevRealization_mem_range_iff hm hA h ht]

variable (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
include hker

/-- **The range of `A^{-k}` is `H^{k m}(M)`.** On a compact manifold, let `P` be an elliptic
classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(M, μ)` is
self-adjoint with compact resolvent and injective, and let `G = A⁻¹` be its Green operator. For
every natural number `k`, the range of `G ^ k` is `H^{k m}(M)`. -/
theorem IsClassicalElliptic.range_greenOperator_pow_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) (k : ℕ) :
    range ((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h ^ k) =
      range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm)) := by
  set A := chartSobolevRealization hμ hc ψ hψ P hm
  refine Subset.antisymm ?_ ?_
  · -- Every `f ∈ L²(M, μ)` lies in `H⁰(M)`, so `G ^ k f ∈ H^{k m}(M)`.
    rintro _ ⟨f, rfl⟩
    rw [range_chartSobolevToLp_congr hμ hc ψ hψ (zero_add _).symm _
      (add_nonneg le_rfl (mul_nonneg k.cast_nonneg hm)),
      hPe.greenOperator_pow_chartSobolevRealization_mem_range_iff hm hA h k le_rfl]
    exact ⟨(chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm f, by simp⟩
  · induction k with
    | zero => exact fun f _ ↦ ⟨f, by simp⟩
    | succ k ih =>
      -- An element `v` of `H^{(k + 1) m}(M)` lies in the domain `H^m(M)` of `A`, with
      -- `A v ∈ H^{k m}(M)`, so `A v = G ^ k g` and `v = G (A v) = G ^ (k + 1) g`.
      rintro _ ⟨x, rfl⟩
      have hkm : (0 : ℝ) ≤ k * m := mul_nonneg k.cast_nonneg hm
      have hv : chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg (k + 1 : ℕ).cast_nonneg hm) x ∈
          range (chartSobolevToLp μ hc ψ hμ hψ (add_nonneg hkm hm)) := by
        rw [range_chartSobolevToLp_congr hμ hc ψ hψ (by push_cast; ring) _
          (mul_nonneg (k + 1 : ℕ).cast_nonneg hm)]
        exact mem_range_self x
      have hvA : chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg (k + 1 : ℕ).cast_nonneg hm) x ∈
          A.domain :=
        (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ P hm).2
          (range_chartSobolevToLp_subset hc ψ hμ hψ hm (le_add_of_nonneg_left hkm) hv)
      obtain ⟨g, hg⟩ := ih ((hPe.chartSobolevRealization_apply_mem_range_iff hμ hc ψ hψ hm hkm
        ⟨_, hvA⟩).2 hv)
      refine ⟨g, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hg,
        LinearPMap.greenOperator_apply_apply_of_ker_eq_bot hA h hker]

variable (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm).domain,
  0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ hc ψ hψ P hm u) (u : Lp ℂ 2 μ)))
include hpos

/-- **The domain of `A ^ k` is `H^{k m}(M)`.** On a compact manifold, let `P` be an elliptic
classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(M, μ)` is
self-adjoint with compact resolvent and strictly positive: `0 ≤ re ⟪A u, u⟫` on its domain and
`ker A = 0`. For every natural number `k`, the domain of the spectral power `A ^ k` is
`H^{k m}(M)`. -/
theorem IsClassicalElliptic.domain_posPow_natCast_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) (k : ℕ) :
    (((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k).domain : Set (Lp ℂ 2 μ)) =
      range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm)) := by
  rw [LinearPMap.posPow_domain, LinearPMap.negPow_natCast hpos, LinearMap.coe_range,
    ContinuousLinearMap.coe_coe, hPe.range_greenOperator_pow_chartSobolevRealization hm hA h hker k]

/-- **Upper bound for the domains of real powers.** Under the hypotheses of
`TauCeti.IsClassicalElliptic.domain_posPow_natCast_chartSobolevRealization`, for real `s ≥ 0` and
a natural number `k ≤ s`, the domain of `A ^ s` is contained in `H^{k m}(M)`. -/
theorem IsClassicalElliptic.domain_posPow_chartSobolevRealization_subset_range
    (hPe : IsClassicalElliptic m P) {s : ℝ≥0} {k : ℕ} (hks : k ≤ s) :
    (((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain : Set (Lp ℂ 2 μ)) ⊆
      range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm)) := by
  rw [← hPe.domain_posPow_natCast_chartSobolevRealization hm hA h hker hpos k]
  exact LinearPMap.posPow_domain_antitone hpos hks

/-- **Lower bound for the domains of real powers.** Under the hypotheses of
`TauCeti.IsClassicalElliptic.domain_posPow_natCast_chartSobolevRealization`, for real `s ≥ 0` and
a natural number `k ≥ s`, the domain of `A ^ s` contains `H^{k m}(M)`. -/
theorem IsClassicalElliptic.range_chartSobolevToLp_subset_domain_posPow_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) {s : ℝ≥0} {k : ℕ} (hsk : s ≤ k) :
    range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm)) ⊆
      (((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain : Set (Lp ℂ 2 μ)) := by
  rw [← hPe.domain_posPow_natCast_chartSobolevRealization hm hA h hker hpos k]
  exact LinearPMap.posPow_domain_antitone hpos hsk

/-- A smooth function is `A^{-k} g` for some `g ∈ L²(M, μ)`, for every natural number `k`. -/
private theorem IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_toLp
    (hPe : IsClassicalElliptic m P) (k : ℕ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ g, (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h k g =
      ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ)) := by
  rw [LinearPMap.negPow_natCast hpos, ← mem_range,
    hPe.range_greenOperator_pow_chartSobolevRealization hm hA h hker k]
  exact ⟨toChartSobolevSpace hc ψ _ u, chartSobolevToLp_toChartSobolevSpace ..⟩

/-- An element of the range of `A^{-r}` is smooth if, for every `t ≥ 0`, there is a natural number
`k ≤ r` with `t ≤ k m`. -/
private theorem IsClassicalElliptic.exists_toLp_eq_negPow_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) {r : ℝ → ℝ≥0}
    (hr : ∀ t, ∃ k : ℕ, (k : ℝ≥0) ≤ r t ∧ t ≤ k * m) {g : ℝ → Lp ℂ 2 μ} {f : Lp ℂ 2 μ}
    (hf : ∀ t, (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h (r t) (g t) = f) :
    ∃ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContinuousMap.toLp 2 μ ℂ (v : C(M, ℂ)) = f := by
  refine (exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp hc ψ hμ hψ f).2 fun t ht ↦ ?_
  obtain ⟨k, hkr, htk⟩ := hr t
  refine range_chartSobolevToLp_subset hc ψ hμ hψ ht htk ?_
  exact hPe.domain_posPow_chartSobolevRealization_subset_range hm hA h hker hpos hkr
    (hf t ▸ LinearPMap.negPow_mem_posPow_domain _ _)

end Green

/-! ### Smooth functions -/

section Smooth

variable {hμ hc ψ hψ}
variable (hm : 0 < m) (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm.le))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent)
  (hker : (chartSobolevRealization hμ hc ψ hψ P hm.le).ker = ⊥)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm.le).domain,
    0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ hc ψ hψ P hm.le u) (u : Lp ℂ 2 μ)))
include hker hpos

/-- **The negative powers preserve smoothness.** On a compact manifold, let `P` be an elliptic
classical pseudodifferential operator of order `m > 0` whose realization `A` in `L²(M, μ)` is
self-adjoint with compact resolvent and strictly positive. For every real `s ≥ 0` and every
smooth function `u`, `A^{-s} u` is the class of a smooth function. -/
theorem IsClassicalElliptic.exists_negPow_chartSobolevRealization_toLp_eq
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContinuousMap.toLp 2 μ ℂ (v : C(M, ℂ)) =
        (chartSobolevRealization hμ hc ψ hψ P hm.le).negPow hA h s
          (ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ))) := by
  -- For `t ≤ k m`, write `u = A^{-k} g`; then `A^{-s} u = A^{-(s + k)} g` with `k ≤ s + k`.
  choose k hk using fun t : ℝ ↦ exists_nat_ge (t / m)
  choose g hg using fun t ↦
    hPe.exists_negPow_chartSobolevRealization_eq_toLp hm.le hA h hker hpos (k t) u
  refine hPe.exists_toLp_eq_negPow_chartSobolevRealization hm.le hA h hker hpos
    (r := fun t ↦ s + k t) (fun t ↦ ⟨k t, le_add_self, (div_le_iff₀ hm).1 (hk t)⟩) (g := g)
    fun t ↦ ?_
  rw [LinearPMap.negPow_add hpos, mul_apply_eq_comp, hg]

/-- **Smooth functions lie in the domains of the positive powers.** On a compact manifold, let
`P` be an elliptic classical pseudodifferential operator of order `m > 0` whose realization `A`
in `L²(M, μ)` is self-adjoint with compact resolvent and strictly positive. For every real
`s ≥ 0`, every smooth function lies in the domain of `A ^ s`. -/
theorem IsClassicalElliptic.toLp_mem_domain_posPow_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ)) ∈
      ((chartSobolevRealization hμ hc ψ hψ P hm.le).posPow hA h s).domain :=
  hPe.range_chartSobolevToLp_subset_domain_posPow_chartSobolevRealization hm.le hA h hker hpos
    (Nat.le_ceil s) ⟨toChartSobolevSpace hc ψ _ u, chartSobolevToLp_toChartSobolevSpace ..⟩

/-- **The positive powers preserve smoothness.** On a compact manifold, let `P` be an elliptic
classical pseudodifferential operator of order `m > 0` whose realization `A` in `L²(M, μ)` is
self-adjoint with compact resolvent and strictly positive. For every real `s ≥ 0` and every
smooth function `u`, `A ^ s u` is the class of a smooth function. -/
theorem IsClassicalElliptic.exists_posPow_chartSobolevRealization_toLp_eq
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContinuousMap.toLp 2 μ ℂ (v : C(M, ℂ)) =
        (chartSobolevRealization hμ hc ψ hψ P hm.le).posPow hA h s
          ⟨_, hPe.toLp_mem_domain_posPow_chartSobolevRealization hm hA h hker hpos s u⟩ := by
  -- For `t ≤ k m`, write `u = A^{-N} g` with `N = k + ⌈s⌉`; then `A ^ s u = A^{-(N - s)} g`
  -- with `k ≤ N - s`.
  choose k hk using fun t : ℝ ↦ exists_nat_ge (t / m)
  choose g hg using fun t ↦
    hPe.exists_negPow_chartSobolevRealization_eq_toLp hm.le hA h hker hpos (k t + ⌈s⌉₊) u
  have hsN (t : ℝ) : s ≤ ((k t + ⌈s⌉₊ : ℕ) : ℝ≥0) := by
    push_cast
    exact (Nat.le_ceil s).trans le_add_self
  refine hPe.exists_toLp_eq_negPow_chartSobolevRealization hm.le hA h hker hpos
    (r := fun t ↦ ((k t + ⌈s⌉₊ : ℕ) : ℝ≥0) - s)
    (fun t ↦ ⟨k t, ?_, (div_le_iff₀ hm).1 (hk t)⟩) (g := g) fun t ↦ ?_
  · rw [le_tsub_iff_right (hsN t)]
    push_cast
    exact add_le_add le_rfl (Nat.le_ceil s)
  · rw [eq_comm, LinearPMap.posPow_apply_eq_iff hpos hker, ← mul_apply_eq_comp,
      ← LinearPMap.negPow_add hpos, add_tsub_cancel_of_le (hsN t), hg t]

end Smooth

end TauCeti
