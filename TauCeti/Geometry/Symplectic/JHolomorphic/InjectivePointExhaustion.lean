/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Manifold.Riemannian.InjectivePoint
public import TauCeti.Geometry.Symplectic.JHolomorphic.SomewhereInjective
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Symplectic.Manifold.Energy.Exact

/-!
# Quantitative injective points of closed curves away from a fixed region

In the transversality theory of pseudoholomorphic spheres relative to a region `s` on which the
almost complex structure is held fixed, a somewhere injective curve `u` is perturbed near one of its
injective points, and this point must map outside `s`. The residual theorem is proved over a
countable exhaustion of the somewhere injective curves by pieces on which this point is
quantitatively injective: for a constant `n`, the curve is antilipschitz from the point with
constant `n` (`TauCeti.AntilipschitzWithFrom`), and the image of the point lies at distance at
least `1 / n` from `s`. This file proves that these pieces cover every relevant curve.

Let `u : S → N` be a somewhere injective `C²` pseudoholomorphic map from a compact connected
Hausdorff Riemann surface into a Hausdorff almost complex manifold, both carrying Riemannian
metrics, and let `s` be a closed subset of `N` not containing the whole image of `u`.

* The injective points of `u` are dense
  (`TauCeti.IsSomewhereInjective.dense_setOf_isInjectivePoint`), so `u` has one in the open set
  `u⁻¹(N \ s)` (`TauCeti.IsSomewhereInjective.exists_isInjectivePoint_apply_mem`).
* An injective point `z` with `u z ∉ s` is quantitatively such for some constant
  (`Continuous.isInjectivePoint_and_notMem_iff_exists_nat_antilipschitzWithFrom_inv_le_infEDist`).

Hence `u` lies in the piece of some constant `n`
(`TauCeti.IsSomewhereInjective.exists_nat_antilipschitzWithFrom_inv_le_infEDist`). Since `u` is
`C¹` on a compact connected surface, it is moreover Lipschitz for the Riemannian distances
(`ContMDiff.exists_lipschitzWith`), and so, for one constant `n`, it lies in the piece of
`n`-Lipschitz curves antilipschitz with constant `n` from a point at distance at least `1 / n`
from `s`
(`TauCeti.IsSomewhereInjective.exists_nat_lipschitzWith_antilipschitzWithFrom_inv_le_infEDist`).
The hypothesis that `u` leaves `s` is where Stokes' theorem enters: a closed pseudoholomorphic
curve lying in an open set on which a taming form is exact is constant
(`TauCeti.apply_eq_of_isPseudoholomorphicAt_of_range_subset`), so a nonconstant one leaves every
closed region inside such a set. In particular, if the almost complex structure is tamed by a closed
two-form and `s` is a closed subset of a contractible open set, then `u` has an injective point
mapped outside `s` (`TauCeti.IsSomewhereInjective.exists_isInjectivePoint_apply_notMem`). For fixed
constants the pieces are closed (`TauCeti.isClosed_setOfPred_antilipschitzWithFrom_and_le_infEDist`)
and, with a Lipschitz bound and when `N` is compact, compact
(`TauCeti.isCompact_setOfPred_lipschitzWith_antilipschitzWithFrom_le_infEDist`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, §2.5 (injective points) and §3.2 (the
  exhaustion of the simple curves in the proof of transversality, and its relative version).
-/

public section

open Bundle Set TopologicalSpace
open scoped ENNReal Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure RiemannSurface

section Contractible

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [ConnectedSpace S] [T2Space S]
  {σ : SmoothTwoForm I N} {J : SmoothAlmostComplexStructure I N} {K : Set N}

/-- **A somewhere injective closed curve has injective points outside a closed subset of a
contractible region.** Let `u` be a smooth somewhere injective pseudoholomorphic map from a closed
connected Riemann surface into an almost complex manifold `(N, J)` tamed by a closed two-form, and
let `K` be a closed subset of a contractible open subset `U` of `N`. Then `u` has an injective point
`z` with `u z ∉ K`. -/
theorem IsSomewhereInjective.exists_isInjectivePoint_apply_notMem [CompactSpace S] {u : S → N}
    (h : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) (hJ : σ.Tames J) (hσ : σ.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) (hhol : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hK : IsClosed K) (U : Opens N) [ContractibleSpace U] (hKU : K ⊆ U) :
    ∃ z, IsInjectivePoint 𝓘(ℝ, ℂ) I u z ∧ u z ∉ K := by
  -- Some point is mapped outside `K`: a curve in the contractible region `U` would be constant.
  obtain ⟨z₀, hz₀⟩ : ∃ z, u z ∉ K := by
    by_contra! huK
    obtain ⟨z, z', hz⟩ := h.exists_apply_ne
    exact hz (apply_eq_of_isPseudoholomorphicAt_of_range_subset_of_contractibleSpace hσ
      (orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold
        ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)) hu
      hhol.isPseudoholomorphicAt (fun c ↦ SmoothTwoForm.tames_iff.1 hJ (u c)) U
      (range_subset_iff.2 fun c ↦ hKU (huK c)) z z')
  exact h.exists_isInjectivePoint_apply_mem (hu.of_le (by simp)) hhol hK.isOpen_compl hz₀

end Contractible

variable {S : Type*} [MetricSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [RiemannianBundle (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)] [IsRiemannianManifold 𝓘(ℝ, ℂ) S]
  [IsContinuousRiemannianBundle ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I y)] [IsRiemannianManifold I N]
  [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace I y)]
  {J : SmoothAlmostComplexStructure I N} {u : S → N}

/-- **Somewhere injective closed curves leaving a closed region lie in a piece of the
exhaustion.** Let `u : S → N` be a somewhere injective `C²` pseudoholomorphic map from a compact
connected Riemann surface into an almost complex manifold, both with Riemannian metrics, and let
`s` be a closed subset of `N` that does not contain the whole image of `u`. Then, for some natural
number `n`, `u` is antilipschitz with constant `n` from some point `z` whose image lies at extended
distance at least `1 / n` from `s`. -/
theorem IsSomewhereInjective.exists_nat_antilipschitzWithFrom_inv_le_infEDist [CompactSpace S]
    [ConnectedSpace S] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (h : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) {s : Set N} (hs : IsClosed s) {z₀ : S}
    (hz₀ : u z₀ ∉ s) :
    ∃ n : ℕ, ∃ z, AntilipschitzWithFrom n u z ∧ (n : ℝ≥0∞)⁻¹ ≤ Metric.infEDist (u z) s := by
  obtain ⟨z, hz, hzs⟩ := h.exists_isInjectivePoint_apply_mem hu hJu hs.isOpen_compl hz₀
  obtain ⟨n, hn⟩ :=
    (hu.continuous.isInjectivePoint_and_notMem_iff_exists_nat_antilipschitzWithFrom_inv_le_infEDist
      hz.mdifferentiableAt hs).1 ⟨hz, hzs⟩
  exact ⟨n, z, hn⟩

/-- **Somewhere injective closed curves leaving a closed region lie in a Lipschitz piece of the
exhaustion.** Let `u : S → N` be a somewhere injective `C²` pseudoholomorphic map from a compact
connected Riemann surface into an almost complex manifold, both with Riemannian metrics, and let
`s` be a closed subset of `N` that does not contain the whole image of `u`. Then, for some natural
number `n`, `u` is `n`-Lipschitz and antilipschitz with constant `n` from some point `z` whose
image lies at extended distance at least `1 / n` from `s`. When `N` is compact, for fixed `n`
these curves, with the point `z`, form a compact subset of `C(S, N) × S`
(`TauCeti.isCompact_setOfPred_lipschitzWith_antilipschitzWithFrom_le_infEDist`). -/
theorem IsSomewhereInjective.exists_nat_lipschitzWith_antilipschitzWithFrom_inv_le_infEDist
    [CompactSpace S] [ConnectedSpace S] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (h : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) {s : Set N} (hs : IsClosed s) {z₀ : S}
    (hz₀ : u z₀ ∉ s) :
    ∃ n : ℕ, LipschitzWith n u ∧
      ∃ z, AntilipschitzWithFrom n u z ∧ (n : ℝ≥0∞)⁻¹ ≤ Metric.infEDist (u z) s := by
  obtain ⟨m, z, hm, hms⟩ := h.exists_nat_antilipschitzWithFrom_inv_le_infEDist hu hJu hs hz₀
  obtain ⟨C, hC⟩ := (hu.of_le one_le_two).exists_lipschitzWith
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨max m k, hC.weaken (hk.trans (by exact_mod_cast le_max_right m k)), z,
    hm.mono (by exact_mod_cast le_max_left m k), le_trans ?_ hms⟩
  gcongr
  exact_mod_cast le_max_left m k

end TauCeti
