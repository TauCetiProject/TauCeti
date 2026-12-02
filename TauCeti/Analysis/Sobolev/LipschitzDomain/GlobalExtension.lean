/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Extension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.Analysis.Sobolev.W1p.AddHaar
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Extension from bounded Lipschitz domains

Every bounded Lipschitz domain in `WithLp 2 (ℝ × E)` admits a bounded linear extension
`W^{1,p}(Ω) → W^{1,p}(ℝ × E)` for every `1 ≤ p ≤ ∞`. Restriction is a left inverse of this
operator. No differentiability of the boundary graphs is required.

The operator is assembled from a cover of `closure Ω` by finitely many Lipschitz boundary charts
and `Ω` itself (`TauCeti.W1p.lipschitzChartCoverExtensionL`). Take smooth cutoffs `ψ i`, each
supported in the shortened cylinder of the `i`-th chart, whose graph has Lipschitz constant `K i`,
and an interior cutoff `ψ₀` supported in `Ω`, all bounded together with their gradients on `Ω` by
`M i` and `M₀`. The operator sends `u` to the zero extension of `ψ₀ u` plus the sum of the
graph-reflection extensions of the `ψ i u` through their charts
(`TauCeti.W1p.lipschitzChartExtensionL`). When `ψ₀ + ∑ i, ψ i = 1` on `Ω` it is a right inverse
of restriction, and its norm is at most

`2 M₀ + ∑ i, 4 M i (1 + K i)²`

(`TauCeti.W1p.opNorm_lipschitzChartCoverExtensionL_le`), for every `1 ≤ p ≤ ∞`: the extension
constant of a Lipschitz domain depends only on the Lipschitz constants of its charts and on the
bounds of the cutoffs of a partition of unity subordinate to them. With nonnegative cutoffs the
extension preserves almost-everywhere nonnegativity, since both reflection and zero extension
preserve it. The partition of unity of
`Set.IsLipschitzDomainWith.exists_contDiff_partitionOfUnity` provides such cutoffs on every
bounded Lipschitz domain.

As a consequence, restrictions to `Ω` of test functions on the whole space are dense in
`W^{1,p}(Ω)` for `p < ∞` (`TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top`). These
restrictions are smooth up to the boundary, so a bounded operator on `W^{1,p}(Ω)` is determined
by its values on functions continuous on `closure Ω`.

The extension operator also exists on a bounded Lipschitz domain `U` of any finite-dimensional
real inner product space `F`, such as `EuclideanSpace ℝ (Fin (n + 1))`, for the intrinsic predicate
`Set.IsLipschitzDomain` and every additive Haar measure on `F`
(`TauCeti.W1p.exists_extensionL_of_isLipschitzDomain`). The operator is transported from the
model space: a boundary chart is an affine isometry `g : F ≃ᵃⁱ[ℝ] ℝ × E` carrying `U` onto a
bounded Lipschitz domain of the model space
(`Set.IsLipschitzDomain.exists_isLipschitzDomainWith_image`), precomposition with `g` and with
`g⁻¹` moves Sobolev functions between the two
(`TauCeti.W1p.compAffineIsometryEquivL`, which commutes with restriction by
`TauCeti.W1p.restrictL_compAffineIsometryEquivL`), and the change of Haar measure
`TauCeti.W1p.addHaarEquivL` passes from Lebesgue measure to any other. When the frontier of `U`
is empty, `U` is closed and open, hence empty or the whole space, and the extension is zero or the
identity.

## Main declarations

* `TauCeti.W1p.lipschitzChartCoverExtensionL`: the extension operator of a chart cover, with
  `TauCeti.W1p.restrictL_lipschitzChartCoverExtensionL`,
  `TauCeti.W1p.value_lipschitzChartCoverExtensionL_ae_nonneg` and the norm bounds
  `TauCeti.W1p.norm_lipschitzChartCoverExtensionL_le` and
  `TauCeti.W1p.opNorm_lipschitzChartCoverExtensionL_le`.
* `TauCeti.W1p.exists_extensionL_of_isLipschitzDomainWith`: the extension operator on a bounded
  Lipschitz domain of the model space `ℝ × E`, for Lebesgue measure.
* `TauCeti.W1p.exists_extensionL_of_isLipschitzDomain`: the extension operator on a bounded
  Lipschitz domain of a finite-dimensional inner product space, for every additive Haar measure.
* `TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top`: density of the restrictions of test
  functions in the model space.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.4, Theorem 1, for the
  partition-of-unity construction for smooth boundaries.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
  §4.4, for extension across Lipschitz graphs.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Gradient Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The extension operator of a chart cover -/

section ChartCover

variable {ι : Type*} [Fintype ι] {K : ι → ℝ≥0}
  {e : ι → WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : ι → E → ℝ} {a b : ι → ℝ}
  {ψ₀ : WithLp 2 (ℝ × E) → ℝ} {ψ : ι → WithLp 2 (ℝ × E) → ℝ} {M₀ : ℝ} {M : ι → ℝ}

/-- **The extension operator of a chart cover.** Given finitely many Lipschitz boundary charts
of `Ω`, the `i`-th with coordinates `e i`, graph `φ i` of Lipschitz constant `K i` and radii
`a i`, `b i`, a smooth cutoff `ψ i` supported in its shortened cylinder
`normalCylinder (a i - 2 * K i * b i) (b i)`, and a smooth interior cutoff `ψ₀` supported in
`Ω`, all bounded together with their gradients on `Ω`, this is the operator
`W^{1,p}(Ω) → W^{1,p}(ℝ × E)` sending `u` to the zero extension of `ψ₀ u` plus the sum of the
reflection extensions of the `ψ i u` through their charts. When the cutoffs sum to one on `Ω` it
is an extension operator (`TauCeti.W1p.restrictL_lipschitzChartCoverExtensionL`). Its norm is at
most `2 M₀ + ∑ i, 4 M i (1 + K i)²`, in terms of the Lipschitz constants of the charts and the
bounds of the cutoffs (`TauCeti.W1p.norm_lipschitzChartCoverExtensionL_le`). -/
def W1p.lipschitzChartCoverExtensionL
    (h : ∀ i, (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (K i) (e i) (φ i) (a i) (b i))
    (ψ₀ : WithLp 2 (ℝ × E) → ℝ) (hψ₀ : ContDiff ℝ ∞ ψ₀) (hM₀ : 0 ≤ M₀)
    (hψ₀M : ∀ x ∈ Ω, |ψ₀ x| ≤ M₀) (hg₀M : ∀ x ∈ Ω, ‖∇ ψ₀ x‖ ≤ M₀) (hs₀ : tsupport ψ₀ ⊆ Ω)
    (ψ : ι → WithLp 2 (ℝ × E) → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hM : ∀ i, 0 ≤ M i)
    (hψM : ∀ i, ∀ x ∈ Ω, |ψ i x| ≤ M i) (hgM : ∀ i, ∀ x ∈ Ω, ‖∇ (ψ i) x‖ ≤ M i)
    (hs : ∀ i, tsupport (ψ i) ⊆ e i ⁻¹' normalCylinder (a i - 2 * K i * b i) (b i)) :
    W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) p :=
  W1p.localizeL le_top ψ₀ hψ₀ hM₀ hψ₀M hg₀M (fun _ hx => hs₀ hx.2) +
    ∑ i, W1p.lipschitzChartExtensionL (h i) (ψ i) (hψ i) (hM i) (hψM i) (hgM i) (hs i)

/-- The extension of a chart cover is the zero extension of the interior piece plus the sum of
the chart extensions of the boundary pieces. -/
theorem W1p.lipschitzChartCoverExtensionL_apply
    (h : ∀ i, (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (K i) (e i) (φ i) (a i) (b i))
    (hψ₀ : ContDiff ℝ ∞ ψ₀) (hM₀ : 0 ≤ M₀)
    (hψ₀M : ∀ x ∈ Ω, |ψ₀ x| ≤ M₀) (hg₀M : ∀ x ∈ Ω, ‖∇ ψ₀ x‖ ≤ M₀) (hs₀ : tsupport ψ₀ ⊆ Ω)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hM : ∀ i, 0 ≤ M i)
    (hψM : ∀ i, ∀ x ∈ Ω, |ψ i x| ≤ M i) (hgM : ∀ i, ∀ x ∈ Ω, ‖∇ (ψ i) x‖ ≤ M i)
    (hs : ∀ i, tsupport (ψ i) ⊆ e i ⁻¹' normalCylinder (a i - 2 * K i * b i) (b i))
    (u : W1p volume Ω p) :
    W1p.lipschitzChartCoverExtensionL h ψ₀ hψ₀ hM₀ hψ₀M hg₀M hs₀ ψ hψ hM hψM hgM hs u =
      W1p.localizeL le_top ψ₀ hψ₀ hM₀ hψ₀M hg₀M (fun _ hx => hs₀ hx.2) u +
        ∑ i, W1p.lipschitzChartExtensionL (h i) (ψ i) (hψ i) (hM i) (hψM i) (hgM i) (hs i) u := by
  simp only [W1p.lipschitzChartCoverExtensionL, add_apply, sum_apply]

/-- **The extension of a chart cover is a right inverse of restriction** when the interior and
boundary cutoffs sum to one on `Ω`. -/
theorem W1p.restrictL_lipschitzChartCoverExtensionL
    (h : ∀ i, (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (K i) (e i) (φ i) (a i) (b i))
    (hψ₀ : ContDiff ℝ ∞ ψ₀) (hM₀ : 0 ≤ M₀)
    (hψ₀M : ∀ x ∈ Ω, |ψ₀ x| ≤ M₀) (hg₀M : ∀ x ∈ Ω, ‖∇ ψ₀ x‖ ≤ M₀) (hs₀ : tsupport ψ₀ ⊆ Ω)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hM : ∀ i, 0 ≤ M i)
    (hψM : ∀ i, ∀ x ∈ Ω, |ψ i x| ≤ M i) (hgM : ∀ i, ∀ x ∈ Ω, ‖∇ (ψ i) x‖ ≤ M i)
    (hs : ∀ i, tsupport (ψ i) ⊆ e i ⁻¹' normalCylinder (a i - 2 * K i * b i) (b i))
    (hsum : ∀ x ∈ Ω, ψ₀ x + ∑ i, ψ i x = 1) (u : W1p volume Ω p) :
    W1p.restrictL le_top
      (W1p.lipschitzChartCoverExtensionL h ψ₀ hψ₀ hM₀ hψ₀M hg₀M hs₀ ψ hψ hM hψM hgM hs u) = u := by
  have h₀ := W1p.restrictL_localizeL (le_top : Ω ≤ ⊤) hψ₀ hM₀ hψ₀M hg₀M
    (fun _ hx => hs₀ hx.2) u
  rw [W1p.lipschitzChartCoverExtensionL_apply, map_add, map_sum, h₀]
  simp only [W1p.restrictL_lipschitzChartExtensionL]
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [W1p.value_add_ae (W1p.contDiffSMul ψ₀ hψ₀ hM₀ hψ₀M hg₀M u)
      (∑ i, W1p.contDiffSMul (ψ i) (hψ i) (hM i) (hψM i) (hgM i) u),
    W1p.value_finsetSum_ae Finset.univ
      fun i => W1p.contDiffSMul (ψ i) (hψ i) (hM i) (hψM i) (hgM i) u,
    W1p.value_contDiffSMul_ae hψ₀ hM₀ hψ₀M hg₀M u,
    ae_all_iff.2 fun i => W1p.value_contDiffSMul_ae (hψ i) (hM i) (hψM i) (hgM i) u,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hadd hsum' hx₀ hi hx
  rw [hadd, Pi.add_apply, hsum', hx₀]
  simp only [hi, smul_eq_mul, ← Finset.sum_mul, ← add_mul, hsum x hx, one_mul]

/-- **The extension of a chart cover preserves nonnegativity** when the cutoffs are
nonnegative on `Ω`. -/
theorem W1p.value_lipschitzChartCoverExtensionL_ae_nonneg
    (h : ∀ i, (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (K i) (e i) (φ i) (a i) (b i))
    (hψ₀ : ContDiff ℝ ∞ ψ₀) (hM₀ : 0 ≤ M₀)
    (hψ₀M : ∀ x ∈ Ω, |ψ₀ x| ≤ M₀) (hg₀M : ∀ x ∈ Ω, ‖∇ ψ₀ x‖ ≤ M₀) (hs₀ : tsupport ψ₀ ⊆ Ω)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hM : ∀ i, 0 ≤ M i)
    (hψM : ∀ i, ∀ x ∈ Ω, |ψ i x| ≤ M i) (hgM : ∀ i, ∀ x ∈ Ω, ‖∇ (ψ i) x‖ ≤ M i)
    (hs : ∀ i, tsupport (ψ i) ⊆ e i ⁻¹' normalCylinder (a i - 2 * K i * b i) (b i))
    (hψ₀0 : ∀ x ∈ Ω, 0 ≤ ψ₀ x) (hψ0 : ∀ i, ∀ x ∈ Ω, 0 ≤ ψ i x) {u : W1p volume Ω p}
    (hu : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ W1p.value u x) :
    ∀ᵐ x ∂volume, 0 ≤ W1p.value
      (W1p.lipschitzChartCoverExtensionL h ψ₀ hψ₀ hM₀ hψ₀M hg₀M hs₀ ψ hψ hM hψM hgM hs u) x := by
  rw [W1p.lipschitzChartCoverExtensionL_apply]
  have hadd := W1p.value_add_ae (Omega := (⊤ : Opens (WithLp 2 (ℝ × E))))
    (W1p.localizeL le_top ψ₀ hψ₀ hM₀ hψ₀M hg₀M (fun _ hx => hs₀ hx.2) u)
    (∑ i, W1p.lipschitzChartExtensionL (h i) (ψ i) (hψ i) (hM i) (hψM i) (hgM i) (hs i) u)
  have hsum := W1p.value_finsetSum_ae (Omega := (⊤ : Opens (WithLp 2 (ℝ × E)))) Finset.univ
    fun i => W1p.lipschitzChartExtensionL (h i) (ψ i) (hψ i) (hM i) (hψM i) (hgM i) (hs i) u
  have h₀ := W1p.value_localizeL_ae le_top hψ₀ hM₀ hψ₀M hg₀M (fun _ hx => hs₀ hx.2) u
  simp only [Opens.coe_top, Measure.restrict_univ] at hadd hsum h₀
  have hu' := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hu
  filter_upwards [hadd, hsum, h₀, hu', ae_all_iff.2 fun i =>
    W1p.value_lipschitzChartExtensionL_ae_nonneg (h i) (hψ i) (hM i) (hψM i) (hgM i) (hs i)
      (hψ0 i) hu] with x hadd hsum h₀ hux hi
  rw [hadd, Pi.add_apply, hsum, h₀]
  refine add_nonneg ?_ (Finset.sum_nonneg fun i _ => hi i)
  by_cases hxΩ : x ∈ Ω
  · simpa only [indicator_of_mem hxΩ, smul_eq_mul] using mul_nonneg (hψ₀0 x hxΩ) (hux hxΩ)
  · simp only [indicator_of_notMem hxΩ, le_refl]

/-- **The norm of the extension of a chart cover is bounded by the chart Lipschitz constants and
the cutoff bounds:** it is at most `2 M₀ + ∑ i, 4 M i (1 + K i)²`, for every `1 ≤ p ≤ ∞`, where
`M₀` and `M i` bound the cutoffs and their gradients on `Ω` and `K i` is the Lipschitz constant of
the `i`-th chart. -/
theorem W1p.norm_lipschitzChartCoverExtensionL_le
    (h : ∀ i, (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (K i) (e i) (φ i) (a i) (b i))
    (hψ₀ : ContDiff ℝ ∞ ψ₀) (hM₀ : 0 ≤ M₀)
    (hψ₀M : ∀ x ∈ Ω, |ψ₀ x| ≤ M₀) (hg₀M : ∀ x ∈ Ω, ‖∇ ψ₀ x‖ ≤ M₀) (hs₀ : tsupport ψ₀ ⊆ Ω)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hM : ∀ i, 0 ≤ M i)
    (hψM : ∀ i, ∀ x ∈ Ω, |ψ i x| ≤ M i) (hgM : ∀ i, ∀ x ∈ Ω, ‖∇ (ψ i) x‖ ≤ M i)
    (hs : ∀ i, tsupport (ψ i) ⊆ e i ⁻¹' normalCylinder (a i - 2 * K i * b i) (b i))
    (u : W1p volume Ω p) :
    ‖W1p.lipschitzChartCoverExtensionL h ψ₀ hψ₀ hM₀ hψ₀M hg₀M hs₀ ψ hψ hM hψM hgM hs u‖ ≤
      (2 * M₀ + ∑ i, 4 * M i * (1 + K i) ^ 2) * ‖u‖ := by
  rw [W1p.lipschitzChartCoverExtensionL_apply, add_mul, Finset.sum_mul]
  exact (norm_add_le _ _).trans (add_le_add (W1p.norm_localizeL_le _ _ _ _ _ _ _)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      W1p.norm_lipschitzChartExtensionL_le (h i) (hψ i) (hM i) (hψM i) (hgM i) (hs i) u)))

/-- The extension of a chart cover has operator norm at most `2 M₀ + ∑ i, 4 M i (1 + K i)²`. -/
theorem W1p.opNorm_lipschitzChartCoverExtensionL_le
    (h : ∀ i, (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (K i) (e i) (φ i) (a i) (b i))
    (hψ₀ : ContDiff ℝ ∞ ψ₀) (hM₀ : 0 ≤ M₀)
    (hψ₀M : ∀ x ∈ Ω, |ψ₀ x| ≤ M₀) (hg₀M : ∀ x ∈ Ω, ‖∇ ψ₀ x‖ ≤ M₀) (hs₀ : tsupport ψ₀ ⊆ Ω)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hM : ∀ i, 0 ≤ M i)
    (hψM : ∀ i, ∀ x ∈ Ω, |ψ i x| ≤ M i) (hgM : ∀ i, ∀ x ∈ Ω, ‖∇ (ψ i) x‖ ≤ M i)
    (hs : ∀ i, tsupport (ψ i) ⊆ e i ⁻¹' normalCylinder (a i - 2 * K i * b i) (b i)) :
    ‖W1p.lipschitzChartCoverExtensionL (p := p) h ψ₀ hψ₀ hM₀ hψ₀M hg₀M hs₀ ψ hψ hM hψM hgM hs‖ ≤
      2 * M₀ + ∑ i, 4 * M i * (1 + K i) ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by have := hM i; positivity))
    (W1p.norm_lipschitzChartCoverExtensionL_le h hψ₀ hM₀ hψ₀M hg₀M hs₀ hψ hM hψM hgM hs)

end ChartCover

/-! ### Bounded Lipschitz domains of the model space -/

/-- **Extension theorem for bounded Lipschitz domains.** There is a bounded linear extension
from `W^{1,p}(Ω)` to the whole space, and restriction to `Ω` recovers the original function.
The extension preserves almost-everywhere nonnegativity. Both endpoint exponents `p = 1`
and `p = ∞` are included. -/
theorem W1p.exists_extensionL_of_isLipschitzDomainWith
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ T : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) p,
      (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume Ω p) ∧
      ∀ u, (∀ᵐ x ∂volume.restrict Ω, 0 ≤ W1p.value u x) →
        ∀ᵐ x ∂volume, 0 ≤ W1p.value (T u) x := by
  -- A partition of unity adapted to finitely many charts, whose cutoffs are bounded with their
  -- gradients since they have compact support.
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, hchart, ⟨hψ₀, hψ₀r, hψ₀c, hψ₀Ω⟩, hψ, hsum⟩ :=
    hΩ.exists_contDiff_partitionOfUnity hb
  obtain ⟨M₀, hM₀, hψ₀M, hg₀M⟩ := (hψ₀.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψ₀c
  choose M hM hψM hgM using fun i : t =>
    ((hψ i i.property).1.of_le (by simp)).exists_abs_le_and_norm_gradient_le
      (hψ i i.property).2.2.1
  refine ⟨W1p.lipschitzChartCoverExtensionL (K := fun _ => L)
      (fun i : t => (hchart i i.property).2.2.1) ψ₀ hψ₀ hM₀ (fun x _ => hψ₀M x)
      (fun x _ => hg₀M x) hψ₀Ω (fun i : t => ψ i) (fun i : t => (hψ i i.property).1) hM
      (fun i x _ => hψM i x) (fun i x _ => hgM i x) (fun i : t => (hψ i i.property).2.2.2),
    ContinuousLinearMap.ext fun u => ?_, fun u hu => ?_⟩
  · refine W1p.restrictL_lipschitzChartCoverExtensionL _ _ _ _ _ _ _ _ _ _ _ (fun x hx => ?_) u
    rw [← hsum x (subset_closure hx), Finset.sum_coe_sort t (fun i => ψ i x)]
  · exact W1p.value_lipschitzChartCoverExtensionL_ae_nonneg _ _ _ _ _ _ _ _ _ _ _
      (fun x _ => (hψ₀r (mem_range_self x)).1)
      (fun (i : t) x _ => ((hψ i i.property).2.1 (mem_range_self x)).1) hu

/-- **Density of functions smooth up to the boundary.** On a bounded Lipschitz domain and for
`p < ∞`, the restrictions to `Ω` of test functions on the whole space are dense in
`W^{1,p}(Ω)`. -/
theorem W1p.denseRange_restrictL_ofTestFunctionₗ_top (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    DenseRange fun φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) =>
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ) := by
  obtain ⟨T, hT, _⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hΩ hb
  have hsurj : Function.Surjective (W1p.restrictL (p := p) (mu := volume)
      (le_top : Ω ≤ ⊤)) := fun u => ⟨T u, by simpa using congrArg (· u) hT⟩
  exact hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top hp)
    (W1p.restrictL le_top).continuous

/-! ### Bounded Lipschitz domains of a Euclidean space -/

section Intrinsic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {U : Opens F}

/-- The extension theorem, for Lebesgue measure, on an open set `U` that an affine isometry `g`
carries onto a bounded Lipschitz domain `W` of the model space. The extension of `u` is the
pullback by `g` of the extension of `u ∘ g⁻¹` from `W`. -/
private theorem exists_extensionL_of_image
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {W : Opens (WithLp 2 (ℝ × E))}
    (hUW : (U : Set F) = g ⁻¹' W) (hW : (W : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hbW : Bornology.IsBounded (W : Set (WithLp 2 (ℝ × E)))) :
    ∃ T : W1p volume U p →L[ℝ] W1p volume (⊤ : Opens F) p,
      (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume U p) ∧
      ∀ u, (∀ᵐ x ∂volume.restrict U, 0 ≤ W1p.value u x) →
        ∀ᵐ x ∂volume, 0 ≤ W1p.value (T u) x := by
  have hWU : (W : Set (WithLp 2 (ℝ × E))) = g.symm ⁻¹' U := by
    rw [hUW, ← preimage_comp]
    ext x
    simp
  have htop : ((⊤ : Opens F) : Set F) = g ⁻¹' (⊤ : Opens (WithLp 2 (ℝ × E))) := by simp
  obtain ⟨T₀, hT₀, hT₀0⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hW hbW
  refine ⟨(W1p.compAffineIsometryEquivL g htop).comp
    (T₀.comp (W1p.compAffineIsometryEquivL g.symm hWU)), ?_, fun u hu => ?_⟩
  · refine ContinuousLinearMap.ext fun u => ?_
    have h₀ := congrArg (· (W1p.compAffineIsometryEquivL g.symm hWU u)) hT₀
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h₀ ⊢
    rw [W1p.restrictL_compAffineIsometryEquivL g htop le_top le_top hUW, h₀]
    exact W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g.symm hWU hUW u
  · -- `u ∘ g⁻¹` is nonnegative on `W`, so is its extension, and so is the pullback by `g`.
    have h := W1p.value_compAffineIsometryEquivL_ae_nonneg g htop
      (ae_restrict_of_ae (hT₀0 _ (W1p.value_compAffineIsometryEquivL_ae_nonneg g.symm hWU hu)))
    simpa only [Opens.coe_top, Measure.restrict_univ, ContinuousLinearMap.comp_apply] using h

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The extension theorem on a bounded Lipschitz domain of `F`, for Lebesgue measure. -/
private theorem exists_extensionL_volume (hU : (U : Set F).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (U : Set F)) :
    ∃ T : W1p volume U p →L[ℝ] W1p volume (⊤ : Opens F) p,
      (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume U p) ∧
      ∀ u, (∀ᵐ x ∂volume.restrict U, 0 ≤ W1p.value u x) →
        ∀ᵐ x ∂volume, 0 ≤ W1p.value (T u) x := by
  rcases (frontier (U : Set F)).eq_empty_or_nonempty with hfr | hne
  · -- With empty frontier `U` is closed and open, hence empty or the whole space.
    rcases isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 hfr) with hU0 | hU1
    · -- `W^{1,p}(∅)` is zero, and the zero operator is an extension.
      have hsub (u v : W1p volume U p) : u = v :=
        W1p.ext_value (Lp.ext (by simp [hU0, Filter.EventuallyEq]))
      refine ⟨0, ContinuousLinearMap.ext fun u => hsub _ _, fun u _ => ?_⟩
      have h0 := Lp.coeFn_zero ℝ p (volume.restrict ((⊤ : Opens F) : Set F))
      simp only [Opens.coe_top, Measure.restrict_univ] at h0
      filter_upwards [h0] with x hx
      rw [zero_apply, W1p.value_zero, hx, Pi.zero_apply]
    · -- On the whole space the identity is an extension.
      obtain rfl : U = ⊤ := Opens.ext (by simpa using hU1)
      exact ⟨ContinuousLinearMap.id ℝ _, ContinuousLinearMap.ext fun u => W1p.restrictL_self u,
        fun u hu => by simpa using hu⟩
  -- A boundary chart `g` carries `U` onto a bounded Lipschitz domain of the model space.
  obtain ⟨g, L, hL⟩ := hU.exists_isLipschitzDomainWith_image hb hne
  -- Give `E'` the inner product, finite dimension and Borel structure of its image in `F`.
  let e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E') := g.linearIsometryEquiv
  let _ : InnerProductSpace ℝ E' := .ofLinearIsometry e.symmInr
  have _ : FiniteDimensional ℝ E' := e.finiteDimensional_snd
  let _ : MeasurableSpace E' := borel E'
  have _ : BorelSpace E' := ⟨rfl⟩
  let W : Opens (WithLp 2 (ℝ × E')) :=
    ⟨g '' (U : Set F), ((isLipschitzDomainWith_iff _ _).1 hL).1⟩
  exact exists_extensionL_of_image g (preimage_image_eq _ g.injective).symm hL
    (g.lipschitzWith.isBounded_image hb) (W := W)

variable {mu : Measure F} [mu.IsAddHaarMeasure]

/-- **Extension theorem for bounded Lipschitz domains of a Euclidean space.** Let `U` be a
bounded open subset of a finite-dimensional real inner product space `F` satisfying the
Lipschitz-domain condition, let `μ` be an additive Haar measure on `F` and let `1 ≤ p ≤ ∞`. There
is a bounded linear extension from `W^{1,p}(U)` to `W^{1,p}(F)`, and restriction to `U` recovers
the original function. The extension preserves almost-everywhere nonnegativity. -/
theorem W1p.exists_extensionL_of_isLipschitzDomain (hU : (U : Set F).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (U : Set F)) :
    ∃ T : W1p mu U p →L[ℝ] W1p mu (⊤ : Opens F) p,
      (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p mu U p) ∧
      ∀ u, (∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value u x) →
        ∀ᵐ x ∂mu, 0 ≤ W1p.value (T u) x := by
  obtain ⟨T, hT, hT0⟩ := exists_extensionL_volume (p := p) hU hb
  -- Conjugate by the changes of Haar measure between `μ` and Lebesgue measure.
  let A : W1p mu U p ≃L[ℝ] W1p volume U p := W1p.addHaarEquivL mu volume
  let B : W1p volume (⊤ : Opens F) p ≃L[ℝ] W1p mu (⊤ : Opens F) p :=
    W1p.addHaarEquivL volume mu
  refine ⟨(B : W1p volume (⊤ : Opens F) p →L[ℝ] W1p mu (⊤ : Opens F) p).comp
    (T.comp (A : W1p mu U p →L[ℝ] W1p volume U p)), ?_, fun u hu => ?_⟩
  · refine ContinuousLinearMap.ext fun u => ?_
    have h₀ := congrArg (· (A u)) hT
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe] at h₀ ⊢
    rw [← W1p.addHaarEquivL_restrictL, h₀, ← W1p.addHaarEquivL_symm mu volume]
    exact A.symm_apply_apply u
  · have h := W1p.value_addHaarEquivL_ae_nonneg volume mu
      (ae_restrict_of_ae (hT0 _ (W1p.value_addHaarEquivL_ae_nonneg mu volume hu)))
    simpa only [Opens.coe_top, Measure.restrict_univ, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] using h

end Intrinsic

end TauCeti
