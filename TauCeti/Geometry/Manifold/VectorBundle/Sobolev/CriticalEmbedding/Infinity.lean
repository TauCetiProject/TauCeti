/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AEZeroOff
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CriticalEmbedding.Holder
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Concentration
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The critical Sobolev embedding of sections into `W^{l,∞}` sections

Let `M` be a compact smooth manifold without boundary, given by a finite bundle atlas `A` of a
manifold modelled on a real inner product space `E` of finite dimension `n`, and let `V → M` be a
smooth real vector bundle with finite-dimensional model fibre `F`. In the critical case `p = 1`,
`k = n + l` of the Sobolev embedding, `W^{n+l,1}(V)` embeds into the space `C^{l,0}(V)` of `Cˡ`
sections (`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CriticalEmbedding.Holder`), hence into
`W^{l,∞}(V)` (Adams–Fournier, Theorem 4.12, Part I, Case A). This file proves the `W^{l,∞}` form of
the critical embedding: it is bounded, compact above the critical order and not compact at it.

* **Boundedness.** If `n ≤ k`, there is a bounded operator `W^{k+l,1}(V) → W^{l,∞}(V)` that keeps
  the chart data (`TauCeti.SobolevSection.exists_continuousLinearMap_top_of_finrank_le`): the
  critical operator into `C^{l,0}(V)` followed by the bounded inclusion
  `C^{l,0}(V) → W^{l,∞}(V)` of `TauCeti.HolderSection.toSobolevSectionL`. For `l = 0` this is the
  embedding `W^{n,1}(V) → L^∞(V)`. Between exponent inclusions it gives, for `1 ≤ q ≤ p`, a
  bounded operator `W^{l+k,q}(V) → W^{l,p}(V)` that forgets `k` derivatives
  (`TauCeti.SobolevSection.exists_continuousLinearMap_ofExponentLEL_eq_lowerOrdersL_of_finrank_le`).
* **Compactness above the critical order.** If `n + l < k`, the operator
  `W^{k,1}(V) → W^{l,∞}(V)` is compact
  (`TauCeti.SobolevSection.exists_isCompactOperator_top_of_finrank_add_lt`), as the compact
  operator into `C^{l,0}(V)` followed by the bounded inclusion.
* **Failure of compactness at the critical order.** No operator `W^{n+l,1}(V) → W^{l,∞}(V)`
  keeping the chart data is compact, for a nonempty manifold of positive dimension and a nonzero
  fibre, assuming extension by zero from one chart at order `n + l`
  (`TauCeti.SobolevSection.not_isCompactOperator_top_of_hasExtensionByZero`). This holds for
  smooth bundles over compact Hausdorff manifolds in every dimension
  (`TauCeti.SobolevSection.hasExtensionByZero`), so no such operator is compact there
  (`TauCeti.SobolevSection.not_isCompactOperator_top`). The concentrating bumps of
  `TauCeti.SobolevSection.exists_seq_norm_le_and_le_norm_iteratedFDeriv_sub_of_hasExtensionByZero`
  form a bounded sequence in `W^{n+l,1}(V)` whose smooth chart readings have pairwise uniformly
  separated `l`-th derivatives, and the `W^{l,∞}` norm bounds these derivatives at every point of
  the chart image (`TauCeti.SectionChartData.norm_iteratedFDeriv_le_of_chartValueL_ae_eq`).

## Main results

* `TauCeti.SobolevSection.exists_continuousLinearMap_top_of_finrank_le`: the bounded critical
  operator `W^{n+l,1}(V) → W^{l,∞}(V)`.
* `TauCeti.SobolevSection.exists_continuousLinearMap_ofExponentLEL_eq_lowerOrdersL_of_finrank_le`:
  the bounded operator `W^{l+n,q}(V) → W^{l,p}(V)` forgetting `n` derivatives, for `1 ≤ q ≤ p`.
* `TauCeti.SobolevSection.exists_isCompactOperator_top_of_finrank_add_lt`: the operator
  `W^{k,1}(V) → W^{l,∞}(V)` is compact for `n + l < k`.
* `TauCeti.SobolevSection.not_isCompactOperator_top_of_hasExtensionByZero` and
  `TauCeti.SobolevSection.not_isCompactOperator_top`: the critical operator
  `W^{n+l,1}(V) → W^{l,∞}(V)` is not compact, under extension by zero and over every compact
  Hausdorff base of positive dimension.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.12, Part I, Case A (the critical embedding `W^{m,1} → C_B` for `m = n`, and into
  `W^{j,∞}`), and Theorem 6.3 together with the remarks following it (compactness requires a
  strict margin).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal NNReal

namespace TauCeti

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {k l : ℕ}

namespace SobolevSection

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- The operator into `C^{l,0}(V)` taking continuous representatives, followed by the inclusion
`C^{l,0}(V) → W^{l,∞}(V)`, keeps the chart data. -/
private theorem chartValueL_toSobolevSectionL_toHolderSectionL
    (h : HasContinuousRepresentatives A volume 1 k)
    (hs : ∀ w : SobolevSection A volume 1 k, A.MemHolderSection l 0 (toSection w))
    (w : SobolevSection A volume 1 k) (i : Fin A.n) :
    A.sectionChartData.chartValueL volume ∞ l i
        (HolderSection.toSobolevSectionL volume (toHolderSectionL A h hs w))
      =ᵐ[volume.restrict (A.image i)] A.sectionChartData.chartValueL volume 1 k i w := by
  refine (HolderSection.chartValueL_toSobolevSectionL_ae volume _ i).trans ?_
  rw [toSection_toHolderSectionL]
  exact (chartValueL_ae_eq_coord_toSection h w i).symm

/-- **The critical Sobolev embedding into `W^{l,∞}` sections.** If `M` has dimension `n ≤ k`, there
is a bounded operator `W^{k+l,1}(V) → W^{l,∞}(V)` keeping the chart data: every element of
`W^{k+l,1}(V)` lies in `W^{l,∞}(V)`, with norm controlled by its `W^{k+l,1}` norm. -/
theorem exists_continuousLinearMap_top_of_finrank_le (hk : finrank ℝ E ≤ k) (l : ℕ) :
    ∃ T : SobolevSection A volume 1 (k + l) →L[ℝ] SobolevSection A volume ∞ l,
      ∀ w i, A.sectionChartData.chartValueL volume ∞ l i (T w) =ᵐ[volume.restrict (A.image i)]
        A.sectionChartData.chartValueL volume 1 (k + l) i w := by
  have h : HasContinuousRepresentatives A volume 1 (k + l) := .of_finrank_le (hk.trans le_self_add)
  exact ⟨(HolderSection.toSobolevSectionL volume).comp
      (toHolderSectionL A h (memHolderSection_toSection_of_finrank_le A hk l)),
    chartValueL_toSobolevSectionL_toHolderSectionL h _⟩

/-- **Sobolev sections of `k ≥ n` more orders lie in `W^{l,p}` for every larger exponent.** If `M`
has dimension `n ≤ k`, then for `1 ≤ q ≤ p` there is a bounded operator `W^{l+k,q}(V) → W^{l,p}(V)`
whose output, read in `W^{l,q}(V)`, is its input with the `k` highest derivatives forgotten. It is
the critical embedding `W^{k+l,1}(V) → W^{l,∞}(V)` between the inclusions
`W^{l+k,q}(V) ⊆ W^{k+l,1}(V)` and `W^{l,∞}(V) ⊆ W^{l,p}(V)`. -/
theorem exists_continuousLinearMap_ofExponentLEL_eq_lowerOrdersL_of_finrank_le
    (hk : finrank ℝ E ≤ k) (l : ℕ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) :
    ∃ S : SobolevSection A volume q (l + k) →L[ℝ] SobolevSection A volume p l,
      ∀ w, A.sectionChartData.ofExponentLEL volume l hqp (S w) =
        A.sectionChartData.lowerOrdersL volume q l k w := by
  have h := exists_continuousLinearMap_top_of_finrank_le (A := A) hk l
  rw [Nat.add_comm k l] at h
  obtain ⟨T, hT⟩ := h
  refine ⟨(A.sectionChartData.ofExponentLEL volume l le_top).comp
      (T.comp (A.sectionChartData.ofExponentLEL volume (l + k) Fact.out)), fun w ↦
    SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    SectionChartData.ofExponentLEL_ofExponentLEL, SectionChartData.chartValueL_lowerOrdersL,
    SectionChartData.coeFn_chartValueL_ofExponentLEL,
    ← SectionChartData.coeFn_chartValueL_ofExponentLEL (Fact.out : 1 ≤ q)]
  exact hT _ i

/-- **Compactness of the Sobolev embedding into `W^{l,∞}` sections above the critical order.** On a
compact manifold without boundary of dimension `n`, given by a finite bundle atlas of a Hausdorff
manifold, if `n + l < k`, then there is a compact operator `W^{k,1}(V) → W^{l,∞}(V)` keeping the
chart data. -/
theorem exists_isCompactOperator_top_of_finrank_add_lt [T2Space M]
    (hk : finrank ℝ E + l < k) :
    ∃ T : SobolevSection A volume 1 k →L[ℝ] SobolevSection A volume ∞ l, IsCompactOperator T ∧
      ∀ w i, A.sectionChartData.chartValueL volume ∞ l i (T w) =ᵐ[volume.restrict (A.image i)]
        A.sectionChartData.chartValueL volume 1 k i w := by
  obtain ⟨d, rfl⟩ : ∃ d, k = finrank ℝ E + d + l := ⟨k - finrank ℝ E - l, by omega⟩
  have h : HasContinuousRepresentatives A volume 1 (finrank ℝ E + d + l) :=
    .of_finrank_le (le_self_add.trans le_self_add)
  have hs := memHolderSection_toSection_of_finrank_le (A := A) A (k := finrank ℝ E + d)
    le_self_add l
  exact ⟨(HolderSection.toSobolevSectionL volume).comp (toHolderSectionL A h hs),
    (isCompactOperator_toHolderSectionL_of_finrank_add_lt A hk h hs).clm_comp _,
    chartValueL_toSobolevSectionL_toHolderSectionL h hs⟩

variable [Nonempty M] [Nontrivial E] [Nontrivial F]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- **The critical Sobolev embedding into `W^{l,∞}` sections is not compact.** Let `M` be a nonempty
`C¹` manifold of dimension `n ≥ 1`, let `V` have a nonzero model fibre, let `μ` be a Haar measure on
`E`, and assume extension by zero from one chart of `A` at order `n + l`. Then no operator
`W^{n+l,1}(V) → W^{l,∞}(V)` keeping the chart data is compact. -/
theorem not_isCompactOperator_top_of_hasExtensionByZero [IsManifold 𝓘(ℝ, E) 1 M]
    {μ : Measure E} [μ.IsAddHaarMeasure] (hext : HasExtensionByZero A μ 1 (finrank ℝ E + l))
    {T : SobolevSection A μ 1 (finrank ℝ E + l) →L[ℝ] SobolevSection A μ ∞ l}
    (hT : ∀ w i, A.sectionChartData.chartValueL μ ∞ l i (T w)
      =ᵐ[μ.restrict (A.image i)]
        A.sectionChartData.chartValueL μ 1 (finrank ℝ E + l) i w) :
    ¬ IsCompactOperator T := by
  intro hK
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨i, hi⟩ := A.exists_mem_dom x
  obtain ⟨w, g, C, c, hc, hw, hg, hwg, hsep⟩ :=
    exists_seq_norm_le_and_le_norm_iteratedFDeriv_sub_of_hasExtensionByZero l hext i
      (A.image i).isOpen subset_rfl ⟨_, A.mem_image.2 ⟨x, hi, rfl⟩⟩
  set K := ∑ j, ‖finBasis ℝ F j‖ with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  obtain ⟨j, j', hjj', hlt⟩ := hK.exists_dist_lt_of_norm_le hw (ε := c / (K + 1)) (by positivity)
  obtain ⟨y, hy, hle⟩ := hsep j j' hjj'.ne
  -- The chart data of `T (w j) - T (w j')` are the smooth function `g j - g j'`, whose `l`-th
  -- derivative at `y` is controlled by the `W^{l,∞}` norm of `T (w j) - T (w j')`.
  have hdata : A.sectionChartData.chartValueL μ ∞ l i
      ((T (w j) - T (w j') : SobolevSection A μ ∞ l) : _)
      =ᵐ[μ.restrict (A.image i)] g j - g j' := by
    rw [Submodule.coe_sub, map_sub]
    filter_upwards [Lp.coeFn_sub (A.sectionChartData.chartValueL μ ∞ l i (T (w j)))
        (A.sectionChartData.chartValueL μ ∞ l i (T (w j'))),
      (hT (w j) i).trans (hwg j), (hT (w j') i).trans (hwg j')] with z hz h₁ h₂
    rw [hz, Pi.sub_apply, h₁, h₂, Pi.sub_apply]
  have hcd (m : ℕ) : ContDiff ℝ l (g m) := (hg m).of_le (by exact_mod_cast le_top)
  have hbound := SectionChartData.norm_iteratedFDeriv_le_of_chartValueL_ae_eq μ
    (h := g j - g j') ((hcd j).sub (hcd j')).contDiffOn hdata le_rfl hy
  rw [iteratedFDeriv_sub_apply (hcd j).contDiffAt (hcd j').contDiffAt,
    ← dist_eq_norm (T (w j)) (T (w j')), ← hKdef] at hbound
  have h₁ : K * dist (T (w j)) (T (w j')) ≤ K * (c / (K + 1)) :=
    mul_le_mul_of_nonneg_left hlt.le hK0
  have h₂ : K * (c / (K + 1)) < c := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **The critical Sobolev embedding into `W^{l,∞}` sections is not compact.** On a nonempty compact
manifold without boundary of dimension `n ≥ 1`, given by a finite bundle atlas of a Hausdorff
manifold, for a nonzero model fibre and a Haar measure `μ` on `E`, no operator
`W^{n+l,1}(V) → W^{l,∞}(V)` keeping the chart data is compact. -/
theorem not_isCompactOperator_top [T2Space M] {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : SobolevSection A μ 1 (finrank ℝ E + l) →L[ℝ] SobolevSection A μ ∞ l}
    (hT : ∀ w i, A.sectionChartData.chartValueL μ ∞ l i (T w)
      =ᵐ[μ.restrict (A.image i)]
        A.sectionChartData.chartValueL μ 1 (finrank ℝ E + l) i w) :
    ¬ IsCompactOperator T :=
  not_isCompactOperator_top_of_hasExtensionByZero hasExtensionByZero hT

end SobolevSection

end General

/-! ### Surfaces -/

section Planar

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [Nonempty M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Nontrivial F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  {A : FiniteBundleAtlas ℂ M F V} {l : ℕ}

namespace SobolevSection

/-- **Check.** Over a compact surface the critical embedding `W^{2,1}(V) → W^{0,∞}(V) = L^∞(V)`
is a bounded operator that is not compact, while `W^{3,1}(V) → L^∞(V)` is compact. -/
example [T2Space M] :
    (∃ T : SobolevSection A volume 1 2 →L[ℝ] SobolevSection A volume ∞ 0,
      ¬ IsCompactOperator T ∧ ∀ w i, A.sectionChartData.chartValueL volume ∞ 0 i (T w)
        =ᵐ[volume.restrict (A.image i)] A.sectionChartData.chartValueL volume 1 2 i w) ∧
    ∃ T : SobolevSection A volume 1 3 →L[ℝ] SobolevSection A volume ∞ 0,
      IsCompactOperator T ∧ ∀ w i, A.sectionChartData.chartValueL volume ∞ 0 i (T w)
        =ᵐ[volume.restrict (A.image i)] A.sectionChartData.chartValueL volume 1 3 i w := by
  -- State the check for the dimension `n = finrank ℝ ℂ`, then specialize to `n = 2`.
  suffices key : ∀ n, n = finrank ℝ ℂ →
      (∃ T : SobolevSection A volume 1 n →L[ℝ] SobolevSection A volume ∞ 0,
        ¬ IsCompactOperator T ∧ ∀ w i, A.sectionChartData.chartValueL volume ∞ 0 i (T w)
          =ᵐ[volume.restrict (A.image i)] A.sectionChartData.chartValueL volume 1 n i w) ∧
      ∃ T : SobolevSection A volume 1 (n + 1) →L[ℝ] SobolevSection A volume ∞ 0,
        IsCompactOperator T ∧ ∀ w i, A.sectionChartData.chartValueL volume ∞ 0 i (T w)
          =ᵐ[volume.restrict (A.image i)] A.sectionChartData.chartValueL volume 1 (n + 1) i w from
    key 2 Complex.finrank_real_complex.symm
  rintro n rfl
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_top_of_finrank_le (A := A) le_rfl 0
  exact ⟨⟨T, not_isCompactOperator_top hT, hT⟩,
    exists_isCompactOperator_top_of_finrank_add_lt (lt_add_one _)⟩

end SobolevSection

end Planar

end TauCeti
