/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AEZeroOff
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CriticalEmbedding.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HolderEmbedding
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Concentration
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The critical Sobolev embedding of sections into `Cˡ` sections

Let `M` be a compact smooth manifold without boundary, given by a finite bundle atlas `A` of a
manifold modelled on a real inner product space `E` of finite dimension `n`, and let `V → M` be a
smooth real vector bundle with finite-dimensional model fibre `F`. In the critical case `p = 1`,
`k = n + l` of the Sobolev embedding, every element of `W^{n+l,1}(V)` has a continuous
representative whose chart expressions are `Cˡ`
(`TauCeti.SobolevSection.contDiffOn_coord_toSection_of_finrank_le`). This file turns this into a
bounded operator into `Cˡ` sections, and shows that it is compact above the critical order but not
at it (Adams–Fournier, Theorem 4.12, Part I, Case A, and Theorem 6.3).

The space of `Cˡ` sections is the Hölder space `C^{l,0}(V)` of `TauCeti.HolderSection B l 0`, for
any finite bundle atlas `B`: its elements are the sections whose readings in the charts of `B` have
bounded derivatives through order `l` on the chart images, and its norm, the sum of the supremum
norms of these derivatives and of the oscillation of the `l`-th one, is equivalent to the `Cˡ`
norm, since the oscillation is at most twice the supremum norm.

* **Boundedness.** If `n ≤ k`, the continuous representative of every element of `W^{k+l,1}(V)` is
  of class `C^{l,0}` in the charts of every finite bundle atlas `B`
  (`TauCeti.SobolevSection.memHolderSection_toSection_of_finrank_le`). With
  `TauCeti.SobolevSection.toHolderSectionL` this is a bounded operator
  `W^{k+l,1}(V) → C^{l,0}(V)`; for `l = 0` it is the critical embedding `W^{n,1}(V) → C⁰(V)`.
* **Compactness above the critical order.** If `n + l < k`, the operator
  `W^{k,1}(V) → C^{l,0}(V)` is compact
  (`TauCeti.SobolevSection.isCompactOperator_toHolderSectionL_of_finrank_add_lt`): it factors
  through the compact Rellich inclusion `W^{k,1}(V) → W^{n+l,1}(V)`
  (`TauCeti.SobolevSection.isCompactOperator_lowerOrdersL`) followed by the bounded critical
  operator of order `n + l`.
* **Failure of compactness at the critical order.** The operator `W^{n+l,1}(V) → C^{l,0}(V)` is not
  compact for a nonempty manifold of positive dimension and a nonzero fibre, assuming extension by
  zero from one chart at order `n + l`
  (`TauCeti.SobolevSection.not_isCompactOperator_toHolderSectionL_of_hasExtensionByZero`). This
  holds for smooth bundles over compact Hausdorff manifolds in every dimension
  (`TauCeti.SobolevSection.hasExtensionByZero`), so the operator is never compact there
  (`TauCeti.SobolevSection.not_isCompactOperator_toHolderSectionL`). The concentrating bumps of
  `TauCeti.SobolevSection.exists_seq_norm_le_and_le_norm_iteratedFDeriv_sub_of_hasExtensionByZero`
  form a bounded sequence in `W^{n+l,1}(V)` whose chart readings have pairwise uniformly separated
  `l`-th derivatives, and the `C^{l,0}` norm in the charts of `A` controls these derivatives; the
  norms of two atlases are equivalent (`TauCeti.HolderSection.atlasEquiv`).

## Main results

* `TauCeti.SobolevSection.memHolderSection_toSection_of_finrank_le`: continuous representatives
  in `W^{k+l,1}(V)`, `n ≤ k`, are of class `C^{l,0}`.
* `TauCeti.SobolevSection.isCompactOperator_toHolderSectionL_of_finrank_add_lt`: the operator
  `W^{k,1}(V) → C^{l,0}(V)` is compact for `n + l < k`.
* `TauCeti.SobolevSection.not_isCompactOperator_toHolderSectionL_of_hasExtensionByZero` and
  `TauCeti.SobolevSection.not_isCompactOperator_toHolderSectionL`: the critical
  operator `W^{n+l,1}(V) → C^{l,0}(V)` is not compact, under extension by zero and over every
  compact Hausdorff base of positive dimension.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.12, Part I, Case A (the critical embedding `W^{m,1} → C_B` for `m = n`), and
  Theorem 6.3 together with the remarks following it (compactness requires a strict margin).
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), Theorem 2.21
  (the Sobolev embeddings on compact manifolds).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} (B : FiniteBundleAtlas E M F V) {k l : ℕ}

namespace SobolevSection

/-- **The critical Sobolev embedding into `Cˡ` sections.** If `M` has dimension `n ≤ k`, the
continuous representative of every element of `W^{k+l,1}(V)` is of class `C^{l,0}` in the charts of
every finite bundle atlas `B`: its readings and their derivatives through order `l` are bounded on
the chart images. With `TauCeti.SobolevSection.toHolderSectionL` this is a bounded operator
`W^{k+l,1}(V) → C^{l,0}(V)`. -/
theorem memHolderSection_toSection_of_finrank_le (hk : finrank ℝ E ≤ k) (l : ℕ)
    (w : SobolevSection A volume 1 (k + l)) : B.MemHolderSection l 0 (toSection w) :=
  A.memHolderSection_of_forall_contDiffOn (n := ∞) B (mod_cast le_top)
    (contDiffOn_coord_toSection_of_finrank_le hk l w)

/-- **Compactness of the Sobolev embedding into `Cˡ` sections above the critical order.** On a
compact manifold without boundary of dimension `n`, given by a finite bundle atlas of a Hausdorff
manifold, if `n + l < k`, then the operator `W^{k,1}(V) → C^{l,0}(V)` taking continuous
representatives is compact. -/
theorem isCompactOperator_toHolderSectionL_of_finrank_add_lt [T2Space M]
    (hk : finrank ℝ E + l < k) (h : HasContinuousRepresentatives A volume 1 k)
    (hs : ∀ w : SobolevSection A volume 1 k, B.MemHolderSection l 0 (toSection w)) :
    IsCompactOperator (toHolderSectionL B h hs) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = finrank ℝ E + l + (d + 1) := ⟨k - (finrank ℝ E + l) - 1, by omega⟩
  -- The operator factors through the compact Rellich inclusion into `W^{n+l,1}(V)`.
  have h₀ : HasContinuousRepresentatives A volume 1 (finrank ℝ E + l) :=
    .of_finrank_le le_self_add
  convert (isCompactOperator_lowerOrdersL A volume 1 (finrank ℝ E + l) d).clm_comp
    (toHolderSectionL B h₀ (memHolderSection_toSection_of_finrank_le B le_rfl l)) using 1
  funext w
  refine HolderSection.ext ?_
  rw [Function.comp_apply, toSection_toHolderSectionL,
    toSection_toHolderSectionL]
  exact toSection_eq_of_chartValueL_ae_eq h₀
    (fun i ↦ .of_eq (by rw [SectionChartData.chartValueL_lowerOrdersL])) |>.symm

variable [Nonempty M] [Nontrivial E] [Nontrivial F]

/-- **The critical Sobolev embedding into `Cˡ` sections is not compact.** Let `M` be nonempty of
dimension `n ≥ 1`, let `V` have a nonzero model fibre, and assume extension by zero from one chart
of `A` at order `n + l`. Then the operator `W^{n+l,1}(V) → C^{l,0}(V)` taking continuous
representatives is not compact. -/
theorem not_isCompactOperator_toHolderSectionL_of_hasExtensionByZero
    (hext : HasExtensionByZero A volume 1 (finrank ℝ E + l))
    (h : HasContinuousRepresentatives A volume 1 (finrank ℝ E + l))
    (hs : ∀ w : SobolevSection A volume 1 (finrank ℝ E + l),
      B.MemHolderSection l 0 (toSection w)) :
    ¬ IsCompactOperator (toHolderSectionL B h hs) := by
  intro hK
  -- Read the operator in the charts of `A`, through the isomorphism of the two `C^{l,0}` spaces.
  set T := (HolderSection.atlasEquiv (n := ∞) B A l 0 zero_le_one (mod_cast le_top) :
    HolderSection B l 0 →L[ℝ] HolderSection A l 0).comp (toHolderSectionL B h hs)
  have hT : IsCompactOperator T := hK.clm_comp _
  -- The chart component `c w` of `T w` in a chart `i` whose image is nonempty is the reading of
  -- the continuous representative of `w`.
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨i, hi⟩ := A.exists_mem_dom x
  let c (w : SobolevSection A volume 1 (finrank ℝ E + l)) : CkHolderSpaceOn l 0 (A.image i) F :=
    (T w : ∀ j : Fin A.n, CkHolderSpaceOn l 0 (A.image j) F) i
  have hc (w : SobolevSection A volume 1 (finrank ℝ E + l)) (y : A.image i) :
      c w y = A.coord i (toSection w) y := by
    rw [← HolderSection.coord_toSection, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, HolderSection.toSection_atlasEquiv,
      toSection_toHolderSectionL]
  obtain ⟨w, g, C, ε, hε, hw, hg, hwg, hsep⟩ :=
    exists_seq_norm_le_and_le_norm_iteratedFDeriv_sub_of_hasExtensionByZero l hext i
      (A.image i).isOpen subset_rfl ⟨_, A.mem_image.2 ⟨x, hi, rfl⟩⟩
  obtain ⟨j, j', hjj', hlt⟩ := hT.exists_dist_lt_of_norm_le hw hε
  obtain ⟨y, hy, hle⟩ := hsep j j' hjj'.ne
  -- On the chart image, the continuous reading of the representative of `w j` is `g j`.
  have hcg (j : ℕ) (z : A.image i) : g j z = c (w j) z :=
    (Measure.eqOn_open_of_ae_eq ((hwg j).symm.trans (chartValueL_ae_eq_coord_toSection h (w j) i))
      (A.image i).isOpen (hg j).continuous.continuousOn
      (A.continuousOn_coord (continuous_toSection h (w j)) i) z.property).trans (hc (w j) z).symm
  -- The `l`-th derivatives of the readings are controlled by the `C^{l,0}` norm of `T`.
  have hbound := (c (w j) - c (w j')).norm_iteratedFDeriv_apply_le (g := g j - g j')
    (fun z ↦ by rw [CkHolderSpaceOn.coe_sub, Pi.sub_apply, Pi.sub_apply, hcg, hcg]) le_rfl
    ⟨y, hy⟩
  rw [iteratedFDeriv_sub_apply ((hg j).of_le (by exact_mod_cast le_top)).contDiffAt
    ((hg j').of_le (by exact_mod_cast le_top)).contDiffAt] at hbound
  have hnorm : ‖c (w j) - c (w j')‖ ≤ dist (T (w j)) (T (w j')) := by
    rw [dist_eq_norm]
    exact HolderSection.norm_component_le (T (w j) - T (w j')) i
  exact (hle.trans (hbound.trans hnorm)).not_gt hlt

/-- **The critical Sobolev embedding into `Cˡ` sections is not compact.** On a nonempty compact
manifold without boundary of dimension `n ≥ 1`, given by a finite bundle atlas of a Hausdorff
manifold, and for a nonzero model fibre, the operator `W^{n+l,1}(V) → C^{l,0}(V)` taking continuous
representatives is not compact. -/
theorem not_isCompactOperator_toHolderSectionL [T2Space M]
    (h : HasContinuousRepresentatives A volume 1 (finrank ℝ E + l))
    (hs : ∀ w : SobolevSection A volume 1 (finrank ℝ E + l),
      B.MemHolderSection l 0 (toSection w)) :
    ¬ IsCompactOperator (toHolderSectionL B h hs) :=
  not_isCompactOperator_toHolderSectionL_of_hasExtensionByZero B hasExtensionByZero h hs

end SobolevSection

/-! ### Surfaces -/

section Planar

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [Nonempty M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Nontrivial F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  {A : FiniteBundleAtlas ℂ M F V} (B : FiniteBundleAtlas ℂ M F V) {l : ℕ}

namespace SobolevSection

/-- **Check.** Over a compact surface the critical embedding `W^{2,1}(V) → C⁰(V)` is a bounded
operator that is not compact, while `W^{3,1}(V) → C⁰(V)` is compact. -/
example [T2Space M] : (∃ T : SobolevSection A volume 1 2 →L[ℝ] HolderSection B 0 0,
      ¬ IsCompactOperator T ∧ ∀ w, HolderSection.toSection (T w) = toSection w) ∧
    ∃ T : SobolevSection A volume 1 3 →L[ℝ] HolderSection B 0 0,
      IsCompactOperator T ∧ ∀ w, HolderSection.toSection (T w) = toSection w := by
  have h2 : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hcr (k : ℕ) (hk : 2 ≤ k) : HasContinuousRepresentatives A volume 1 k :=
    .of_finrank_le (h2 ▸ hk)
  have hmem (k : ℕ) (hk : 2 ≤ k) (w : SobolevSection A volume 1 k) :
      B.MemHolderSection 0 0 (toSection w) :=
    memHolderSection_toSection_of_finrank_le (k := k) B (h2 ▸ hk) 0 w
  refine ⟨⟨toHolderSectionL B (hcr 2 le_rfl) (hmem 2 le_rfl), ?_,
    toSection_toHolderSectionL B _ _⟩,
    toHolderSectionL B (hcr 3 (by norm_num)) (hmem 3 (by norm_num)),
    isCompactOperator_toHolderSectionL_of_finrank_add_lt B (by rw [h2]; norm_num) _ _,
    toSection_toHolderSectionL B _ _⟩
  have := not_isCompactOperator_toHolderSectionL (A := A) (l := 0) B
  rw [h2] at this
  exact this _ _

end SobolevSection

end Planar

end TauCeti
