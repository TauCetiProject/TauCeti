/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Holder.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Topology.MetricSpace.Holder

/-!
# Inclusions between the Hölder spaces `C^{k,α}(M)`: lower exponent and lower order

Let `A` be a compact chart atlas of a manifold `M`. For `β ≤ α`, every element of
`A.CkHolderSpace k α F` lies in `A.CkHolderSpace k β F`: on each piece of the atlas the `k`th
coordinate derivative is bounded by the `C^{k,α}` norm, so its values differ by at most twice that
norm, which is its Hölder bound of exponent `0`; interpolating with its `α`-Hölder bound
(Mathlib's `HolderWith.of_le_of_le`) makes it `β`-Hölder with constant `max (2 ‖f‖) [D^k f]_α`.
The inclusion is a continuous linear map of norm at most `2 N + 1`, for `N` the number of pieces
(`TauCeti.CompactChartAtlas.CkHolderSpace.norm_inclusionL_le`). This is the piecewise form of
the Euclidean inclusion `TauCeti.HolderSpace.inclusionL`.

One derivative pays for any exponent at most one: over `ℝ` or `ℂ`, every element of
`A.CkHolderSpace k α F` lies in `A.CkHolderSpace k' β F` whenever `k' ≤ k`, `β ≤ 1` and
`k' + β ≤ k + α`. For `k' = k` this is the inclusion above, and for `k' < k` the exponents play no
role: in a chart, the `k'`th coordinate derivative of a `C^{k'+1}` map is `C^1` on the extended
chart target, whose intersection with a small ball is convex, so it is locally Lipschitz
(`ContMDiffMap.locallyLipschitz_chartIteratedFDeriv`); on the compact pieces it is then Lipschitz,
by a Lebesgue-number argument, and so `β`-Hölder. The pieces need not be convex. Both spaces are
Banach when the model space is locally compact and `F` complete, and evaluation at points is
continuous on both, so the closed graph theorem makes the inclusion continuous
(`TauCeti.CompactChartAtlas.CkHolderSpace.inclusionOrderL`).

For `β < α`, the norms of `C^{k,β}(M, F)` and of the finite-atlas `C^k` space define the same
convergence on bounded subsets of `C^{k,α}(M, F)`
(`TauCeti.CompactChartAtlas.CkHolderSpace.tendsto_inclusionL_iff_tendsto_finiteAtlasSeminorm`).
On a piece, the `k`th coordinate derivatives of the differences with the limit are `α`-Hölder with
a common constant and tend to zero uniformly, so their `β`-Hölder seminorms tend to zero
(`TendstoUniformlyOn.eventually_holderOnWith`). A limit in the finite-atlas `C^k` norm of a
bounded family lies in `C^{k,α}(M, F)`, since Hölder bounds pass to pointwise limits
(`TauCeti.CompactChartAtlas.CkHolderSpace.exists_toContMDiffMap_eq_and_tendsto_inclusionL`).
So a subsequence of a bounded family that converges in the finite-atlas `C^k` norm (for
instance one obtained from the Arzelà–Ascoli theorem on the pieces, for finite-dimensional `F`)
also converges in `C^{k,β}(M, F)`.

## Main definitions

* `TauCeti.CompactChartAtlas.CkHolderSpace.inclusionL`: the inclusion
  `C^{k,α}(M, F) → C^{k,β}(M, F)` for `β ≤ α`.
* `TauCeti.CompactChartAtlas.CkHolderSpace.inclusionOrderL`: the inclusion
  `C^{k,α}(M, F) → C^{k',β}(M, F)` for `k' ≤ k`, `β ≤ 1` and `k' + β ≤ k + α`.

## Main results

* `TauCeti.CompactChartAtlas.CkHolderSpace.holderWith_restrict_chartIteratedFDeriv_of_le`: the `k`th
  coordinate derivative of an element of `C^{k,α}(M, F)` is `β`-Hölder on each piece.
* `TauCeti.CompactChartAtlas.CkHolderSpace.norm_inclusionL_le`: the inclusion has norm at most
  `2 N + 1`.
* `TauCeti.CompactChartAtlas.CkHolderSpace.inclusionL_injective`: the inclusion is injective.
* `TauCeti.CompactChartAtlas.CkHolderSpace.tendsto_inclusionL_iff_tendsto_finiteAtlasSeminorm`:
  for `β < α`, a bounded family converges in `C^{k,β}(M, F)` exactly when it converges in the
  finite-atlas `C^k` norm.
* `TauCeti.CompactChartAtlas.CkHolderSpace.exists_toContMDiffMap_eq_and_tendsto_inclusionL`: the
  finite-atlas `C^k` limit of a bounded family lies in `C^{k,α}(M, F)`, and the family converges
  to it in `C^{k,β}(M, F)` for `β < α`.
* `ContMDiffMap.memChartHolder_of_contMDiff_of_isCompact`: the `k`th coordinate derivative of a
  `C^{k+1}` map is `β`-Hölder on every compact subset of a chart target, for `β ≤ 1`.

## References

* M. Taylor, *Partial Differential Equations III*, Chapter 13, for Hölder spaces on compact
  manifolds defined through finitely many charts.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 6.33, for the Euclidean inclusions.
-/

public section

open Set Filter Topology
open scoped Manifold NNReal

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} [IsManifold I n M] {k : ℕ}

/-- Over `ℝ` or `ℂ`, the `k`th coordinate derivative of a `C^{k+1}` map is locally Lipschitz on
the extended chart target: near each point the target is a convex set, the intersection of a ball
with the range of the model, on which this derivative is `C^1`. -/
theorem locallyLipschitz_chartIteratedFDeriv [IsManifold I (k + 1 : ℕ) M]
    (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (hf : ContMDiff I 𝓘(𝕜, F) (k + 1 : ℕ) f) (x : M) (hk : k ≤ n) :
    LocallyLipschitz (chartIteratedFDeriv f x k hk) := by
  let := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ (E [×k]→L[𝕜] F) := NormedSpace.restrictScalars ℝ 𝕜 _
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 (E [×k]→L[𝕜] F) := .restrictScalars ℝ 𝕜 _
  set T := (extChartAt I x).target
  have hT : UniqueDiffOn 𝕜 T := uniqueDiffOn_extChartAt_target x
  have hf' : ContDiffOn 𝕜 (k + 1 : ℕ) (f ∘ (extChartAt I x).symm) T :=
    contDiffOn_comp_extend_symm (⟨f, hf⟩ : C^(k + 1 : ℕ)⟮I, M; 𝓘(𝕜, F), F⟯)
      (IsManifold.chart_mem_maximalAtlas x)
  set g := iteratedFDerivWithin 𝕜 k (f ∘ (extChartAt I x).symm) T
  -- The `k`th derivative is `C^1` on the target.
  have hg : ContDiffOn 𝕜 1 g T := fun z hz ↦
    (hf' z hz).iteratedFDerivWithin_right hT (by rw [add_comm]; norm_cast) hz
  intro z
  obtain ⟨s, hsT, hs, hsn⟩ :=
    TauCeti.exists_convex_subset_mem_nhdsWithin_extChartAt_target z.property
  obtain ⟨L, t, ht, hL⟩ := ((hg.mono hsT).restrict_scalars ℝ).locallyLipschitzOn hs
    (mem_of_mem_nhdsWithin z.property hsn)
  refine ⟨L, Subtype.val ⁻¹' t, preimage_coe_mem_nhds_subtype.2 (nhdsWithin_le_of_mem hsn ht),
    fun a ha b hb ↦ ?_⟩
  rw [chartIteratedFDeriv_self_target_apply, chartIteratedFDeriv_self_target_apply,
    Subtype.edist_eq]
  exact hL ha hb

/-- **Hölder bounds from one more derivative.** Over `ℝ` or `ℂ` and for `β ≤ 1`, the
`k`th coordinate derivative of a `C^{k+1}` map is `β`-Hölder on every compact subset of a chart
target. The compact set need not be convex. -/
theorem memChartHolder_of_contMDiff_of_isCompact [IsManifold I (k + 1 : ℕ) M] {β : ℝ≥0}
    (hβ : β ≤ 1) (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (hf : ContMDiff I 𝓘(𝕜, F) (k + 1 : ℕ) f) (x : M)
    {K : Set (extChartAt I x).target} (hK : IsCompact K) (hk : k ≤ n) :
    MemChartHolder x K k hk β f := by
  obtain ⟨C, hC⟩ := ((locallyLipschitz_chartIteratedFDeriv f hf x hk).locallyLipschitzOn
    (s := univ)).exists_holderOnWith_of_isCompact hβ hK (subset_univ K)
  exact .of_holderOnWith hC

end ContMDiffMap

namespace TauCeti.CompactChartAtlas.CkHolderSpace

section Exponent

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : CompactChartAtlas I M} {k : ℕ} {α β : ℝ≥0}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [IsManifold I k M]

/-- For `β ≤ α`, the `k`th coordinate derivative of an element `f` of `C^{k,α}(M, F)` is
`β`-Hölder on each piece of the atlas, with constant `max (2 ‖f‖) [D^k f]_α`: nearby points are
controlled by the `α`-Hölder bound and distant ones by the bound `‖f‖` on the derivative. -/
theorem holderWith_restrict_chartIteratedFDeriv_of_le (hβα : β ≤ α) (f : A.CkHolderSpace k α F)
    (i : A.ι) :
    HolderWith (max (2 * ‖f‖₊) (ContMDiffMap.chartHolderNorm (A.center i) (A.piece i) k le_rfl α
        (toContMDiffMap A k α F f))) β
      ⇑((ContMDiffMap.chartIteratedFDeriv (toContMDiffMap A k α F f) (A.center i) k
        le_rfl).restrict (A.piece i)) := by
  rw [ContMDiffMap.chartHolderNorm_def]
  exact (holderWith_zero_of_nnnorm_le fun z ↦ NNReal.coe_le_coe.1
    (norm_chartIteratedFDeriv_le f i le_rfl z.property)).of_le_of_le
      (ContMDiffMap.memChartHolder_iff.1 (memChartHolder f i)).holderWith zero_le hβα

/-- For `β ≤ α`, the `β`-Hölder seminorm of the `k`th coordinate derivative of an element `f` of
`C^{k,α}(M, F)` on a piece is at most `2 ‖f‖ + [D^k f]_α`. -/
private theorem chartHolderNorm_le_of_le (hβα : β ≤ α) (f : A.CkHolderSpace k α F) (i : A.ι) :
    (ContMDiffMap.chartHolderNorm (A.center i) (A.piece i) k le_rfl β
        (toContMDiffMap A k α F f) : ℝ) ≤
      2 * ‖f‖ + ContMDiffMap.chartHolderNorm (A.center i) (A.piece i) k le_rfl α
        (toContMDiffMap A k α F f) := by
  have h := NNReal.coe_le_coe.2
    (holderWith_restrict_chartIteratedFDeriv_of_le hβα f i).nnholderNorm_le
  push_cast at h
  rw [ContMDiffMap.chartHolderNorm_def]
  exact h.trans (max_le_add_of_nonneg (by positivity) (NNReal.coe_nonneg _))

variable (A k F) in
/-- **The inclusion of Hölder spaces on a compact manifold.** For `β ≤ α`, every element of
`C^{k,α}(M, F)` lies in `C^{k,β}(M, F)`, and the inclusion is a continuous linear map of norm at
most `2 N + 1`, for `N` the number of pieces of the atlas
(`TauCeti.CompactChartAtlas.CkHolderSpace.norm_inclusionL_le`). -/
noncomputable def inclusionL (hβα : β ≤ α) : A.CkHolderSpace k α F →L[𝕜] A.CkHolderSpace k β F :=
  LinearMap.mkContinuous
    { toFun f := mk (toContMDiffMap A k α F f) fun i ↦
        ContMDiffMap.memChartHolder_iff.2 ⟨_, holderWith_restrict_chartIteratedFDeriv_of_le hβα f i⟩
      map_add' _ _ := ext fun _ ↦ by simp
      map_smul' _ _ := ext fun _ ↦ by simp }
    (2 * Fintype.card A.ι + 1) fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_def, toContMDiffMap_mk]
      have hf := norm_def f
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ chartHolderNorm_le_of_le hβα f i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      linarith

@[simp]
theorem coe_inclusionL (hβα : β ≤ α) (f : A.CkHolderSpace k α F) :
    ⇑(inclusionL A k F hβα f) = f := by
  simp [inclusionL]

@[simp]
theorem toContMDiffMap_inclusionL (hβα : β ≤ α) (f : A.CkHolderSpace k α F) :
    toContMDiffMap A k β F (inclusionL A k F hβα f) = toContMDiffMap A k α F f := by
  simp [inclusionL]

/-- The inclusion of Hölder spaces sends a constant map to the same constant map. -/
@[simp]
theorem inclusionL_const (hβα : β ≤ α) (v : F) :
    inclusionL A k F hβα (const A k α v) = const A k β v :=
  ext fun _ ↦ by simp

/-- The inclusion of Hölder spaces has norm at most `2 N + 1`, for `N` the number of pieces of the
atlas. -/
theorem norm_inclusionL_le (hβα : β ≤ α) :
    ‖inclusionL A k F hβα‖ ≤ 2 * Fintype.card A.ι + 1 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The inclusion of Hölder spaces is injective. -/
theorem inclusionL_injective (hβα : β ≤ α) : Function.Injective (inclusionL A k F hβα) :=
  fun f g h ↦ ext fun y ↦ by
    simpa using congrArg (fun g : A.CkHolderSpace k β F ↦ g y) h

/-- The inclusion for equal exponents is the identity. -/
@[simp]
theorem inclusionL_refl : inclusionL A k F (le_refl α) = ContinuousLinearMap.id 𝕜 _ :=
  ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ by simp

/-- Inclusions of Hölder spaces compose. -/
theorem inclusionL_comp_inclusionL {γ : ℝ≥0} (hγβ : γ ≤ β) (hβα : β ≤ α) :
    (inclusionL A k F hγβ).comp (inclusionL A k F hβα) = inclusionL A k F (hγβ.trans hβα) :=
  ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ by simp

/-- For `β < α`, the `β`-Hölder seminorms on a piece of the differences of a family eventually
bounded in `C^{k,α}(M, F)` and an element `f` tend to zero when the differences tend to zero in
the finite-atlas `C^k` norm. -/
private theorem tendsto_chartHolderNorm_sub (hβα : β < α) {ι : Type*} {l : Filter ι}
    {u : ι → A.CkHolderSpace k α F} {f : A.CkHolderSpace k α F} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖u i‖ ≤ C)
    (hu : Tendsto (fun i ↦ ContMDiffMap.finiteAtlasSeminorm A.center A.piece k le_rfl
      (toContMDiffMap A k α F (u i - f))) l (𝓝 0)) (j : A.ι) :
    Tendsto (fun i ↦ (ContMDiffMap.chartHolderNorm (A.center j) (A.piece j) k le_rfl β
      (toContMDiffMap A k α F (u i - f)) : ℝ)) l (𝓝 0) := by
  -- The `k`th coordinate derivatives of the differences tend to zero uniformly on the piece.
  have hunif : TendstoUniformlyOn (fun i ↦ ⇑(ContMDiffMap.chartIteratedFDeriv
      (toContMDiffMap A k α F (u i - f)) (A.center j) k le_rfl)) 0 l (A.piece j) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun D hD ↦ ?_
    filter_upwards [(tendsto_order.1 hu).2 D hD] with i hi z hz
    rw [Pi.zero_apply, dist_zero_left]
    exact ((ContMDiffMap.finiteAtlasSeminorm_le_iff A.center A.piece k le_rfl _
      (apply_nonneg _ _)).1 le_rfl j k le_rfl z hz).trans_lt hi
  -- They are `α`-Hölder on the piece with the common constant `C + ‖f‖`.
  have hHolder : ∀ᶠ i in l, HolderOnWith (C + ‖f‖).toNNReal α (ContMDiffMap.chartIteratedFDeriv
      (toContMDiffMap A k α F (u i - f)) (A.center j) k le_rfl) (A.piece j) := by
    filter_upwards [hC] with i hi
    refine HolderOnWith.of_dist_le fun z hz w hw ↦ ?_
    rw [dist_eq_norm]
    refine (norm_chartIteratedFDeriv_sub_le (u i - f) j hz hw).trans ?_
    gcongr
    exact (norm_sub_le _ _).trans ((add_le_add_left hi _).trans (Real.le_coe_toNNReal _))
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [TendstoUniformlyOn.eventually_holderOnWith hunif hHolder hβα
    (ε := (ε / 2).toNNReal) (Real.toNNReal_pos.2 (half_pos hε))] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
  refine (NNReal.coe_le_coe.2 (ContMDiffMap.chartHolderNorm_le_of_holderOnWith hi)).trans_lt ?_
  rw [Real.coe_toNNReal _ (half_pos hε).le]
  exact half_lt_self hε

/-- **Convergence in lower Hölder exponents on a compact manifold.** For `β < α`, a family which is
eventually bounded in `C^{k,α}(M, F)` converges to `f` in `C^{k,β}(M, F)` exactly when the
underlying `C^k` maps converge to that of `f` in the finite-atlas `C^k` norm. Only the
convergence in `C^{k,β}(M, F)` uses the bound in `C^{k,α}(M, F)`; for `β = α` it fails even for
bounded families, such as the translates of a function with an `α`-cusp on the circle. -/
theorem tendsto_inclusionL_iff_tendsto_finiteAtlasSeminorm (hβα : β < α) {ι : Type*}
    {l : Filter ι} {u : ι → A.CkHolderSpace k α F} {f : A.CkHolderSpace k α F} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖u i‖ ≤ C) :
    Tendsto (fun i ↦ inclusionL A k F hβα.le (u i)) l (𝓝 (inclusionL A k F hβα.le f)) ↔
      Tendsto (fun i ↦ ContMDiffMap.finiteAtlasSeminorm A.center A.piece k le_rfl
        (toContMDiffMap A k α F (u i) - toContMDiffMap A k α F f)) l (𝓝 0) := by
  -- The `C^{k,β}` norm of a difference is its finite-atlas `C^k` norm plus its `β`-Hölder
  -- seminorms on the pieces.
  have hnorm (i : ι) : ‖inclusionL A k F hβα.le (u i) - inclusionL A k F hβα.le f‖ =
      ContMDiffMap.finiteAtlasSeminorm A.center A.piece k le_rfl
        (toContMDiffMap A k α F (u i) - toContMDiffMap A k α F f) +
      ∑ j, (ContMDiffMap.chartHolderNorm (A.center j) (A.piece j) k le_rfl β
        (toContMDiffMap A k α F (u i - f)) : ℝ) := by
    rw [← map_sub, norm_def, toContMDiffMap_inclusionL, map_sub]
  rw [tendsto_iff_norm_sub_tendsto_zero, funext hnorm]
  constructor
  · refine fun h ↦ squeeze_zero (fun _ ↦ apply_nonneg _ _) (fun i ↦ ?_) h
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
  · intro hu
    have hu' : Tendsto (fun i ↦ ContMDiffMap.finiteAtlasSeminorm A.center A.piece k le_rfl
        (toContMDiffMap A k α F (u i - f))) l (𝓝 0) := by
      simpa only [map_sub] using hu
    simpa using hu.add (tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_chartHolderNorm_sub hβα hC hu' j)

/-- **Limits of bounded families lie in the Hölder space.** For `β < α`, if a family which is
eventually bounded in `C^{k,α}(M, F)` converges in the finite-atlas `C^k` norm to a `C^k` map `g`,
then `g` lies in `C^{k,α}(M, F)` and the family converges to it in `C^{k,β}(M, F)`. -/
theorem exists_toContMDiffMap_eq_and_tendsto_inclusionL (hβα : β < α) {ι : Type*}
    {l : Filter ι} [l.NeBot] {u : ι → A.CkHolderSpace k α F} {g : C^k⟮I, M; 𝓘(𝕜, F), F⟯}
    {C : ℝ} (hC : ∀ᶠ i in l, ‖u i‖ ≤ C)
    (hg : Tendsto (fun i ↦ ContMDiffMap.finiteAtlasSeminorm A.center A.piece k le_rfl
      (toContMDiffMap A k α F (u i) - g)) l (𝓝 0)) :
    ∃ f : A.CkHolderSpace k α F, toContMDiffMap A k α F f = g ∧
      Tendsto (fun i ↦ inclusionL A k F hβα.le (u i)) l (𝓝 (inclusionL A k F hβα.le f)) := by
  have hmem (j : A.ι) : ContMDiffMap.MemChartHolder (A.center j) (A.piece j) k le_rfl α g := by
    refine ContMDiffMap.MemChartHolder.of_tendsto (C := C.toNNReal)
      (fun z hz ↦ ContMDiffMap.tendsto_chartIteratedFDeriv_of_tendsto_finiteAtlasSeminorm hg j
        le_rfl hz) (.of_forall fun i ↦ memChartHolder (u i) j) ?_
    filter_upwards [hC] with i hi
    rw [← NNReal.coe_le_coe]
    exact (chartHolderNorm_le_norm (u i) j).trans (hi.trans (Real.le_coe_toNNReal _))
  refine ⟨mk g hmem, toContMDiffMap_mk g hmem, ?_⟩
  rw [tendsto_inclusionL_iff_tendsto_finiteAtlasSeminorm hβα hC, toContMDiffMap_mk]
  exact hg

end Exponent

section Order

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : CompactChartAtlas I M} {k k' : ℕ} {α β : ℝ≥0}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [IsManifold I k M] [IsManifold I k' M]

omit [IsRCLikeNormedField 𝕜] [IsManifold I k' M] in
/-- The underlying `C^k'` map of an element of `C^{k,α}(M, F)`, for `k' ≤ k`. -/
private noncomputable def toContMDiffMapOfLE (hk : k' ≤ k) (f : A.CkHolderSpace k α F) :
    C^k'⟮I, M; 𝓘(𝕜, F), F⟯ :=
  ⟨f, f.contMDiff.of_le (Nat.cast_le.mpr hk)⟩

omit [IsRCLikeNormedField 𝕜] [IsManifold I k' M] in
private theorem coe_toContMDiffMapOfLE (hk : k' ≤ k) (f : A.CkHolderSpace k α F) :
    ⇑(toContMDiffMapOfLE hk f) = f :=
  rfl

omit [IsRCLikeNormedField 𝕜] in
private theorem toContMDiffMapOfLE_refl (f : A.CkHolderSpace k α F) :
    toContMDiffMapOfLE le_rfl f = toContMDiffMap A k α F f :=
  DFunLike.coe_injective <| by rw [coe_toContMDiffMapOfLE, coe_toContMDiffMap]

/-- For `k' ≤ k`, `β ≤ 1` and `k' + β ≤ k + α`, the `k'`th coordinate derivatives of an element of
`C^{k,α}(M, F)` are `β`-Hölder on the pieces of the atlas. -/
private theorem memChartHolder_of_order_le (hk : k' ≤ k) (hβ : β ≤ 1)
    (h : (k' : ℝ≥0) + β ≤ k + α) (f : A.CkHolderSpace k α F) (i : A.ι) :
    ContMDiffMap.MemChartHolder (A.center i) (A.piece i) k' le_rfl β
      (toContMDiffMapOfLE hk f) := by
  obtain rfl | hlt := hk.eq_or_lt
  · rw [toContMDiffMapOfLE_refl]
    exact ContMDiffMap.memChartHolder_iff.2
      ⟨_, holderWith_restrict_chartIteratedFDeriv_of_le (by simpa using h) f i⟩
  · have hk1 : ((k' + 1 : ℕ) : WithTop ℕ∞) ≤ k := Nat.cast_le.mpr hlt
    have : IsManifold I (k' + 1 : ℕ) M := .of_le hk1
    have hf : ContMDiff I 𝓘(𝕜, F) (k' + 1 : ℕ) (toContMDiffMapOfLE hk f) := by
      simpa only [coe_toContMDiffMapOfLE] using f.contMDiff.of_le hk1
    exact ContMDiffMap.memChartHolder_of_contMDiff_of_isCompact hβ _ hf _ (A.piece i).isCompact
      le_rfl

variable (A F) in
/-- For `k' ≤ k`, `β ≤ 1` and `k' + β ≤ k + α`, the inclusion `C^{k,α}(M, F) → C^{k',β}(M, F)`, as
a linear map. -/
noncomputable def inclusionOrderLinearMap (hk : k' ≤ k) (hβ : β ≤ 1)
    (h : (k' : ℝ≥0) + β ≤ k + α) : A.CkHolderSpace k α F →ₗ[𝕜] A.CkHolderSpace k' β F where
  toFun f := mk (toContMDiffMapOfLE hk f) (memChartHolder_of_order_le hk hβ h f)
  map_add' _ _ := ext fun _ ↦ by simp [coe_toContMDiffMapOfLE]
  map_smul' _ _ := ext fun _ ↦ by simp [coe_toContMDiffMapOfLE]

@[simp]
theorem coe_inclusionOrderLinearMap (hk : k' ≤ k) (hβ : β ≤ 1) (h : (k' : ℝ≥0) + β ≤ k + α)
    (f : A.CkHolderSpace k α F) : ⇑(inclusionOrderLinearMap A F hk hβ h f) = f :=
  coe_mk _ _

variable [LocallyCompactSpace E] [CompleteSpace F]

/-- When the model space is locally compact and `F` is complete, the inclusion
`C^{k,α}(M, F) → C^{k',β}(M, F)` is continuous, by the closed graph theorem. -/
theorem continuous_inclusionOrderLinearMap (hk : k' ≤ k) (hβ : β ≤ 1)
    (h : (k' : ℝ≥0) + β ≤ k + α) : Continuous (inclusionOrderLinearMap A F hk hβ h) :=
  continuous_of_coe_eq _ (coe_inclusionOrderLinearMap hk hβ h)

variable (A F) in
/-- **Inclusions between Hölder spaces of different orders.** Over `ℝ` or `ℂ`, when the model
space is locally compact and `F` is complete, every element of `C^{k,α}(M, F)` lies in
`C^{k',β}(M, F)` whenever `k' ≤ k`, `β ≤ 1` and `k' + β ≤ k + α`, and the inclusion is a continuous
linear map. -/
noncomputable def inclusionOrderL (hk : k' ≤ k) (hβ : β ≤ 1) (h : (k' : ℝ≥0) + β ≤ k + α) :
    A.CkHolderSpace k α F →L[𝕜] A.CkHolderSpace k' β F :=
  ⟨inclusionOrderLinearMap A F hk hβ h, continuous_inclusionOrderLinearMap hk hβ h⟩

@[simp]
theorem coe_inclusionOrderL (hk : k' ≤ k) (hβ : β ≤ 1) (h : (k' : ℝ≥0) + β ≤ k + α)
    (f : A.CkHolderSpace k α F) : ⇑(inclusionOrderL A F hk hβ h f) = f :=
  coe_inclusionOrderLinearMap hk hβ h f

/-- An inclusion of Hölder spaces of different orders sends a constant map to the same constant
map. -/
@[simp]
theorem inclusionOrderL_const (hk : k' ≤ k) (hβ : β ≤ 1) (h : (k' : ℝ≥0) + β ≤ k + α) (v : F) :
    inclusionOrderL A F hk hβ h (const A k α v) = const A k' β v :=
  ext fun _ ↦ by simp

/-- The inclusion `C^{k,α}(M, F) → C^{k',β}(M, F)` is injective. -/
theorem inclusionOrderL_injective (hk : k' ≤ k) (hβ : β ≤ 1) (h : (k' : ℝ≥0) + β ≤ k + α) :
    Function.Injective (inclusionOrderL A F hk hβ h) :=
  fun f g hfg ↦ ext fun y ↦ by
    simpa using congrArg (fun g : A.CkHolderSpace k' β F ↦ g y) hfg

/-- At equal orders, the inclusion is the inclusion lowering the exponent. -/
theorem inclusionOrderL_eq_inclusionL (hβ : β ≤ 1) (hβα : β ≤ α) :
    inclusionOrderL A F (le_refl k) hβ (by gcongr) = inclusionL A k F hβα :=
  ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ by simp

/-- An inclusion of Hölder spaces of different orders followed by an inclusion lowering the exponent
is an inclusion of Hölder spaces of different orders. -/
theorem inclusionL_comp_inclusionOrderL {γ : ℝ≥0} (hγβ : γ ≤ β) (hk : k' ≤ k) (hβ : β ≤ 1)
    (h : (k' : ℝ≥0) + β ≤ k + α) :
    (inclusionL A k' F hγβ).comp (inclusionOrderL A F hk hβ h) =
      inclusionOrderL A F hk (hγβ.trans hβ) ((add_le_add_right hγβ _).trans h) :=
  ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ by simp

/-- An inclusion lowering the exponent followed by an inclusion of Hölder spaces of different orders
is an inclusion of Hölder spaces of different orders. The exponents of the first inclusion may
exceed one. -/
theorem inclusionOrderL_comp_inclusionL {γ : ℝ≥0} (hγα : γ ≤ α) (hk : k' ≤ k) (hβ : β ≤ 1)
    (h : (k' : ℝ≥0) + β ≤ k + γ) :
    (inclusionOrderL A F hk hβ h).comp (inclusionL A k F hγα) =
      inclusionOrderL A F hk hβ (h.trans (add_le_add_right hγα _)) :=
  ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ by simp

/-- Inclusions between Hölder spaces of different orders compose. -/
theorem inclusionOrderL_comp_inclusionOrderL {l : ℕ} {γ : ℝ≥0} [IsManifold I l M]
    (hl : l ≤ k') (hγ : γ ≤ 1) (h' : (l : ℝ≥0) + γ ≤ k' + β)
    (hk : k' ≤ k) (hβ : β ≤ 1) (h : (k' : ℝ≥0) + β ≤ k + α) :
    (inclusionOrderL A F hl hγ h').comp (inclusionOrderL A F hk hβ h) =
      inclusionOrderL A F (hl.trans hk) hγ (h'.trans h) :=
  ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ by simp

end Order

end TauCeti.CompactChartAtlas.CkHolderSpace
