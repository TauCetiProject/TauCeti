/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Holder.Compact
import TauCeti.Topology.MetricSpace.Holder

/-!
# The spaces `C^r(M)` of real order on a compact manifold

Let `A` be a compact chart atlas of a manifold `M` and `r ≥ 0` a real number. This file defines the
space `C^r(M, F)` as the Hölder space `C^{k,α}(M, F)` of `A` with `k = ⌊r⌋` and `α = r - ⌊r⌋`
(`TauCeti.CompactChartAtlas.CrHolderSpace`). For `β < 1`, this is `C^{k,β}(M, F)` whenever
`r = k + β` (`TauCeti.CompactChartAtlas.CrHolderSpace.equivOfEq`).

For a natural number `r = k` the exponent is zero, and `C^r(M, F)` is the space of all `C^k` maps,
with the topology of the finite-atlas `C^k` norm, which is the weak Whitney topology
(`TauCeti.CompactChartAtlas.CrHolderSpace.equivContMDiffMap`): a `0`-Hölder bound on a compact
piece is a bound on the oscillation, so the norm of `C^{k,0}(M, F)` is at least the finite-atlas
`C^k` norm and at most a constant multiple of it
(`TauCeti.CompactChartAtlas.CkHolderSpace.norm_ofContMDiffMap_le`). In particular `C^{k+1}(M, F)`
is not the larger space `C^{k,1}(M, F)`.

The spaces decrease with `r`: for `s ≤ r` the inclusion `C^r(M, F) → C^s(M, F)` is a continuous
linear map (`TauCeti.CompactChartAtlas.CrHolderSpace.inclusionL`), and it is compact for `s < r`
and finite-dimensional `F`
(`TauCeti.CompactChartAtlas.CrHolderSpace.isCompactOperator_inclusionL`).

## Main definitions

* `TauCeti.CompactChartAtlas.CkHolderSpace.equivContMDiffMap`: the space `C^{k,0}(M, F)` is the
  space of `C^k` maps with the weak Whitney topology.
* `TauCeti.CompactChartAtlas.CrHolderSpace`: the space `C^r(M, F)` for real `r ≥ 0`.
* `TauCeti.CompactChartAtlas.CrHolderSpace.inclusionL`: the inclusion `C^r(M, F) → C^s(M, F)`.
* `TauCeti.CompactChartAtlas.CrHolderSpace.equivOfEq`: `C^{k+β}(M, F)` is `C^{k,β}(M, F)`.
* `TauCeti.CompactChartAtlas.CrHolderSpace.equivContMDiffMap`: for natural `k`, the space
  `C^k(M, F)` of the scale is the space of `C^k` maps with the weak Whitney topology.
-/

public section

open Set
open scoped Manifold NNReal TauCeti.ManifoldWeakWhitney

namespace TauCeti.CompactChartAtlas

section ExponentZero

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : CompactChartAtlas I M} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [IsManifold I k M]

namespace CkHolderSpace

/-- The `k`th coordinate derivatives of a `C^k` map are `0`-Hölder on the pieces of an atlas, with
constant twice the finite-atlas `C^k` norm. -/
theorem holderWith_zero_restrict_chartIteratedFDeriv (f : C^k⟮I, M; 𝓘(𝕜, F), F⟯) (i : A.ι) :
    HolderWith
      (2 * ⟨ContMDiffMap.finiteAtlasSeminorm A.center A.piece k le_rfl f, apply_nonneg _ f⟩) 0
      ⇑((ContMDiffMap.chartIteratedFDeriv f (A.center i) k le_rfl).restrict (A.piece i)) :=
  holderWith_zero_of_nnnorm_le fun z ↦ NNReal.coe_le_coe.1
    ((ContMDiffMap.finiteAtlasSeminorm_le_iff A.center A.piece k le_rfl f
      (apply_nonneg _ f)).1 le_rfl i k le_rfl z z.property)

variable (A k F) in
/-- Every `C^k` map lies in `C^{k,0}(M, F)`; this is the inclusion as a linear map. -/
noncomputable def ofContMDiffMap : C^k⟮I, M; 𝓘(𝕜, F), F⟯ →ₗ[𝕜] A.CkHolderSpace k 0 F where
  toFun f := mk f fun i ↦
    ContMDiffMap.memChartHolder_iff.2 (holderWith_zero_restrict_chartIteratedFDeriv f i).memHolder
  map_add' _ _ := ext fun _ ↦ by simp
  map_smul' _ _ := ext fun _ ↦ by simp

@[simp]
theorem toContMDiffMap_ofContMDiffMap (f : C^k⟮I, M; 𝓘(𝕜, F), F⟯) :
    toContMDiffMap A k 0 F (ofContMDiffMap A k F f) = f :=
  toContMDiffMap_mk _ _

@[simp]
theorem coe_ofContMDiffMap (f : C^k⟮I, M; 𝓘(𝕜, F), F⟯) : ⇑(ofContMDiffMap A k F f) = f :=
  coe_mk _ _

@[simp]
theorem ofContMDiffMap_toContMDiffMap (f : A.CkHolderSpace k 0 F) :
    ofContMDiffMap A k F (toContMDiffMap A k 0 F f) = f :=
  ext fun _ ↦ by simp

/-- The norm of a `C^k` map in `C^{k,0}(M, F)` is at most `2 N + 1` times its finite-atlas `C^k`
norm, for `N` the number of pieces of the atlas. -/
theorem norm_ofContMDiffMap_le (f : C^k⟮I, M; 𝓘(𝕜, F), F⟯) :
    ‖ofContMDiffMap A k F f‖ ≤ (2 * Fintype.card A.ι + 1) *
      ContMDiffMap.finiteAtlasSeminorm A.center A.piece k le_rfl f := by
  have h : ∑ i, (ContMDiffMap.chartHolderNorm (A.center i) (A.piece i) k le_rfl 0 f : ℝ) ≤
      ∑ _i : A.ι, 2 * ContMDiffMap.finiteAtlasSeminorm A.center A.piece k le_rfl f :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [ContMDiffMap.chartHolderNorm_def]
      exact NNReal.coe_le_coe.2 (holderWith_zero_restrict_chartIteratedFDeriv f i).nnholderNorm_le
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [norm_def, toContMDiffMap_ofContMDiffMap]
  linarith

variable (A k F) in
/-- **The Hölder space of exponent zero.** The space `C^{k,0}(M, F)` of a compact chart atlas is the
space of `C^k` maps with the weak Whitney topology, which is that of the finite-atlas `C^k` norm. -/
noncomputable def equivContMDiffMap : A.CkHolderSpace k 0 F ≃L[𝕜] C^k⟮I, M; 𝓘(𝕜, F), F⟯ where
  toLinearMap := toContMDiffMap A k 0 F
  invFun := ofContMDiffMap A k F
  left_inv := ofContMDiffMap_toContMDiffMap
  right_inv := toContMDiffMap_ofContMDiffMap
  continuous_toFun := continuous_toContMDiffMap
  continuous_invFun := by
    let := ContMDiffMap.finiteAtlasNormedAddCommGroup (F := F) k A.interior_cover
    exact AddMonoidHomClass.continuous_of_bound (ofContMDiffMap A k F) _ norm_ofContMDiffMap_le

@[simp]
theorem equivContMDiffMap_apply (f : A.CkHolderSpace k 0 F) :
    equivContMDiffMap A k F f = toContMDiffMap A k 0 F f :=
  (rfl)

@[simp]
theorem equivContMDiffMap_symm_apply (f : C^k⟮I, M; 𝓘(𝕜, F), F⟯) :
    (equivContMDiffMap A k F).symm f = ofContMDiffMap A k F f :=
  (rfl)

end CkHolderSpace

end ExponentZero

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The space `C^r(M, F)` of real order `r ≥ 0`** of a compact chart atlas: the Hölder space
`C^{k,α}(M, F)` with `k = ⌊r⌋` and `α = r - ⌊r⌋`. For natural `r` this is the space of `C^r` maps
(`TauCeti.CompactChartAtlas.CrHolderSpace.equivContMDiffMap`). -/
abbrev CrHolderSpace (A : CompactChartAtlas I M) (r : ℝ≥0) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [IsManifold I ⌊r⌋₊ M] : Type _ :=
  A.CkHolderSpace ⌊r⌋₊ (r - ⌊r⌋₊) F

namespace CrHolderSpace

variable [IsRCLikeNormedField 𝕜] [LocallyCompactSpace E] {A : CompactChartAtlas I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {r s : ℝ≥0}
  [IsManifold I ⌊r⌋₊ M] [IsManifold I ⌊s⌋₊ M]

private theorem natFloor_add_sub (r : ℝ≥0) : (⌊r⌋₊ : ℝ≥0) + (r - ⌊r⌋₊) = r :=
  add_tsub_cancel_of_le (Nat.floor_le zero_le)

private theorem sub_natFloor_le_one (r : ℝ≥0) : r - ⌊r⌋₊ ≤ 1 :=
  tsub_le_iff_left.2 (Nat.lt_floor_add_one r).le

section Inclusion

variable [CompleteSpace F]

variable (A F) in
/-- **The inclusions of the real scale.** For `s ≤ r`, every element of `C^r(M, F)` lies in
`C^s(M, F)`, and the inclusion is a continuous linear map. -/
noncomputable def inclusionL (h : s ≤ r) : A.CrHolderSpace r F →L[𝕜] A.CrHolderSpace s F :=
  CkHolderSpace.inclusionOrderL A F (Nat.floor_mono h) (sub_natFloor_le_one s)
    (by rwa [natFloor_add_sub, natFloor_add_sub])

@[simp]
theorem coe_inclusionL (h : s ≤ r) (f : A.CrHolderSpace r F) : ⇑(inclusionL A F h f) = f :=
  CkHolderSpace.coe_inclusionOrderL _ _ _ f

/-- The inclusions of the real scale are injective. -/
theorem inclusionL_injective (h : s ≤ r) : Function.Injective (inclusionL A F h) :=
  CkHolderSpace.inclusionOrderL_injective _ _ _

/-- The inclusion of `C^r(M, F)` in itself is the identity. -/
@[simp]
theorem inclusionL_refl : inclusionL A F (le_refl r) = ContinuousLinearMap.id 𝕜 _ :=
  ContinuousLinearMap.ext fun _ ↦ CkHolderSpace.ext fun _ ↦ by simp

/-- The inclusions of the real scale compose. -/
theorem inclusionL_comp_inclusionL {t : ℝ≥0} [IsManifold I ⌊t⌋₊ M] (hts : t ≤ s) (hsr : s ≤ r) :
    (inclusionL A F hts).comp (inclusionL A F hsr) = inclusionL A F (hts.trans hsr) :=
  ContinuousLinearMap.ext fun _ ↦ CkHolderSpace.ext fun _ ↦ by simp

/-- **Compactness of the inclusions of the real scale.** For `s < r` and finite-dimensional `F`,
the inclusion `C^r(M, F) → C^s(M, F)` is a compact operator. -/
theorem isCompactOperator_inclusionL [FiniteDimensional 𝕜 F] (h : s < r) :
    IsCompactOperator (inclusionL A F h.le) :=
  CkHolderSpace.isCompactOperator_inclusionOrderL _ (sub_natFloor_le_one r) _
    (by rwa [natFloor_add_sub, natFloor_add_sub])

variable (A F) in
/-- For `r = k + β` with `k` a natural number and `β < 1`, the space `C^r(M, F)` is the Hölder space
`C^{k,β}(M, F)`. -/
noncomputable def equivOfEq {k : ℕ} {β : ℝ≥0} [IsManifold I k M] (hβ : β < 1) (h : r = k + β) :
    A.CrHolderSpace r F ≃L[𝕜] A.CkHolderSpace k β F :=
  have hk : ⌊r⌋₊ = k := (Nat.floor_eq_iff zero_le).2 ⟨h ▸ le_self_add, h ▸ by gcongr⟩
  .ofContinuousLinearMap
    (CkHolderSpace.inclusionOrderL A F hk.ge hβ.le (by rw [natFloor_add_sub, h]))
    (CkHolderSpace.inclusionOrderL A F hk.le (sub_natFloor_le_one r) (by rw [natFloor_add_sub, h]))
    (ContinuousLinearMap.ext fun _ ↦ CkHolderSpace.ext fun _ ↦ by simp)
    (ContinuousLinearMap.ext fun _ ↦ CkHolderSpace.ext fun _ ↦ by simp)

@[simp]
theorem coe_equivOfEq {k : ℕ} {β : ℝ≥0} [IsManifold I k M] (hβ : β < 1) (h : r = k + β)
    (f : A.CrHolderSpace r F) : ⇑(equivOfEq A F hβ h f) = f :=
  CkHolderSpace.coe_inclusionOrderL _ _ _ f

@[simp]
theorem coe_equivOfEq_symm {k : ℕ} {β : ℝ≥0} [IsManifold I k M] (hβ : β < 1) (h : r = k + β)
    (f : A.CkHolderSpace k β F) : ⇑((equivOfEq A F hβ h).symm f) = f :=
  CkHolderSpace.coe_inclusionOrderL _ _ _ f

variable (A F) in
/-- **Natural orders of the real scale.** For a natural number `k`, the space `C^k(M, F)` of the
real scale is the space of `C^k` maps with the weak Whitney topology, which is that of the
finite-atlas `C^k` norm. -/
noncomputable def equivContMDiffMap (k : ℕ) [IsManifold I k M] [IsManifold I ⌊(k : ℝ≥0)⌋₊ M] :
    A.CrHolderSpace k F ≃L[𝕜] C^k⟮I, M; 𝓘(𝕜, F), F⟯ :=
  (equivOfEq A F one_pos (add_zero _).symm).trans (CkHolderSpace.equivContMDiffMap A k F)

@[simp]
theorem coe_equivContMDiffMap (k : ℕ) [IsManifold I k M] [IsManifold I ⌊(k : ℝ≥0)⌋₊ M]
    (f : A.CrHolderSpace k F) : ⇑(equivContMDiffMap A F k f) = f := by
  simp [equivContMDiffMap]

@[simp]
theorem coe_equivContMDiffMap_symm (k : ℕ) [IsManifold I k M] [IsManifold I ⌊(k : ℝ≥0)⌋₊ M]
    (f : C^k⟮I, M; 𝓘(𝕜, F), F⟯) : ⇑((equivContMDiffMap A F k).symm f) = f := by
  simp [equivContMDiffMap]

end Inclusion

end CrHolderSpace

end TauCeti.CompactChartAtlas
