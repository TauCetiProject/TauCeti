/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Holder.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# The Hölder spaces of exponent zero on a compact manifold

Let `A` be a compact chart atlas of a manifold `M`. A `0`-Hölder bound on a compact coordinate piece
is a bound on the oscillation, which is at most twice the supremum
(`ContMDiffMap.holderWith_zero_restrict_chartIteratedFDeriv`). So `C^{k,0}(M, F)` contains every
`C^k` map, and its norm lies between the finite-atlas `C^k` norm and a constant multiple of it
(`TauCeti.CompactChartAtlas.CkHolderSpace.norm_ofContMDiffMap_le`). Hence `C^{k,0}(M, F)` is the
space of `C^k` maps with the weak Whitney topology
(`TauCeti.CompactChartAtlas.CkHolderSpace.equivContMDiffMap`). This holds over every nontrivially
normed field, with no hypothesis on the model space or on `F`.

## Main definitions

* `TauCeti.CompactChartAtlas.CkHolderSpace.ofContMDiffMap`: a `C^k` map as an element of
  `C^{k,0}(M, F)`.
* `TauCeti.CompactChartAtlas.CkHolderSpace.equivContMDiffMap`: the space `C^{k,0}(M, F)` is the
  space of `C^k` maps with the weak Whitney topology.

## Main results

* `ContMDiffMap.memChartHolder_exponent_zero`: the coordinate derivatives of a `C^n` map are
  `0`-Hölder on every compact coordinate piece.
* `TauCeti.CompactChartAtlas.CkHolderSpace.norm_ofContMDiffMap_le`: the norm of `C^{k,0}(M, F)` is
  at most a multiple of the finite-atlas `C^k` norm.
-/

public section

open TopologicalSpace
open scoped Manifold NNReal TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞} [IsManifold I n M]

/-- The `k`th coordinate derivative of a `C^n` map is `0`-Hölder on a compact coordinate piece, with
constant twice the `C^k` seminorm on the piece. -/
theorem holderWith_zero_restrict_chartIteratedFDeriv (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (x : M)
    (K : Compacts (extChartAt I x).target) (k : ℕ) (hk : k ≤ n) :
    HolderWith (2 * ⟨chartCkSeminorm x K k hk f, apply_nonneg _ f⟩) 0
      ⇑((chartIteratedFDeriv f x k hk).restrict K) :=
  holderWith_zero_of_nnnorm_le fun z ↦ NNReal.coe_le_coe.1
    ((chartCkSeminorm_le_iff x K k hk f (apply_nonneg _ f)).1 le_rfl k le_rfl z z.property)

/-- The coordinate derivatives of a `C^n` map are `0`-Hölder on every compact coordinate piece. -/
theorem memChartHolder_exponent_zero (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (x : M)
    (K : Compacts (extChartAt I x).target) (k : ℕ) (hk : k ≤ n) :
    MemChartHolder x K k hk 0 f :=
  memChartHolder_iff.2 (holderWith_zero_restrict_chartIteratedFDeriv f x K k hk).memHolder

/-- The `0`-Hölder seminorm of the `k`th coordinate derivative on a compact coordinate piece is at
most twice the `C^k` seminorm on the piece. -/
theorem chartHolderNorm_exponent_zero_le (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (x : M)
    (K : Compacts (extChartAt I x).target) (k : ℕ) (hk : k ≤ n) :
    (chartHolderNorm x K k hk 0 f : ℝ) ≤ 2 * chartCkSeminorm x K k hk f := by
  rw [chartHolderNorm_def]
  exact NNReal.coe_le_coe.2
    (holderWith_zero_restrict_chartIteratedFDeriv f x K k hk).nnholderNorm_le

end ContMDiffMap

namespace TauCeti.CompactChartAtlas.CkHolderSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : CompactChartAtlas I M} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [IsManifold I k M]

variable (A k F) in
/-- Every `C^k` map lies in `C^{k,0}(M, F)`; this is the inclusion as a linear map. -/
noncomputable def ofContMDiffMap : C^k⟮I, M; 𝓘(𝕜, F), F⟯ →ₗ[𝕜] A.CkHolderSpace k 0 F where
  toFun f := mk f fun i ↦
    ContMDiffMap.memChartHolder_exponent_zero f (A.center i) (A.piece i) k le_rfl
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
    Finset.sum_le_sum fun i _ ↦
      (ContMDiffMap.chartHolderNorm_exponent_zero_le f _ _ k le_rfl).trans <| by
        gcongr
        exact ContMDiffMap.chartCkSeminorm_le_finiteAtlasSeminorm A.center A.piece k le_rfl i f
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

end TauCeti.CompactChartAtlas.CkHolderSpace
