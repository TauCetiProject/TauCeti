/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Holder.Inclusion
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.Normed.Operator.Compact.Domination
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Compactness of the inclusions between Hölder spaces on a compact manifold

Let `A` be a compact chart atlas of a manifold `M`, possibly with boundary or corners, modelled on a
locally compact space over `ℝ` or `ℂ`, and let `F` be finite-dimensional. This file proves that the
inclusion `C^{k,α}(M, F) → C^{k,β}(M, F)` is a compact operator for `β < α ≤ 1`
(`TauCeti.CompactChartAtlas.CkHolderSpace.isCompactOperator_inclusionL`), and more generally that
`C^{k,α}(M, F) → C^{k',β}(M, F)` is compact for `k' ≤ k`, `α, β ≤ 1` and `k' + β < k + α`
(`TauCeti.CompactChartAtlas.CkHolderSpace.isCompactOperator_inclusionOrderL`).

On each piece of the atlas and for each `m ≤ k`, the `m`th coordinate derivative of an element of
`C^{k,α}(M, F)` is `α`-Hölder with a constant controlled by the norm, since `C^{k,α}(M, F)` is
continuously included in `C^{m,α}(M, F)`. The piece is compact and the derivatives take values in a
finite-dimensional space, so by the Arzelà–Ascoli compactness of the Hölder inclusion of bounded
functions (`TauCeti.HolderSpace.isCompactOperator_inclusionL`) the restricted derivative is a
compact operator into the `β`-Hölder functions on the piece. These finitely many compact operators
dominate the norm of `C^{k,β}(M, F)`. The pieces need not be convex. This is the form over the
pieces of an atlas of the proof for a totally bounded convex open subset of a finite-dimensional
space, `TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL_of_convex`.

The hypothesis on `F` cannot be dropped: on a nonempty manifold the constant maps embed `F`
isometrically in every `C^{k,α}(M, F)`.

## Main results

* `TauCeti.CompactChartAtlas.CkHolderSpace.isCompactOperator_inclusionL`: the inclusion
  `C^{k,α}(M, F) → C^{k,β}(M, F)` is compact for `β < α ≤ 1`.
* `TauCeti.CompactChartAtlas.CkHolderSpace.isCompactOperator_inclusionOrderL`: the inclusion
  `C^{k,α}(M, F) → C^{k',β}(M, F)` is compact for `k' + β < k + α`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 6.33, for the compactness of the Euclidean inclusions.
-/

public section

open Set
open scoped Manifold NNReal

namespace TauCeti.CompactChartAtlas.CkHolderSpace

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : CompactChartAtlas I M} {k : ℕ} {α β : ℝ≥0}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [IsManifold I k M]

section Piece

variable [NormedSpace ℝ (E [×k]→L[𝕜] F)]

omit [NormedSpace ℝ (E [×k]→L[𝕜] F)] in
private theorem memHolder_mkOfCompact_restrict (i : A.ι) (f : A.CkHolderSpace k α F) :
    MemHolder α (BoundedContinuousFunction.mkOfCompact
      ((ContMDiffMap.chartIteratedFDeriv (toContMDiffMap A k α F f) (A.center i) k le_rfl).restrict
        (A.piece i : Set (extChartAt I (A.center i)).target))) :=
  ContMDiffMap.memChartHolder_iff.1 (memChartHolder f i)

/-- The `k`th coordinate derivative of an element of `C^{k,α}(M, F)` on a piece of the atlas, as a
bounded `α`-Hölder function. -/
private noncomputable def pieceDeriv (i : A.ι) (f : A.CkHolderSpace k α F) :
    HolderSpace α (A.piece i) (E [×k]→L[𝕜] F) :=
  .ofBoundedContinuousFunction _ (memHolder_mkOfCompact_restrict i f)

private theorem pieceDeriv_apply (i : A.ι) (f : A.CkHolderSpace k α F) (z : A.piece i) :
    pieceDeriv i f z = ContMDiffMap.chartIteratedFDeriv (toContMDiffMap A k α F f) (A.center i) k
      le_rfl z.val :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ _

private theorem pieceDeriv_smul_apply (i : A.ι) (c : 𝕜) (f : A.CkHolderSpace k α F)
    (z : A.piece i) : pieceDeriv i (c • f) z = c • pieceDeriv i f z := by
  simp only [pieceDeriv_apply, map_smul, ContMDiffMap.chartIteratedFDeriv_smul, _root_.smul_apply]

variable [IsScalarTower ℝ 𝕜 (E [×k]→L[𝕜] F)] [NormedSpace ℝ (A.CkHolderSpace k α F)]
  [IsScalarTower ℝ 𝕜 (A.CkHolderSpace k α F)]

/-- `pieceDeriv` as a continuous real-linear map. -/
private noncomputable def pieceDerivL (i : A.ι) :
    A.CkHolderSpace k α F →L[ℝ] HolderSpace α (A.piece i) (E [×k]→L[𝕜] F) :=
  LinearMap.mkContinuous
    { toFun := pieceDeriv i
      map_add' f g := HolderSpace.ext fun z ↦ by
        simp only [HolderSpace.add_apply, pieceDeriv_apply, map_add,
          ContMDiffMap.chartIteratedFDeriv_add, _root_.add_apply]
      map_smul' c f := HolderSpace.ext fun z ↦ by
        simpa only [algebraMap_smul, RingHom.id_apply, HolderSpace.smul_apply] using
          pieceDeriv_smul_apply i (algebraMap ℝ 𝕜 c) f z }
    2 fun f ↦ by
      refine (HolderSpace.norm_le_of_norm_le_of_norm_sub_le (norm_nonneg f) (norm_nonneg f)
        (fun z ↦ ?_) fun z w ↦ ?_).trans_eq (two_mul _).symm
      · exact (congrArg norm (pieceDeriv_apply i f z)).trans_le
          (norm_chartIteratedFDeriv_le f i le_rfl z.property)
      · simpa only [LinearMap.coe_mk, AddHom.coe_mk, pieceDeriv_apply, Subtype.dist_eq] using
          norm_chartIteratedFDeriv_sub_le f i z.property w.property

private theorem pieceDerivL_apply (i : A.ι) (f : A.CkHolderSpace k α F) (z : A.piece i) :
    pieceDerivL i f z = ContMDiffMap.chartIteratedFDeriv (toContMDiffMap A k α F f) (A.center i) k
      le_rfl z.val :=
  pieceDeriv_apply i f z

end Piece

variable [LocallyCompactSpace E] [FiniteDimensional 𝕜 F]

/-- `isCompactOperator_inclusionL` for scalars with a given `RCLike` structure. -/
private theorem isCompactOperator_inclusionL_aux (hβα : β < α) (hα : α ≤ 1) :
    IsCompactOperator (inclusionL A k F hβα.le) := by
  have := FiniteDimensional.completeSpace 𝕜 F
  have : FiniteDimensional 𝕜 E := .of_locallyCompactSpace 𝕜
  have (m : ℕ) : ProperSpace (E [×m]→L[𝕜] F) := FiniteDimensional.proper 𝕜 _
  have hM (m : Fin (k + 1)) : IsManifold I (m : ℕ) M :=
    .of_le (n := k) (Nat.cast_le.mpr m.is_le)
  let (m : ℕ) : NormedSpace ℝ (E [×m]→L[𝕜] F) := .restrictScalars ℝ 𝕜 _
  have (m : ℕ) : IsScalarTower ℝ 𝕜 (E [×m]→L[𝕜] F) := .restrictScalars ℝ 𝕜 _
  let (m : ℕ) (γ : ℝ≥0) [IsManifold I m M] : NormedSpace ℝ (A.CkHolderSpace m γ F) :=
    .restrictScalars ℝ 𝕜 _
  have (m : ℕ) (γ : ℝ≥0) [IsManifold I m M] : IsScalarTower ℝ 𝕜 (A.CkHolderSpace m γ F) :=
    .restrictScalars ℝ 𝕜 _
  -- The `m`th coordinate derivative on the piece `i`, read as a `β`-Hölder function.
  let K (p : A.ι × Fin (k + 1)) : A.CkHolderSpace k α F →L[ℝ]
      HolderSpace β (A.piece p.1) (E [×p.2]→L[𝕜] F) :=
    HolderSpace.inclusionL hβα.le ∘L pieceDerivL p.1 ∘L
      (inclusionOrderL A F p.2.is_le hα (by gcongr; exact p.2.is_le)).restrictScalars ℝ
  have hK (p) : IsCompactOperator (K p) :=
    (HolderSpace.isCompactOperator_inclusionL hβα).comp_clm _
  have hKf (p : A.ι × Fin (k + 1)) (f : A.CkHolderSpace k α F) (z : A.piece p.1) :
      K p f z = ContMDiffMap.chartIteratedFDeriv (toContMDiffMap A k α F f) (A.center p.1) p.2
        (Nat.cast_le.mpr p.2.is_le) z.val := by
    simp only [K, ContinuousLinearMap.comp_apply, HolderSpace.inclusionL_apply, pieceDerivL_apply,
      ContinuousLinearMap.coe_restrictScalars', ContMDiffMap.chartIteratedFDeriv_self_target_apply,
      coe_toContMDiffMap, coe_inclusionOrderL]
  have hle (p : A.ι × Fin (k + 1)) (f : A.CkHolderSpace k α F) : ‖K p f‖ ≤ ∑ q, ‖K q f‖ :=
    Finset.single_le_sum (fun q _ ↦ norm_nonneg (K q f)) (Finset.mem_univ p)
  refine IsCompactOperator.of_norm_le_mul_sum (C := 2)
    ((inclusionL A k F hβα.le).restrictScalars ℝ).toLinearMap K hK fun f ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_restrictScalars', norm_def,
    toContMDiffMap_inclusionL, two_mul]
  refine add_le_add ((ContMDiffMap.finiteAtlasSeminorm_le_iff _ _ _ _ _
    (Finset.sum_nonneg fun q _ ↦ norm_nonneg (K q f))).2 fun i m hm z hz ↦ ?_) ?_
  · have h := (HolderSpace.norm_apply_le (K (i, ⟨m, Nat.lt_succ_of_le hm⟩) f) ⟨z, hz⟩).trans
      (hle _ f)
    rwa [hKf] at h
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ le_trans ?_ (Finset.single_le_sum
      (fun m _ ↦ norm_nonneg (K (i, m) f)) (Finset.mem_univ (Fin.last k)))
    refine le_of_eq_of_le ?_ (HolderSpace.nnHolderNorm_le (K (i, Fin.last k) f))
    rw [ContMDiffMap.chartHolderNorm_def, HolderSpace.coe_toBoundedContinuousFunction]
    exact congrArg (fun g ↦ (nnHolderNorm β g : ℝ)) (funext fun z ↦ (hKf (i, Fin.last k) f z).symm)

end RCLike

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : CompactChartAtlas I M} {k k' : ℕ} {α β : ℝ≥0}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [IsManifold I k M]

/-- **Compactness of the Hölder inclusion on a compact manifold.** Over `ℝ` or `ℂ`, when the model
space is locally compact and `F` is finite-dimensional, the inclusion
`C^{k,α}(M, F) → C^{k,β}(M, F)` is a compact operator for `β < α ≤ 1`. -/
theorem isCompactOperator_inclusionL (hβα : β < α) (hα : α ≤ 1) :
    IsCompactOperator (inclusionL A k F hβα.le) := by
  let := IsRCLikeNormedField.rclike 𝕜
  exact isCompactOperator_inclusionL_aux hβα hα

/-- **Compactness of the inclusions between Hölder spaces of different orders.** Over `ℝ` or `ℂ`,
when the model space is locally compact and `F` is finite-dimensional, the inclusion
`C^{k,α}(M, F) → C^{k',β}(M, F)` is a compact operator for `k' ≤ k`, `α, β ≤ 1` and
`k' + β < k + α`. -/
theorem isCompactOperator_inclusionOrderL [CompleteSpace F] [IsManifold I k' M] (hk : k' ≤ k)
    (hα : α ≤ 1) (hβ : β ≤ 1) (h : (k' : ℝ≥0) + β < k + α) :
    IsCompactOperator (inclusionOrderL A F hk hβ h.le) := by
  obtain rfl | hlt := hk.eq_or_lt
  · have hβα : β < α := by simpa using h
    rw [inclusionOrderL_eq_inclusionL hβ hβα.le]
    exact isCompactOperator_inclusionL hβα hα
  have hk1 : (k' : ℝ≥0) + 1 ≤ k := by exact_mod_cast hlt
  obtain hβ1 | rfl := hβ.lt_or_eq
  · -- Factor through the compact inclusion `C^{k',1} → C^{k',β}`.
    have hc := (isCompactOperator_inclusionL (A := A) (k := k') (F := F) hβ1 le_rfl).comp_clm
      (inclusionOrderL A F hk le_rfl (hk1.trans (le_add_of_nonneg_right zero_le)) :
        A.CkHolderSpace k α F →L[𝕜] _)
    rwa [← inclusionOrderL_eq_inclusionL hβ hβ1.le, ← ContinuousLinearMap.coe_comp,
      inclusionOrderL_comp_inclusionOrderL] at hc
  · -- Factor through the compact inclusion `C^{k'+1,γ} → C^{k'+1,0}` for a small `γ > 0`.
    have : IsManifold I (k' + 1 : ℕ) M := .of_le (n := k) (Nat.cast_le.mpr hlt)
    set γ : ℝ≥0 := min 1 (k + α - (k' + 1))
    have hγ0 : 0 < γ := lt_min one_pos (tsub_pos_of_lt h)
    have hγk : ((k' + 1 : ℕ) : ℝ≥0) + γ ≤ k + α := by
      push_cast
      exact (add_le_add_right (min_le_right _ _) _).trans_eq (add_tsub_cancel_of_le h.le)
    have hc := ((isCompactOperator_inclusionL (A := A) (k := k' + 1) (F := F) hγ0
      (min_le_left _ _)).comp_clm (inclusionOrderL A F hlt (min_le_left _ _) hγk)).clm_comp
        (inclusionOrderL A F k'.le_succ le_rfl (by simp) : _ →L[𝕜] A.CkHolderSpace k' 1 F)
    rwa [← inclusionOrderL_eq_inclusionL zero_le_one hγ0.le, ← ContinuousLinearMap.coe_comp,
      ← ContinuousLinearMap.coe_comp, inclusionOrderL_comp_inclusionOrderL,
      inclusionOrderL_comp_inclusionOrderL] at hc

end TauCeti.CompactChartAtlas.CkHolderSpace
