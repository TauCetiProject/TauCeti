/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Holder.Compact
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Holder.ExponentZero
public import TauCeti.Geometry.Manifold.IsManifold.Floor
import TauCeti.Algebra.Order.Floor.Semiring

/-!
# The spaces `C^r(M)` of real order on a compact manifold

Let `A` be a compact chart atlas of a manifold `M` and `r ≥ 0` a real number. This file defines the
space `C^r(M, F)` as the Hölder space `C^{k,α}(M, F)` of `A` with `k = ⌊r⌋` and `α = r - ⌊r⌋`
(`TauCeti.CompactChartAtlas.CrHolderSpace`). The definition makes sense over any nontrivially normed
field. The results below are over `ℝ` or `ℂ`, for a locally compact model space and complete `F`.

For `β < 1`, the space `C^r(M, F)` is `C^{k,β}(M, F)` whenever `r = k + β`
(`TauCeti.CompactChartAtlas.CrHolderSpace.equivCkHolderSpace`).

For a natural number `r = k` the exponent is zero, and `C^r(M, F)` is the space of all `C^k` maps,
with the topology of the finite-atlas `C^k` norm, which is the weak Whitney topology
(`TauCeti.CompactChartAtlas.CrHolderSpace.equivContMDiffMap`). So the space of order `k + 1` of the
scale is `C^{k+1,0}(M, F)` by definition, and not `C^{k,1}(M, F)`.

The spaces decrease with `r`: for `s ≤ r` the inclusion `C^r(M, F) → C^s(M, F)` is a continuous
linear map (`TauCeti.CompactChartAtlas.CrHolderSpace.inclusionL`), and it is compact for `s < r`
and finite-dimensional `F`
(`TauCeti.CompactChartAtlas.CrHolderSpace.isCompactOperator_inclusionL`).

## Main definitions

* `TauCeti.CompactChartAtlas.CrHolderSpace`: the space `C^r(M, F)` for real `r ≥ 0`.
* `TauCeti.CompactChartAtlas.CrHolderSpace.inclusionL`: the inclusion `C^r(M, F) → C^s(M, F)`.
* `TauCeti.CompactChartAtlas.CrHolderSpace.equivCkHolderSpace`: `C^{k+β}(M, F)` is `C^{k,β}(M, F)`.
* `TauCeti.CompactChartAtlas.CrHolderSpace.equivContMDiffMap`: for natural `k`, the space
  `C^k(M, F)` of the scale is the space of `C^k` maps with the weak Whitney topology.
-/

public section

open Set
open scoped Manifold NNReal TauCeti.ManifoldWeakWhitney

namespace TauCeti.CompactChartAtlas

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The space `C^r(M, F)` of real order `r ≥ 0`** of a compact chart atlas: the Hölder space
`C^{k,α}(M, F)` with `k = ⌊r⌋` and `α = r - ⌊r⌋`. Over `ℝ` or `ℂ`, when the model space is locally
compact and `F` is complete, this is the space of `C^r` maps for natural `r`
(`TauCeti.CompactChartAtlas.CrHolderSpace.equivContMDiffMap`). -/
abbrev CrHolderSpace (A : CompactChartAtlas I M) (r : ℝ≥0) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [IsManifold I ⌊r⌋₊ M] : Type _ :=
  A.CkHolderSpace ⌊r⌋₊ (r - ⌊r⌋₊) F

namespace CrHolderSpace

variable [IsRCLikeNormedField 𝕜] [LocallyCompactSpace E] {A : CompactChartAtlas I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {r s : ℝ≥0}
  [IsManifold I ⌊r⌋₊ M] [IsManifold I ⌊s⌋₊ M]

section Inclusion

variable [CompleteSpace F]

variable (A F) in
/-- **The inclusions of the real scale.** Over `ℝ` or `ℂ`, when the model space is locally compact
and `F` is complete, every element of `C^r(M, F)` lies in `C^s(M, F)` for `s ≤ r`, and the inclusion
is a continuous linear map. -/
noncomputable def inclusionL (h : s ≤ r) : A.CrHolderSpace r F →L[𝕜] A.CrHolderSpace s F :=
  CkHolderSpace.inclusionOrderL A F (Nat.floor_mono h) (Nat.self_tsub_floor_lt_one s).le
    (by rwa [Nat.floor_add_self_tsub_floor zero_le, Nat.floor_add_self_tsub_floor zero_le])

@[simp]
theorem coe_inclusionL (h : s ≤ r) (f : A.CrHolderSpace r F) : ⇑(inclusionL A F h f) = f :=
  CkHolderSpace.coe_inclusionOrderL _ _ _ f

/-- The inclusions of the real scale send a constant map to the same constant map. -/
@[simp]
theorem inclusionL_const (h : s ≤ r) (v : F) :
    inclusionL A F h (CkHolderSpace.const A ⌊r⌋₊ (r - ⌊r⌋₊) v) =
      CkHolderSpace.const A ⌊s⌋₊ (s - ⌊s⌋₊) v :=
  CkHolderSpace.ext fun _ ↦ by simp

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

/-- **Compactness of the inclusions of the real scale.** Over `ℝ` or `ℂ`, when the model space is
locally compact and `F` is finite-dimensional, the inclusion `C^r(M, F) → C^s(M, F)` is a compact
operator for `s < r`. -/
theorem isCompactOperator_inclusionL [FiniteDimensional 𝕜 F] (h : s < r) :
    IsCompactOperator (inclusionL A F h.le) :=
  CkHolderSpace.isCompactOperator_inclusionOrderL _ (Nat.self_tsub_floor_lt_one r).le _
    (by rwa [Nat.floor_add_self_tsub_floor zero_le, Nat.floor_add_self_tsub_floor zero_le])

variable (A F) in
/-- For `r = k + β` with `k` a natural number and `β < 1`, the space `C^r(M, F)` is the Hölder space
`C^{k,β}(M, F)`, over `ℝ` or `ℂ` and when the model space is locally compact and `F` is complete. -/
noncomputable def equivCkHolderSpace {k : ℕ} {β : ℝ≥0} [IsManifold I k M] (hβ : β < 1)
    (h : r = k + β) :
    A.CrHolderSpace r F ≃L[𝕜] A.CkHolderSpace k β F :=
  have hk : ⌊r⌋₊ = k := (Nat.floor_eq_iff zero_le).2 ⟨h ▸ le_self_add, h ▸ by gcongr⟩
  .ofContinuousLinearMap
    (CkHolderSpace.inclusionOrderL A F hk.ge hβ.le
      (by rw [Nat.floor_add_self_tsub_floor zero_le, h]))
    (CkHolderSpace.inclusionOrderL A F hk.le (Nat.self_tsub_floor_lt_one r).le
      (by rw [Nat.floor_add_self_tsub_floor zero_le, h]))
    (ContinuousLinearMap.ext fun _ ↦ CkHolderSpace.ext fun _ ↦ by simp)
    (ContinuousLinearMap.ext fun _ ↦ CkHolderSpace.ext fun _ ↦ by simp)

@[simp]
theorem coe_equivCkHolderSpace {k : ℕ} {β : ℝ≥0} [IsManifold I k M] (hβ : β < 1) (h : r = k + β)
    (f : A.CrHolderSpace r F) : ⇑(equivCkHolderSpace A F hβ h f) = f :=
  CkHolderSpace.coe_inclusionOrderL _ _ _ f

@[simp]
theorem coe_equivCkHolderSpace_symm {k : ℕ} {β : ℝ≥0} [IsManifold I k M] (hβ : β < 1)
    (h : r = k + β)
    (f : A.CkHolderSpace k β F) : ⇑((equivCkHolderSpace A F hβ h).symm f) = f :=
  CkHolderSpace.coe_inclusionOrderL _ _ _ f

variable (A F) in
/-- **Natural orders of the real scale.** For a natural number `k`, the space `C^k(M, F)` of the
real scale is the space of `C^k` maps with the weak Whitney topology, which is that of the
finite-atlas `C^k` norm. This is over `ℝ` or `ℂ`, when the model space is locally compact and `F` is
complete. -/
noncomputable def equivContMDiffMap (k : ℕ) [IsManifold I k M] :
    A.CrHolderSpace k F ≃L[𝕜] C^k⟮I, M; 𝓘(𝕜, F), F⟯ :=
  (equivCkHolderSpace A F one_pos (add_zero _).symm).trans (CkHolderSpace.equivContMDiffMap A k F)

@[simp]
theorem coe_equivContMDiffMap (k : ℕ) [IsManifold I k M]
    (f : A.CrHolderSpace k F) : ⇑(equivContMDiffMap A F k f) = f := by
  simp [equivContMDiffMap]

@[simp]
theorem coe_equivContMDiffMap_symm (k : ℕ) [IsManifold I k M]
    (f : C^k⟮I, M; 𝓘(𝕜, F), F⟯) : ⇑((equivContMDiffMap A F k).symm f) = f := by
  simp [equivContMDiffMap]

end Inclusion

end CrHolderSpace

end TauCeti.CompactChartAtlas
