/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Gluing functions with common first-order data along a closed set

Let `ρ` be a smooth partition of unity on a set `s` of a real normed space, subordinate to sets
`U i`, and let `f i` be functions which, at a point `x ∈ s`, all have the same value `a` and the
same derivative `L` whenever `x ∈ U i`. Then `∑ᶠ i, ρ i • f i` has derivative `L` at `x`
(`SmoothPartitionOfUnity.IsSubordinate.hasFDerivAt_finsum_smul`): writing the sum near `x` as
`∑ ρ i • (f i - a) + (∑ ρ i) • a`, each `f i - a` vanishes at `x`, and the finite sum of the `ρ i`
attains its maximum value `1` at `x`, so its derivative vanishes there.

Consequently, smooth functions on the members of an open cover of a closed set `s` of a
finite-dimensional space which agree to first order at the points of `s` glue to a smooth function
on the whole space with the same derivative at every point of `s`
(`TauCeti.exists_contDiff_hasFDerivAt_of_isClosed_subset_iUnion`). The functions need not agree
anywhere off `s`, so a smooth function on a closed region, given by local extensions, has a global
smooth extension with the same first-order data on the region.

## Main results

* `SmoothPartitionOfUnity.IsSubordinate.hasFDerivAt_finsum_smul`: the derivative of a partition of
  unity combination of functions with common first-order data at a point.
* `TauCeti.exists_contDiff_hasFDerivAt_of_isClosed_subset_iUnion`: gluing smooth functions which
  agree to first order along a closed set.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff

variable {ι X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

namespace SmoothPartitionOfUnity.IsSubordinate

/-- **The derivative of a partition of unity combination of functions with common first-order
data.** Let `ρ` be a smooth partition of unity on `s`, subordinate to `U`, and let `x ∈ s`. If every
`f i` with `x ∈ U i` has value `a` and derivative `L` at `x`, then `∑ᶠ i, ρ i • f i` has derivative
`L` at `x`. -/
theorem hasFDerivAt_finsum_smul {s : Set X} {ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, X) X s}
    {U : ι → Set X} (hρ : ρ.IsSubordinate U) {f : ι → X → F} {x : X} (hx : x ∈ s) {a : F}
    {L : X →L[ℝ] F} (hf : ∀ i, x ∈ U i → HasFDerivAt (f i) L x ∧ f i x = a) :
    HasFDerivAt (fun y ↦ ∑ᶠ i, ρ i y • f i y) L x := by
  have hρd (i : ι) : HasFDerivAt (ρ i) (fderiv ℝ (ρ i) x) x :=
    ((contMDiff_iff_contDiff.1 (ρ i).contMDiff).differentiable (by simp) x).hasFDerivAt
  -- Near `x`, both sums run over the same finite set `J`.
  obtain ⟨J, hJ⟩ := ρ.locallyFinite.exists_finset_support x
  have heq : (fun y ↦ ∑ᶠ i, ρ i y • f i y) =ᶠ[𝓝 x] fun y ↦ ∑ i ∈ J, ρ i y • f i y :=
    hJ.mono fun y hy ↦ finsum_eq_sum_of_support_subset _
      ((Function.support_smul_subset_left (fun i ↦ ρ i y) (fun i ↦ f i y)).trans hy)
  have hsum : (fun y ↦ ∑ᶠ i, ρ i y) =ᶠ[𝓝 x] fun y ↦ ∑ i ∈ J, ρ i y :=
    hJ.mono fun y hy ↦ finsum_eq_sum_of_support_subset _ hy
  have hone : ∑ i ∈ J, ρ i x = 1 :=
    (hsum.self_of_nhds : ∑ᶠ i, ρ i x = ∑ i ∈ J, ρ i x).symm.trans (ρ.sum_eq_one hx)
  -- The sum of the `ρ i` is at most `1`, with the value `1` at `x`, so its derivative vanishes.
  have hmax : IsLocalMax (fun y ↦ ∑ i ∈ J, ρ i y) x :=
    hsum.mono fun y (hy : ∑ᶠ i, ρ i y = ∑ i ∈ J, ρ i y) ↦
      (hy.symm.trans_le (ρ.sum_le_one y)).trans_eq hone.symm
  have hzero : ∑ i ∈ J, fderiv ℝ (ρ i) x = 0 :=
    hmax.hasFDerivAt_eq_zero (HasFDerivAt.fun_sum fun i _ ↦ hρd i)
  -- Write `∑ ρ i • f i = ∑ ρ i • (f i - a) + (∑ ρ i) • a` near `x`; each `f i - a` vanishes at `x`.
  have hterm (i : ι) : HasFDerivAt (fun y ↦ ρ i y • (f i y - a)) (ρ i x • L) x := by
    by_cases hxi : x ∈ tsupport (ρ i)
    · obtain ⟨hfi, hfa⟩ := hf i (hρ i hxi)
      have := (hρd i).smul (hfi.sub_const a)
      rwa [hfa, sub_self, ContinuousLinearMap.smulRight_zero, add_zero] at this
    · rw [image_eq_zero_of_notMem_tsupport hxi, zero_smul ℝ L]
      exact (hasFDerivAt_const 0 x).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hxi).mono fun y hy ↦ by simp [hy])
  have hconst : HasFDerivAt (fun y ↦ (∑ i ∈ J, ρ i y) • a) (0 : X →L[ℝ] F) x := by
    have := (HasFDerivAt.fun_sum fun i (_ : i ∈ J) ↦ hρd i).smul_const a
    rwa [hzero, ContinuousLinearMap.zero_smulRight] at this
  have hall := (HasFDerivAt.fun_sum fun i (_ : i ∈ J) ↦ hterm i).fun_add hconst
  rw [← Finset.sum_smul, hone, one_smul, add_zero] at hall
  refine hall.congr_of_eventuallyEq (heq.mono fun y (hy : ∑ᶠ i, ρ i y • f i y = _) ↦ hy.trans ?_)
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, sub_add_cancel]

end SmoothPartitionOfUnity.IsSubordinate

namespace TauCeti

/-- **Gluing smooth functions which agree to first order along a closed set.** Let `s` be a closed
subset of a finite-dimensional real normed space, covered by open sets `V i`, and let each `f i` be
smooth on `V i`. If any two of the `f i` have the same value and the same derivative at every point
of `s` in both of their domains, then there is a smooth function `g` on the whole space whose
derivative at every point `x ∈ s ∩ V i` is that of `f i`. -/
theorem exists_contDiff_hasFDerivAt_of_isClosed_subset_iUnion [FiniteDimensional ℝ X] {s : Set X}
    (hs : IsClosed s) {V : ι → Set X} (hV : ∀ i, IsOpen (V i)) (hsV : s ⊆ ⋃ i, V i)
    {f : ι → X → F} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (V i))
    (hagree : ∀ i j, ∀ x ∈ s, x ∈ V i → x ∈ V j →
      f i x = f j x ∧ fderiv ℝ (f i) x = fderiv ℝ (f j) x) :
    ∃ g : X → F, ContDiff ℝ ∞ g ∧ ∀ i, ∀ x ∈ s, x ∈ V i → HasFDerivAt g (fderiv ℝ (f i) x) x := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, X) hs V hV hsV
  refine ⟨fun y ↦ ∑ᶠ i, ρ i y • f i y,
    contMDiff_iff_contDiff.1 (ρ.contMDiff_finsum_smul fun i y hy ↦
      ((hf i).contDiffAt ((hV i).mem_nhds (hρ i hy))).contMDiffAt),
    fun i x hx hxi ↦ hρ.hasFDerivAt_finsum_smul hx (a := f i x) fun j hxj ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hagree j i x hx hxj hxi
  exact ⟨h₂ ▸ (((hf j).differentiableOn (by simp) x hxj).differentiableAt
    ((hV j).mem_nhds hxj)).hasFDerivAt, h₁⟩

end TauCeti
