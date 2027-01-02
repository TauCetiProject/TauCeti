/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The differential of a partition-of-unity sum

Let `φ` be a smooth partition of unity on a set `s` and let `g i` be functions with values in a
normed space, differentiable at a point `q` whenever `q` lies in the topological support of `φ i`.
Near `q` the sum `∑ᶠ i, φ i • g i` is the finite sum over the indices `i` with `q` in the
topological support of `φ i`, so its differential at `q` is `∑ (φ i q • dg_i + dφ_i ⊗ g i q)`.

At an interior point `q` of `s` the differentials `dφ_i` sum to zero, so `g i q` can be replaced
by `g i q - c` for any fixed vector `c`. When the `g i` are local approximations of a function `f`
and `c = f q`, this bounds the contribution of the `dφ_i` by the approximation errors.

If the `g i` vanish at `q`, the terms `dφ_i ⊗ g i q` disappear and the differential of the sum is
`∑ φ i q • dg_i` (`SmoothPartitionOfUnity.mvfderiv_finsum_smul_eq_sum`). For `q ∈ s` this is a
convex combination of the `dg_i`. So local functions with a prescribed differential at a common zero
glue to a function with that differential (`SmoothPartitionOfUnity.mvfderiv_finsum_smul_eq`), and if
the `g i` are real functions and every `dg_i` is positive on a tangent vector `v`, so is the
differential of the sum (`SmoothPartitionOfUnity.mvfderiv_finsum_smul_pos`). The latter is how local
defining functions of a hypersurface glue to a global one.

## Main results

* `SmoothPartitionOfUnity.mvfderiv_finsum_smul`: the differential of `∑ᶠ i, φ i • g i`.
* `SmoothPartitionOfUnity.sum_fintsupport_mvfderiv_eq_zero`: the `dφ_i` sum to zero, also over any
  larger finite set of indices (`SmoothPartitionOfUnity.sum_mvfderiv_eq_zero`).
* `SmoothPartitionOfUnity.mvfderiv_finsum_smul_eq_sum_sub`: the differential of the sum with the
  values `g i q` replaced by `g i q - c`.
* `SmoothPartitionOfUnity.norm_mvfderiv_finsum_smul_le`: the resulting bound on the norm of the
  differential of the sum, for a Riemannian metric on the manifold.
* `SmoothPartitionOfUnity.mvfderiv_finsum_smul_eq_sum`: the glued differential at a common zero.
* `SmoothPartitionOfUnity.mvfderiv_finsum_smul_eq`: gluing functions with the same differential.
* `SmoothPartitionOfUnity.mvfderiv_finsum_smul_pos`: positivity of the glued differential.
-/

public section

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace SmoothPartitionOfUnity

variable {ι E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **The differential of a glued function.** Let `φ` be a smooth partition of unity on a set `s`
and let `g i` be differentiable at `q` whenever `q` lies in the topological support of `φ i`. Then
the differential of `∑ᶠ i, φ i • g i` at `q` is the finite sum of the differentials of the terms
`φ i • g i` with `q` in the topological support of `φ i`. -/
theorem mvfderiv_finsum_smul {s : Set M}
    (φ : SmoothPartitionOfUnity ι I M s) {q : M} {g : ι → M → F}
    (hg : ∀ i ∈ φ.fintsupport q, MDifferentiableAt I 𝓘(ℝ, F) (g i) q) :
    mvfderiv I (fun x ↦ ∑ᶠ i, φ i x • g i x) q =
      ∑ i ∈ φ.fintsupport q, (φ i q • mvfderiv I (g i) q +
        (mvfderiv I (φ i) q).smulRight (g i q)) := by
  -- Near `q` the sum runs over the finite set of `i` with `q` in the topological support of `φ i`.
  have heq : (fun x ↦ ∑ᶠ i, φ i x • g i x) =ᶠ[𝓝 q]
      fun x ↦ ∑ i ∈ φ.fintsupport q, φ i x • g i x := by
    filter_upwards [φ.eventually_fintsupport_subset q] with y hy
    refine finsum_eq_sum_of_support_subset _ fun i hi ↦ hy ?_
    exact (φ.mem_fintsupport_iff y i).mpr (subset_tsupport _ (left_ne_zero_of_smul hi))
  have hφ (i : ι) : MDifferentiableAt I 𝓘(ℝ) (φ i) q :=
    (φ i).contMDiff.mdifferentiableAt (by simp)
  rw [heq.mvfderiv_eq, TauCeti.mvfderiv_fun_sum (f := fun i x ↦ φ i x • g i x) fun i hi ↦
    (hφ i).smul (hg i hi)]
  exact Finset.sum_congr rfl fun i hi ↦ mvfderiv_fun_smul (hφ i) (hg i hi)

/-- The differentials of the functions of a smooth partition of unity on `s` sum to zero at an
interior point of `s`. -/
theorem sum_fintsupport_mvfderiv_eq_zero {s : Set M} (φ : SmoothPartitionOfUnity ι I M s) {q : M}
    (hq : s ∈ 𝓝 q) : ∑ i ∈ φ.fintsupport q, mvfderiv I (φ i) q = 0 := by
  have hφ (i : ι) : MDifferentiableAt I 𝓘(ℝ) (φ i) q :=
    (φ i).contMDiff.mdifferentiableAt (by simp)
  rw [← TauCeti.mvfderiv_fun_sum (f := fun i x ↦ φ i x) fun i _ ↦ hφ i]
  have heq : (fun x ↦ ∑ i ∈ φ.fintsupport q, φ i x) =ᶠ[𝓝 q] fun _ ↦ 1 := by
    filter_upwards [φ.eventually_finsupport_subset q, hq] with y hy hys
    exact φ.sum_finsupport' y hys hy
  rw [heq.mvfderiv_eq, mvfderiv_const]

/-- The differentials of the functions of a smooth partition of unity on `s`, over any finite set of
indices containing those whose topological support contains the interior point `q` of `s`, sum to
zero. -/
theorem sum_mvfderiv_eq_zero {s : Set M} (φ : SmoothPartitionOfUnity ι I M s) {q : M}
    (hq : s ∈ 𝓝 q) {t : Finset ι} (ht : φ.fintsupport q ⊆ t) :
    ∑ i ∈ t, mvfderiv I (φ i) q = 0 := by
  rw [← Finset.sum_subset ht fun i _ hi ↦
    TauCeti.mvfderiv_of_notMem_tsupport (mt (φ.mem_fintsupport_iff q i).2 hi),
    φ.sum_fintsupport_mvfderiv_eq_zero hq]

/-- **The differential of a glued function, relative to a fixed value.** At an interior point `q`
of `s`, the values `g i q` in `SmoothPartitionOfUnity.mvfderiv_finsum_smul` can be replaced by
`g i q - c` for any vector `c`, because the differentials of the partition functions sum to
zero. -/
theorem mvfderiv_finsum_smul_eq_sum_sub {s : Set M} (φ : SmoothPartitionOfUnity ι I M s)
    {q : M} (hq : s ∈ 𝓝 q) {g : ι → M → F}
    (hg : ∀ i ∈ φ.fintsupport q, MDifferentiableAt I 𝓘(ℝ, F) (g i) q) (c : F) :
    mvfderiv I (fun x ↦ ∑ᶠ i, φ i x • g i x) q =
      ∑ i ∈ φ.fintsupport q, (φ i q • mvfderiv I (g i) q +
        (mvfderiv I (φ i) q).smulRight (g i q - c)) := by
  have h0 (v : TangentSpace I q) :
      ∑ i ∈ φ.fintsupport q, mvfderiv I (φ i) q v • c = 0 := by
    rw [← Finset.sum_smul, ← sum_apply, φ.sum_fintsupport_mvfderiv_eq_zero hq, zero_apply,
      zero_smul]
  ext v
  simp only [φ.mvfderiv_finsum_smul hg, sum_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_sub, ← add_sub_assoc, Finset.sum_sub_distrib, h0, sub_zero]

/-- **The norm of the differential of a glued function.** At an interior point `q` of `s`, if every
`dg_i` with `q` in the topological support of `φ i` has norm at most `C`, then the differential of
`∑ᶠ i, φ i • g i` has norm at most `C` plus the sum of the `‖dφ_i‖ * ‖g i q - c‖`, for any vector
`c`. -/
theorem norm_mvfderiv_finsum_smul_le [RiemannianBundle fun x : M ↦ TangentSpace I x]
    {s : Set M} (φ : SmoothPartitionOfUnity ι I M s) {q : M} (hq : s ∈ 𝓝 q) {g : ι → M → F}
    (hg : ∀ i ∈ φ.fintsupport q, MDifferentiableAt I 𝓘(ℝ, F) (g i) q) (c : F) {C : ℝ}
    (hC : ∀ i ∈ φ.fintsupport q, ‖mvfderiv I (g i) q‖ ≤ C) :
    ‖mvfderiv I (fun x ↦ ∑ᶠ i, φ i x • g i x) q‖ ≤
      C + ∑ i ∈ φ.fintsupport q, ‖mvfderiv I (φ i) q‖ * ‖g i q - c‖ := by
  rw [φ.mvfderiv_finsum_smul_eq_sum_sub hq hg c]
  refine ContinuousLinearMap.norm_sum_smul_add_smulRight_le ?_ hC _ _
  simpa only [Real.norm_of_nonneg (φ.nonneg _ q)] using
    φ.sum_finsupport' q (mem_of_mem_nhds hq) (φ.finsupport_subset_fintsupport q)

/-- **The glued differential at a common zero.** Let `φ` be a smooth partition of unity on a set
`s` subordinate to `U`, and let `ρ i` be vector-valued functions which are differentiable at `q` and
vanish there whenever `q ∈ U i`. Then the differential of `∑ᶠ i, φ i • ρ i` at `q` is the sum of the
`φ i q • dρ_i` over the finitely many `i` with `q` in the topological support of `φ i`: the terms
`dφ_i ⊗ ρ_i(q)` vanish. -/
theorem mvfderiv_finsum_smul_eq_sum {s : Set M} {φ : SmoothPartitionOfUnity ι I M s}
    {U : ι → Set M} (hφ : φ.IsSubordinate U) {q : M} {ρ : ι → M → F}
    (hd : ∀ i, q ∈ U i → MDifferentiableAt I 𝓘(ℝ, F) (ρ i) q) (h0 : ∀ i, q ∈ U i → ρ i q = 0) :
    mvfderiv I (fun x ↦ ∑ᶠ i, φ i x • ρ i x) q =
      ∑ i ∈ φ.fintsupport q, φ i q • mvfderiv I (ρ i) q := by
  have hU {i : ι} (hi : i ∈ φ.fintsupport q) : q ∈ U i :=
    hφ i ((φ.mem_fintsupport_iff q i).mp hi)
  rw [φ.mvfderiv_finsum_smul fun i hi ↦ hd i (hU hi)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  ext v
  simp only [h0 i (hU hi), add_apply, ContinuousLinearMap.smulRight_apply, smul_zero, add_zero]

/-- If moreover all the `ρ i` with `q ∈ U i` have the same differential `L` at their common zero
`q ∈ s`, then so does the glued function `∑ᶠ i, φ i • ρ i`. -/
theorem mvfderiv_finsum_smul_eq {s : Set M} {φ : SmoothPartitionOfUnity ι I M s}
    {U : ι → Set M} (hφ : φ.IsSubordinate U) {q : M} (hq : q ∈ s) {ρ : ι → M → F}
    {L : TangentSpace I q →L[ℝ] F}
    (hd : ∀ i, q ∈ U i → MDifferentiableAt I 𝓘(ℝ, F) (ρ i) q) (h0 : ∀ i, q ∈ U i → ρ i q = 0)
    (hL : ∀ i, q ∈ U i → mvfderiv I (ρ i) q = L) :
    mvfderiv I (fun x ↦ ∑ᶠ i, φ i x • ρ i x) q = L := by
  rw [mvfderiv_finsum_smul_eq_sum hφ hd h0, Finset.sum_congr rfl fun i hi ↦ by
    rw [hL i (hφ i ((φ.mem_fintsupport_iff q i).mp hi))], ← Finset.sum_smul,
    φ.sum_finsupport' q hq (φ.finsupport_subset_fintsupport q), one_smul]

/-- **Positivity of the glued differential.** Let `φ` be a smooth partition of unity on a set
`s` subordinate to `U`, let `q ∈ s`, and let `ρ i` be real functions, differentiable at `q` and
vanishing there whenever `q ∈ U i`. If `dρ_i (v) > 0` for every such `i`, then the differential of
`∑ᶠ i, φ i • ρ i` at `q` is positive on `v`. -/
theorem mvfderiv_finsum_smul_pos {s : Set M} {φ : SmoothPartitionOfUnity ι I M s}
    {U : ι → Set M} (hφ : φ.IsSubordinate U) {q : M} (hq : q ∈ s) {ρ : ι → M → ℝ}
    {v : TangentSpace I q}
    (hd : ∀ i, q ∈ U i → MDifferentiableAt I 𝓘(ℝ) (ρ i) q) (h0 : ∀ i, q ∈ U i → ρ i q = 0)
    (hpos : ∀ i, q ∈ U i → 0 < mvfderiv I (ρ i) q v) :
    0 < mvfderiv I (fun x ↦ ∑ᶠ i, φ i x • ρ i x) q v := by
  have hU {i : ι} (hi : i ∈ φ.fintsupport q) : q ∈ U i :=
    hφ i ((φ.mem_fintsupport_iff q i).mp hi)
  rw [mvfderiv_finsum_smul_eq_sum hφ hd h0, sum_apply]
  obtain ⟨j, hj⟩ := φ.exists_pos_of_mem hq
  have hjF : j ∈ φ.fintsupport q := (φ.mem_fintsupport_iff q j).mpr (subset_tsupport _ hj.ne')
  exact Finset.sum_pos' (fun i hi ↦ mul_nonneg (φ.nonneg i q) (hpos i (hU hi)).le)
    ⟨j, hjF, mul_pos hj (hpos j (hU hjF))⟩

end SmoothPartitionOfUnity
