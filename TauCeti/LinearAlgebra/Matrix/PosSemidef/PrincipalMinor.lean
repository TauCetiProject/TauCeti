/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Minor
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Determinant.AddSmulOne
import TauCeti.LinearAlgebra.Matrix.PosDef.Sylvester

/-!
# Principal minors and semidefiniteness

Over an `RCLike` field, such as `ℝ` or `ℂ`, a Hermitian matrix is positive semidefinite exactly
when every principal minor is nonnegative. For semidefiniteness the leading principal minors do
not suffice: `diag(0, -1)` has leading minors `1, 0, 0` and is not positive semidefinite.

## Main statements

* `Matrix.posSemidef_iff_forall_principalMinor_nonneg`: over an `RCLike` field, a Hermitian
  matrix is positive semidefinite if and only if every principal minor is nonnegative.

## Proof

For the converse of the semidefinite criterion, fix `t > 0`. Every principal minor of
`A + t • 1` on a set `s` is at least `t ^ #s > 0`
(`Matrix.pow_card_le_principalMinor_add_smul_one`), so `A + t • 1` is positive definite
(`Matrix.posDef_iff_forall_principalMinor_pos`, which reduces to Sylvester's criterion
`Matrix.posDef_iff_forall_det_leadingMinor_pos` on each finite set of indices). The positive
semidefinite matrices form a closed set, and `A` is the limit of `A + t • 1` as `t → 0`.
-/

public section

open Filter Topology

namespace Matrix

open scoped ComplexOrder in
/-- A Hermitian matrix over `ℝ` or `ℂ` is positive semidefinite if and only if its principal
minor on every finite set of indices is nonnegative. -/
theorem posSemidef_iff_forall_principalMinor_nonneg {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ s : Finset ι, 0 ≤ A.principalMinor s := by
  refine ⟨fun h s ↦ ?_, fun h ↦ ?_⟩
  · rw [principalMinor_def]
    exact (h.submatrix _).det_nonneg
  have hpos (t : ℝ) (ht : 0 < t) : (A + (t : 𝕜) • 1).PosDef := by
    have ht' : (0 : 𝕜) < t := RCLike.ofReal_pos.mpr ht
    refine (posDef_iff_forall_principalMinor_pos (hA.add
      (isHermitian_one.smul (IsSelfAdjoint.of_nonneg ht'.le)))).mpr fun s ↦ ?_
    exact (pow_pos ht' _).trans_le
      (pow_card_le_principalMinor_add_smul_one (fun u _ ↦ h u) ht'.le)
  have hlim : Tendsto (fun t : ℝ ↦ A + (t : 𝕜) • 1) (𝓝[>] 0) (𝓝 A) := by
    have hc : Continuous fun t : ℝ ↦ A + (t : 𝕜) • (1 : Matrix ι ι 𝕜) := by
      fun_prop
    simpa only [RCLike.ofReal_zero, zero_smul, add_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [Set.mem_ofPred_eq] using isClosed_setOfPred_posSemidef.mem_of_tendsto hlim
    (eventually_nhdsWithin_of_forall fun t ht ↦ (hpos t ht).posSemidef)

end Matrix
