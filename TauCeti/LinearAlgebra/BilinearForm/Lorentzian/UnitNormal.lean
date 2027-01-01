/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.TimeCone
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Subspace

/-!
# The unit normal of a spacelike hyperplane

Let `b` be a Lorentzian form on `V`. A timelike vector `v` has the unit multiple
`(√(-b v v))⁻¹ • v`, of square `-1`. If all vectors of a subspace `W` are spacelike, then `W^⊥`
contains a timelike vector, hence also a vector of square `-1` in any given time cone. When `W` is
a hyperplane, `W^⊥` is a line, and this vector is unique: a spacelike hyperplane has exactly one
unit normal in each time cone.

## Main results

* `LinearMap.BilinForm.IsTimelike.apply_inv_sqrt_smul_self`: the unit multiple of a timelike vector.
* `LinearMap.BilinForm.IsLorentzian.exists_mem_orthogonal_mem_timeCone_apply_self`: a spacelike
  subspace has a unit normal in the time cone of every timelike vector.
* `LinearMap.BilinForm.IsLorentzian.eq_of_mem_orthogonal_of_apply_neg`: uniqueness for a hyperplane.
* `LinearMap.BilinForm.IsLorentzian.existsUnique_mem_orthogonal_mem_timeCone_apply_self`: the unit
  normal of a spacelike hyperplane.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 5, the sections on causal
  character and on timecones.
-/

public section

namespace LinearMap.BilinForm

open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b : LinearMap.BilinForm ℝ V}

/-- The multiple `(√(-b v v))⁻¹ • v` of a timelike vector `v` has square `-1`. -/
theorem IsTimelike.apply_inv_sqrt_smul_self {v : V} (hv : b.IsTimelike v) :
    b ((√(-b v v))⁻¹ • v) ((√(-b v v))⁻¹ • v) = -1 := by
  have h : 0 < -b v v := neg_pos.2 (isTimelike_iff.1 hv)
  have hs := Real.sq_sqrt h.le
  have h0 := (Real.sqrt_pos.2 h).ne'
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp
  linarith

namespace IsLorentzian

variable {W : Submodule ℝ V} {t : V}

/-- A subspace on which a Lorentzian form is spacelike has, in the time cone of every timelike
vector `t`, a normal vector of square `-1`. -/
theorem exists_mem_orthogonal_mem_timeCone_apply_self (hb : b.IsLorentzian)
    (hW : ∀ w ∈ W, b.IsSpacelike w) (ht : b.IsTimelike t) :
    ∃ n ∈ b.orthogonal W, n ∈ b.timeCone t ∧ b n n = -1 := by
  obtain ⟨v, hvW, hv⟩ := hb.exists_isTimelike_orthogonal_iff.2 hW
  obtain ⟨u, huW, hu, hut⟩ : ∃ u ∈ b.orthogonal W, b.IsTimelike u ∧ b t u < 0 := by
    rcases (hb.apply_ne_zero ht hv.isCausal).lt_or_gt with h | h
    · exact ⟨v, hvW, hv, h⟩
    · exact ⟨-v, neg_mem hvW, hv.neg, by simpa using h⟩
  have hc : 0 < (√(-b u u))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2 (isTimelike_iff.1 hu)))
  exact ⟨_, Submodule.smul_mem _ _ huW, smul_mem_timeCone hc (mem_timeCone.2 ⟨hu, hut⟩),
    hu.apply_inv_sqrt_smul_self⟩

/-- **Uniqueness of the unit normal of a hyperplane.** Two vectors of square `-1` that are
orthogonal to the same hyperplane and pair negatively are equal. -/
theorem eq_of_mem_orthogonal_of_apply_neg (hb : b.IsLorentzian)
    (hW : finrank ℝ W + 1 = finrank ℝ V) {n n' : V} (hn : n ∈ b.orthogonal W)
    (hn' : n' ∈ b.orthogonal W) (h : b n n = -1) (h' : b n' n' = -1) (hnn' : b n n' < 0) :
    n = n' := by
  have := hb.finiteDimensional
  have hdim : finrank ℝ (b.orthogonal W) = 1 := by
    rw [finrank_orthogonal hb.nondegenerate, ← hW, Nat.add_sub_cancel_left]
  have hn0 : n ≠ 0 := by rintro rfl; simp at h
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim (x := ⟨n, hn⟩)
    (fun h0 ↦ hn0 (congrArg Subtype.val h0)) ⟨n', hn'⟩
  obtain rfl : c • n = n' := congrArg Subtype.val hc
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h] at h' hnn'
  obtain rfl : c = 1 := by nlinarith
  rw [one_smul]

/-- **The unit normal of a spacelike hyperplane.** For a Lorentzian form and a timelike vector `t`,
a spacelike hyperplane has exactly one normal vector of square `-1` in the time cone of `t`. -/
theorem existsUnique_mem_orthogonal_mem_timeCone_apply_self (hb : b.IsLorentzian)
    (hdim : finrank ℝ W + 1 = finrank ℝ V) (hW : ∀ w ∈ W, b.IsSpacelike w)
    (ht : b.IsTimelike t) :
    ∃! n, n ∈ b.orthogonal W ∧ n ∈ b.timeCone t ∧ b n n = -1 := by
  obtain ⟨n, hn, hnt, hnn⟩ := hb.exists_mem_orthogonal_mem_timeCone_apply_self hW ht
  exact ⟨n, ⟨hn, hnt, hnn⟩, fun n' ⟨hn', hnt', hnn'⟩ ↦
    hb.eq_of_mem_orthogonal_of_apply_neg hdim hn' hn hnn' hnn
      (hb.apply_neg_of_mem_timeCone ht.isCausal hnt' hnt)⟩

end IsLorentzian

end LinearMap.BilinForm
