/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Algebra.Group.PowMonoidHom
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The powers in a normed field

The `n`-th powers of a complete normed field are open among the units when `n` is invertible. In a
proper normed field the squaring map is closed, so the nonsquares form an open set. In
characteristic `p` the `p`-th powers form a closed subset instead, because the Frobenius
endomorphism raises distances to the power `p`.

Openness of the `n`-th powers, and in particular of the squares, in the units `Kˣ` of a complete
normed field is what makes the square-class group `Kˣ ⧸ (Kˣ)²` discrete, so that invariants with
values in it, such as the spinor norm, have open kernels. This is the `NormedField` counterpart of
`TauCeti.isOpen_range_powMonoidHom`, which is stated for nonarchimedean local fields.

## Main results

* `TauCeti.isOpen_range_powMonoidHom_units`: the `n`-th powers are open in the units of a complete
  normed field in which `n ≠ 0`.
* `TauCeti.isOpen_square_units`: the squares are open in the units of a complete normed field in
  which `2 ≠ 0`.
* `TauCeti.isOpen_setOf_not_isSquare`: the nonsquares form an open subset of a proper normed field.
* `TauCeti.isUniformInducing_frobenius`: the Frobenius endomorphism of a normed field of
  exponential characteristic `p` is uniformly inducing.
* `TauCeti.isClosed_range_frobenius`: the `p`-th powers are closed in a complete normed field of
  exponential characteristic `p`.
-/

public section

namespace TauCeti

open scoped Topology in
/-- **The `n`-th powers are open in the units of a complete normed field** in which `n` is
nonzero. -/
theorem isOpen_range_powMonoidHom_units {K : Type*} [NormedField K] [CompleteSpace K] {n : ℕ}
    (hn : (n : K) ≠ 0) : IsOpen ((powMonoidHom n : Kˣ →* Kˣ).range : Set Kˣ) := by
  rcases NormedField.discreteTopology_or_nontriviallyNormedField K with h | ⟨⟨h', rfl⟩⟩
  · exact isOpen_discrete _
  have hd : HasStrictDerivAt (fun x : K ↦ x ^ n) ((n : ℕ) * (1 : K) ^ (n - 1)) 1 :=
    hasStrictDerivAt_pow n 1
  have hne : ((n : ℕ) * (1 : K) ^ (n - 1)) ≠ 0 := by simpa using hn
  have hmap := hd.map_nhds_eq hne
  have hrange : Set.range (fun x : K ↦ x ^ n) ∈ 𝓝 (1 : K) := by
    have := Filter.range_mem_map (m := fun x : K ↦ x ^ n) (f := 𝓝 (1 : K))
    rw [hmap] at this
    simpa using this
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset (Units.continuous_val.continuousAt.preimage_mem_nhds
      (by simpa using hrange)) ?_)
  rintro u ⟨x, hx⟩
  obtain ⟨w, rfl⟩ : IsUnit x :=
    (isUnit_pow_iff hn0).1 (by have h : x ^ n = u := hx; rw [h]; exact u.isUnit)
  exact ⟨w, Units.ext (by simpa using hx)⟩

/-- **The squares are open in the units of a complete normed field** in which `2` is nonzero. -/
theorem isOpen_square_units {K : Type*} [NormedField K] [CompleteSpace K]
    (h2 : (2 : K) ≠ 0) : IsOpen (Subgroup.square Kˣ : Set Kˣ) := by
  rw [square_eq_range_powMonoidHom]
  exact isOpen_range_powMonoidHom_units (n := 2) (by exact_mod_cast h2)

/-- The set of nonsquares in a proper normed field is open (as the complement of the closed range
of `x ↦ x ^ 2`). -/
theorem isOpen_setOf_not_isSquare (K : Type*) [NormedField K] [ProperSpace K] :
    IsOpen {z : K | ¬IsSquare z} := by
  have hrange : Set.range (fun x : K ↦ x ^ 2) = {z : K | IsSquare z} := by
    ext z
    simp only [Set.mem_range, Set.mem_ofPred_eq, isSquare_iff_exists_sq, eq_comm]
  simpa [hrange, Set.compl_def] using (isClosedMap_pow K 2).isClosed_range.isOpen_compl

section Frobenius

variable {K : Type*} [NormedField K] (p : ℕ) [ExpChar K p]

/-- The Frobenius endomorphism of a normed field of exponential characteristic `p` is uniformly
inducing. -/
theorem isUniformInducing_frobenius : IsUniformInducing (frobenius K p) := by
  have hp : p ≠ 0 := (expChar_pos K p).ne'
  have h (x y : K) : dist (frobenius K p x) (frobenius K p y) = dist x y ^ p := by
    rw [dist_eq_norm, ← map_sub, frobenius_def, norm_pow, dist_eq_norm]
  rw [Metric.isUniformInducing_iff, Metric.uniformContinuous_iff]
  simp_rw [h]
  refine ⟨fun ε hε ↦ ⟨min ε 1, by positivity, fun {x y} hxy ↦ ?_⟩, fun δ hδ ↦
    ⟨δ ^ p, by positivity, fun {x y} hxy ↦ lt_of_pow_lt_pow_left₀ p hδ.le hxy⟩⟩
  exact (pow_le_of_le_one dist_nonneg (hxy.le.trans (min_le_right _ _)) hp).trans_lt
    (hxy.trans_le (min_le_left _ _))

/-- The `p`-th powers are closed in a complete normed field of exponential characteristic `p`. -/
theorem isClosed_range_frobenius [CompleteSpace K] : IsClosed (Set.range (frobenius K p)) :=
  (isUniformInducing_frobenius p).isComplete_range.isClosed

end Frobenius

end TauCeti
