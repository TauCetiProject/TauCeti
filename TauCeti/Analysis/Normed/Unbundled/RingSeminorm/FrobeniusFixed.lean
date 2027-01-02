/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
public import TauCeti.Analysis.Normed.Unbundled.RingSeminorm.Rpow
public import TauCeti.RingTheory.LocalRing.ResidueField.FrobeniusFixed

import Mathlib.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Group.CompatibleNorm
import TauCeti.Topology.MetricSpace.Contracting

/-!
# Seminorms and additive power maps

Let `O` be a local ring whose residue field is finite with `q` elements, and let `A` be an
`O`-algebra in which the maximal ideal of `O` vanishes. The `q`-th power map of `A` is the Frobenius
`TauCeti.IsLocalRing.frobeniusAlgHom`. Its `n`-th iterate is isometric from a power-multiplicative
ring seminorm `f` to the root `f ^ (1 / qⁿ)`.

More generally, let `A` be a ring whose `m`-th power map is additive, and suppose that `A` is
complete for a subadditive power-multiplicative function `f`. Then every `a` has a solution of
`e ^ m = e` at distance at most `f(a ^ m - a)`. If `m > 1` and `f(a ^ m - a) < 1`, this is the fixed
point of the `m`-th power map, which is a contraction of the ball of radius `f(a ^ m - a)` around
`a`. If `f(a ^ m - a) ≥ 1`, one can take `e = 0`. The function `f` is nonarchimedean for `m > 1`,
since the `m`-th power map is additive (`IsPowMul.isNonarchimedean_of_forall_add_pow_eq`).

For the Frobenius of an `O`-algebra as above, the solutions form the subalgebra
`TauCeti.IsLocalRing.frobeniusFixedSubalgebra`.

## Main results

* `IsPowMul.ringSeminormNthRoot_frobeniusAlgHom_pow`: the iterates of the Frobenius are isometric
  from `f` to its roots.
* `IsPowMul.exists_pow_eq_self_apply_sub_le`: approximate solutions of `a ^ m = a` are close to
  solutions.
-/

public section

open IsLocalRing TauCeti.IsLocalRing Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {A : Type*}

local notation "q" => Nat.card (ResidueField O)

/-- The `n`-th iterate of the Frobenius of an algebra over a local ring, whose residue field is
finite with `q` elements, is isometric from a power-multiplicative ring seminorm `f` to
`f ^ (1 / qⁿ)`. -/
theorem IsPowMul.ringSeminormNthRoot_frobeniusAlgHom_pow [CommRing A] [Algebra O A] {F : Type*}
    [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} (hpow : IsPowMul f)
    (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)) (n : ℕ) (a : A) :
    RingSeminorm.nthRoot f (q ^ n) ((frobeniusAlgHom h ^ n) a) = f a := by
  rw [frobeniusAlgHom_pow_apply, hpow.ringSeminormNthRoot_pow]

/-- **Approximate solutions of `a ^ m = a` are close to solutions**, if the `m`-th power map of the
ring `A` is additive. Let `A` be complete and separated for a subadditive power-multiplicative
function `f`, for instance a power-multiplicative ring seminorm. Then for every `a` there is a
solution of `e ^ m = e` with `f(a - e) ≤ f(a ^ m - a)`. -/
theorem IsPowMul.exists_pow_eq_self_apply_sub_le [Ring A] {f : A → ℝ} (hpow : IsPowMul f)
    (hadd : ∀ x y, f (x + y) ≤ f x + f y)
    [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T0Space A]
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε})
    {m : ℕ} (h : ∀ x y : A, (x + y) ^ m = x ^ m + y ^ m) (a : A) :
    ∃ e, e ^ m = e ∧ f (a - e) ≤ f (a ^ m - a) := by
  obtain hm | hm := le_or_gt m 1
  · have ha : a ^ m = a := by
      obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hm
      · exact eq_of_zero_eq_one (by simpa using h 0 0 : (1 : A) = 0).symm _ _
      · exact pow_one a
    exact ⟨a, ha, by rw [ha]⟩
  have hna := hpow.isNonarchimedean_of_forall_add_pow_eq hadd hm h
  -- The function `f` is a norm of the additive group of `A`.
  obtain ⟨N, rfl⟩ := hpow.exists_addGroupNorm_coe_eq hadd hf
  -- If `f(a ^ m - a) ≥ 1`, then `f(a) ≤ f(a ^ m - a)`, so that one can take `e = 0`.
  by_cases! ha : 1 ≤ N (a ^ m - a)
  · refine ⟨0, zero_pow (Nat.ne_zero_of_lt hm), ?_⟩
    rw [sub_zero]
    rcases eq_or_ne (N a) 1 with h1 | h1
    · exact h1.trans_le ha
    · exact (le_max_right _ _).trans_eq
        (hpow.apply_pow_sub_self hna (map_zero N).ge N.neg' hm h1).symm
  let : NormedAddCommGroup A := N.toNormedAddCommGroupOfUniformity
    (N.uniformity_eq_of_hasBasis_nhds_zero hf)
  have hnorm (x : A) : ‖x‖ = N x := N.norm_toNormedAddCommGroupOfUniformity _ x
  have : IsUltrametricDist A := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    fun x y ↦ by simpa only [hnorm] using hna x y
  rw [← hnorm] at ha
  have ha' : ‖a ^ m - a‖₊ < 1 := NNReal.coe_lt_one.1 (by simpa using ha)
  set δ := ‖a ^ m - a‖
  have hsub (x y : A) : ‖x ^ m - y ^ m‖ = ‖x - y‖ ^ m := by
    have hxy : (x - y) ^ m = x ^ m - y ^ m := by rw [eq_sub_iff_add_eq, ← h, sub_add_cancel]
    rw [← hxy, hnorm, hnorm, hpow _ hm.le]
  -- The `m`-th power map is a contraction of the closed ball of radius `δ` around `a`.
  have hball {x y : A} (hx : x ∈ Metric.closedBall a δ) (hy : y ∈ Metric.closedBall a δ) :
      ‖x - y‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (dist_triangle_max x a y).trans (max_le hx (Metric.mem_closedBall'.1 hy))
  have hlip : LipschitzOnWith (‖a ^ m - a‖₊ ^ (m - 1)) (· ^ m) (Metric.closedBall a δ) :=
    .of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm, hsub, ← pow_sub_one_mul (Nat.ne_zero_of_lt hm)]
      push_cast
      gcongr
      exact hball hx hy
  have hmaps : Set.MapsTo (· ^ m) (Metric.closedBall a δ) (Metric.closedBall a δ) := fun x hx ↦ by
    refine (dist_triangle_max _ (a ^ m) _).trans (max_le ?_ (dist_eq_norm _ _).le)
    rw [dist_eq_norm, hsub, ← dist_eq_norm]
    exact (pow_le_pow_left₀ dist_nonneg hx m).trans
      (pow_le_of_le_one (norm_nonneg _) ha.le (Nat.ne_zero_of_lt hm))
  obtain ⟨e, he, hfix, -⟩ := hlip.exists_unique_isFixedPt_of_mapsTo
    (pow_lt_one₀ zero_le ha' (Nat.sub_pos_of_lt hm).ne') hmaps subset_rfl
    Metric.isClosed_closedBall.isComplete (Metric.nonempty_closedBall.2 (norm_nonneg _))
  refine ⟨e, hfix, ?_⟩
  simpa only [← hnorm, dist_eq_norm] using Metric.mem_closedBall'.1 he
