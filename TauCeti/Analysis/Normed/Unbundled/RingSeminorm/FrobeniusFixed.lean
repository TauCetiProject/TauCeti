/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.RingTheory.LocalRing.ResidueField.FrobeniusFixed

import Mathlib.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.CompatibleNorm
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.Topology.MetricSpace.Contracting
import TauCeti.Topology.Separation.Basic

/-!
# Approximate solutions of `a ^ q = a` in a complete algebra

Let `O` be a local ring whose residue field is finite with `q` elements, and let `A` be an
`O`-algebra in which the maximal ideal of `O` vanishes. Suppose that `A` is complete for a
power-multiplicative ring seminorm `f`. Then every `a` has a solution of `e ^ q = e` at distance at
most `f(a ^ q - a)`. If `f(a ^ q - a) < 1`, this is the fixed point of the `q`-th power map, which
is a contraction of the ball of radius `f(a ^ q - a)` around `a`. Otherwise one can take `e = 0`.

The solutions form the subalgebra `IsLocalRing.frobeniusFixedSubalgebra`.

## Main result

* `IsPowMul.exists_mem_frobeniusFixedSubalgebra_apply_sub_le`: approximate solutions are close to
  solutions.
-/

public section

open IsLocalRing Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {A : Type*}

local notation "q" => Nat.card (ResidueField O)

/-- **Approximate solutions of `a ^ q = a` are close to solutions.** Let `A` be complete and
separated for a power-multiplicative ring seminorm `f`. Then for every `a` there is a solution of
`e ^ q = e` with `f(a - e) ≤ f(a ^ q - a)`. -/
theorem IsPowMul.exists_mem_frobeniusFixedSubalgebra_apply_sub_le [CommRing A] [Algebra O A]
    {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} (hpow : IsPowMul f)
    (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A))
    [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T0Space A]
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) (a : A) :
    ∃ e ∈ frobeniusFixedSubalgebra h, f (a - e) ≤ f (a ^ q - a) := by
  have hq : 1 < q := Finite.one_lt_card
  have hna : IsNonarchimedean f := hpow.isNonarchimedean_of_forall_natCast_le_one fun n ↦ by
    simpa using hpow.apply_le_one_of_mem_frobeniusFixedSubalgebra
      (algebraMap_mem (frobeniusFixedSubalgebra h) (n : O))
  -- If `f(a ^ q - a) ≥ 1`, then `f(a) ≤ f(a ^ q - a)`, so that one can take `e = 0`.
  by_cases! ha : 1 ≤ f (a ^ q - a)
  · refine ⟨0, zero_mem _, ?_⟩
    rw [sub_zero]
    rcases eq_or_ne (f a) 1 with h1 | h1
    · exact h1.trans_le ha
    · exact (le_max_right _ _).trans_eq (hpow.apply_pow_sub_self hna hq h1).symm
  let N : RingNorm A := { RingSeminorm.ofClass f with
    eq_zero_of_map_eq_zero' := fun x hx ↦ hf.eq_of_apply_eq_zero (by simpa using hx) }
  -- By definition, the underlying function of `N` is `f`.
  have hN (x : A) : N x = f x := rfl
  let : NormedCommRing A := N.toNormedCommRingOfUniformity
    (N.uniformity_eq_of_hasBasis_nhds_zero (by simpa only [hN] using hf))
  have hnorm (x : A) : ‖x‖ = f x := (N.norm_toNormedCommRingOfUniformity _ x).trans (hN x)
  have : IsUltrametricDist A := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    fun x y ↦ by simpa only [hnorm] using hna x y
  rw [← hnorm] at ha
  set δ := ‖a ^ q - a‖
  have hsub (x y : A) : ‖x ^ q - y ^ q‖ = ‖x - y‖ ^ q := by
    have hxy := sub_pow_natCard_residueField_pow h x y 1
    rw [pow_one] at hxy
    rw [← hxy, hnorm, hnorm, hpow _ hq.le]
  -- The `q`-th power map is a contraction of the closed ball of radius `δ` around `a`.
  have hball {x y : A} (hx : x ∈ Metric.closedBall a δ) (hy : y ∈ Metric.closedBall a δ) :
      ‖x - y‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (dist_triangle_max x a y).trans (max_le hx (Metric.mem_closedBall'.1 hy))
  have hlip : LipschitzOnWith (‖a ^ q - a‖₊ ^ (q - 1)) (· ^ q) (Metric.closedBall a δ) :=
    .of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm, hsub, ← pow_sub_one_mul (Nat.ne_zero_of_lt hq)]
      push_cast
      gcongr
      exact hball hx hy
  have hmaps : Set.MapsTo (· ^ q) (Metric.closedBall a δ) (Metric.closedBall a δ) := fun x hx ↦ by
    refine (dist_triangle_max _ (a ^ q) _).trans (max_le ?_ (dist_eq_norm _ _).le)
    rw [dist_eq_norm, hsub, ← dist_eq_norm]
    exact (pow_le_pow_left₀ dist_nonneg hx q).trans
      (pow_le_of_le_one (norm_nonneg _) ha.le (Nat.ne_zero_of_lt hq))
  obtain ⟨e, he, hfix, -⟩ := hlip.exists_unique_isFixedPt_of_mapsTo
    (pow_lt_one₀ (M₀ := NNReal) zero_le ha (Nat.sub_pos_of_lt hq).ne') hmaps subset_rfl
    Metric.isClosed_closedBall.isComplete (Metric.nonempty_closedBall.2 (norm_nonneg _))
  refine ⟨e, mem_frobeniusFixedSubalgebra.2 hfix, ?_⟩
  simpa only [← hnorm, dist_eq_norm] using Metric.mem_closedBall'.1 he
