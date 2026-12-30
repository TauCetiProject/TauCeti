/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Topology.Algebra.TopologicallyNilpotent

import TauCeti.RingTheory.Perfect.Basic

/-!
# The closed unit ball of a nonarchimedean ring seminorm

Let `f` be a nonarchimedean ring seminorm on an `O`-algebra `A` with `f ≤ 1` on the image of `O`.
Then `{f ≤ 1}` is a subalgebra of `A`. If `f` is power-multiplicative, this subalgebra contains all
`n`-th roots in `A` of its elements, for `n ≠ 0`. So the `n`-th power map of the closed unit ball is
surjective if that of `A` is, and the closed unit ball of a perfect algebra is perfect.
Multiplication by a unit of the closed unit ball, or of a smaller submonoid, preserves `f`.

The other laws of a ring seminorm are not needed: `f` can be any nonnegative submultiplicative
nonarchimedean function on a semiring, and for the last statement any nonnegative submultiplicative
function on a monoid.

## Main definitions

* `IsNonarchimedean.unitClosedBall`: the subalgebra `{f ≤ 1}`.

## Main results

* `IsPowMul.pow_surjective_unitClosedBall`: the `n`-th power map of `{f ≤ 1}` is surjective if
  that of `A` is.
* `IsPowMul.perfectRing_unitClosedBall`: the closed unit ball of a perfect algebra is perfect.
* `IsPowMul.isTopologicallyNilpotent_iff_apply_lt_one`: if `f` is power-multiplicative and the sets
  `{f < ε}` are a basis of neighbourhoods of zero, then the topologically nilpotent elements are
  those with `f < 1`.
* `TauCeti.apply_mul_eq_of_isUnit`: multiplication by a unit of a submonoid on which `f ≤ 1`
  preserves `f`.
-/

public section

open Filter Topology

/-- Let `f` be a nonnegative submultiplicative function on a monoid, for instance a ring seminorm.
If `f ≤ 1` on a submonoid `M`, for instance on a subring or a subalgebra, then multiplication by a
unit of `M` preserves `f`. -/
theorem TauCeti.apply_mul_eq_of_isUnit {A F S : Type*} [Monoid A] [FunLike F A ℝ]
    [NonnegHomClass F A ℝ] [SubmultiplicativeHomClass F A ℝ] {f : F} [SetLike S A]
    [SubmonoidClass S A] {M : S} (hM : ∀ a ∈ M, f a ≤ 1) {u : M} (hu : IsUnit u) (a : A) :
    f ((u : A) * a) = f a := by
  have hle (v : M) (a : A) : f ((v : A) * a) ≤ f a :=
    (map_mul_le_mul f _ _).trans (mul_le_of_le_one_left (apply_nonneg f a) (hM _ v.property))
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  refine (hle u a).antisymm ?_
  simpa only [← mul_assoc, ← MulMemClass.coe_mul, hv, OneMemClass.coe_one, one_mul] using
    hle v ((u : A) * a)

variable {O A F : Type*} [CommSemiring O] [Semiring A] [Algebra O A] [FunLike F A ℝ]
  [NonnegHomClass F A ℝ] [SubmultiplicativeHomClass F A ℝ] {f : F}

/-- **The closed unit ball `{f ≤ 1}`** of a nonarchimedean ring seminorm `f` on an `O`-algebra, as a
subalgebra. It is assumed that `f ≤ 1` on the image of `O`. Any nonnegative submultiplicative
nonarchimedean function `f` is allowed. -/
def IsNonarchimedean.unitClosedBall (hf : IsNonarchimedean f)
    (hO : ∀ a : O, f (algebraMap O A a) ≤ 1) : Subalgebra O A where
  carrier := {a | f a ≤ 1}
  mul_mem' ha hb := (map_mul_le_mul f _ _).trans <|
    (mul_le_mul ha hb (apply_nonneg f _) zero_le_one).trans_eq (one_mul 1)
  add_mem' ha hb := (hf _ _).trans (max_le ha hb)
  algebraMap_mem' := hO

variable {hf : IsNonarchimedean f} {hO : ∀ a : O, f (algebraMap O A a) ≤ 1}

@[simp]
theorem IsNonarchimedean.mem_unitClosedBall {a : A} : a ∈ hf.unitClosedBall hO ↔ f a ≤ 1 :=
  .rfl

namespace IsPowMul

/-- **Topological nilpotence for a power-multiplicative seminorm.** If the topology near zero is
that of a power-multiplicative ring seminorm `f`, then `a` is topologically nilpotent exactly when
`f a < 1`. Any nonnegative power-multiplicative function `f` is allowed. -/
theorem isTopologicallyNilpotent_iff_apply_lt_one {A F : Type*} [MonoidWithZero A]
    [TopologicalSpace A] [FunLike F A ℝ] [NonnegHomClass F A ℝ] {f : F} (hpow : IsPowMul f)
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {a : A} :
    IsTopologicallyNilpotent a ↔ f a < 1 := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ hf.tendsto_right_iff.2 fun ε hε ↦ ?_⟩
  · obtain ⟨n, hn, hn₀⟩ :=
      ((ha.eventually (hf.mem_of_mem one_pos)).and (eventually_ge_atTop 1)).exists
    have hn' : f a ^ n < 1 := (hpow a hn₀).symm.trans_lt hn
    exact lt_of_pow_lt_pow_left₀ n zero_le_one (by simpa using hn')
  · have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg f a) ha
    filter_upwards [hlim.eventually_lt_const hε, eventually_ge_atTop 1] with n hn hn₀
    exact (hpow a hn₀).trans_lt hn

/-- If `f` is power-multiplicative and every element of `A` is an `n`-th power, then every element
of the closed unit ball `{f ≤ 1}` is an `n`-th power in the closed unit ball. -/
theorem pow_surjective_unitClosedBall (hpow : IsPowMul f) {n : ℕ}
    (hA : Function.Surjective fun a : A ↦ a ^ n) :
    Function.Surjective fun a : hf.unitClosedBall hO ↦ a ^ n := fun a ↦ by
  obtain ⟨b, hb⟩ := hA a
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨a, Subtype.ext (by simpa using hb)⟩
  have hfb : f b ^ n ≤ 1 := by
    rw [← hpow b (Nat.one_le_iff_ne_zero.2 hn)]
    exact (congrArg f hb).trans_le (IsNonarchimedean.mem_unitClosedBall.1 a.property)
  exact ⟨⟨b, IsNonarchimedean.mem_unitClosedBall.2 <|
    (pow_le_one_iff_of_nonneg (apply_nonneg f b) hn).1 hfb⟩, Subtype.ext hb⟩

/-- **The closed unit ball of a perfect algebra is perfect** if `f` is power-multiplicative. -/
theorem perfectRing_unitClosedBall (hpow : IsPowMul f) {n : ℕ} [PerfectRing A n] :
    PerfectRing (hf.unitClosedBall hO) n where
  bijective_frobenius :=
    ⟨PerfectRing.injective_pow_of_submonoidClass (hf.unitClosedBall hO),
      hpow.pow_surjective_unitClosedBall PerfectRing.bijective_frobenius.surjective⟩

end IsPowMul
