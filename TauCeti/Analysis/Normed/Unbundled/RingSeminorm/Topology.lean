/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import TauCeti.Algebra.Order.Ring.IsPowMul
import TauCeti.Topology.Algebra.LinearTopology
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# Topological rings whose topology is given by a ring seminorm

Let `f` be a ring seminorm on a ring `A` with a topology for which the sets `{f < ε}` form a basis
of neighbourhoods of zero. If `f` is power-multiplicative, the topologically nilpotent elements of
`A` are those with `f < 1`. If `f` is nonarchimedean, the topology of every subring of `{f ≤ 1}` is
linear. Where the real numbers play no role, values in more general ordered monoids and semifields
are allowed. The versions for the norm of a normed ring are in
`TauCeti.Analysis.Normed.Ring.UnitBall`.

## Main results

* `IsPowMul.apply_lt_one_of_isTopologicallyNilpotent`: a power-multiplicative function which is
  less than one near zero is less than one at topologically nilpotent elements.
* `IsPowMul.isTopologicallyNilpotent_iff_apply_lt_one`: if the topology near zero is that of a
  power-multiplicative seminorm `f`, the topologically nilpotent elements are those with `f < 1`.
* `IsPowMul.isTopologicallyNilpotent_subtype_iff_apply_lt_one`: the same for the elements of a
  subsemiring.
* `IsPowMul.exists_pow_eq_of_isTopologicallyNilpotent`: roots of topologically nilpotent elements
  exist in every subsemiring containing `{f < 1}` if they exist in the semiring.
* `IsNonarchimedean.isLinearTopology_of_forall_mem_apply_le_one`: if the topology near zero is that
  of a nonarchimedean ring seminorm `f`, the topology of every subring of `{f ≤ 1}` is linear.
* `IsPowMul.isLinearTopology_of_forall_mem_apply_le_one`: the same for a power-multiplicative ring
  seminorm on a commutative ring.
-/

public section

open Filter Topology

/-- A power-multiplicative function which is less than one near zero is less than one at every
topologically nilpotent element. -/
theorem IsPowMul.apply_lt_one_of_isTopologicallyNilpotent {A Γ : Type*} [MonoidWithZero A]
    [TopologicalSpace A] [MonoidWithZero Γ] [LinearOrder Γ] [ZeroLEOneClass Γ] [PosMulMono Γ]
    {f : A → Γ} (hpow : IsPowMul f) (hf : ∀ᶠ a in 𝓝 0, f a < 1) {a : A}
    (ha : IsTopologicallyNilpotent a) : f a < 1 := by
  obtain ⟨n, hn, hn₀⟩ := ((ha.eventually hf).and (eventually_ge_atTop 1)).exists
  rw [hpow a hn₀] at hn
  exact lt_of_not_ge fun h ↦ hn.not_ge (one_le_pow₀ h)

section Archimedean

variable {Γ : Type*} [Semifield Γ] [LinearOrder Γ] [IsStrictOrderedRing Γ] [ExistsAddOfLE Γ]
  [Archimedean Γ]

/-- **Topological nilpotence for a power-multiplicative seminorm.** If the topology near zero is
that of a power-multiplicative ring seminorm `f`, then `a` is topologically nilpotent exactly when
`f a < 1`. Any nonnegative power-multiplicative function `f` with values in an Archimedean ordered
semifield, such as `ℝ` or `ℝ≥0`, is allowed. -/
theorem IsPowMul.isTopologicallyNilpotent_iff_apply_lt_one {A F : Type*} [MonoidWithZero A]
    [TopologicalSpace A] [FunLike F A Γ] [NonnegHomClass F A Γ] {f : F} (hpow : IsPowMul f)
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : Γ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {a : A} :
    IsTopologicallyNilpotent a ↔ f a < 1 := by
  refine ⟨hpow.apply_lt_one_of_isTopologicallyNilpotent (hf.mem_of_mem one_pos),
    fun ha ↦ hf.tendsto_right_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε ha
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 1] with n hn hn₀
  exact (hpow a hn₀).trans_lt ((pow_le_pow_of_le_one (apply_nonneg f a) ha.le hn).trans_lt hm)

/-- Let the topology of a semiring near zero be that of a nonnegative power-multiplicative function
`f`. An element `a` of a subsemiring is topologically nilpotent for the subspace topology exactly
when `f a < 1`. -/
theorem IsPowMul.isTopologicallyNilpotent_subtype_iff_apply_lt_one {A S F : Type*} [Semiring A]
    [TopologicalSpace A] [SetLike S A] [SubsemiringClass S A] [FunLike F A Γ] [NonnegHomClass F A Γ]
    {f : F} (hpow : IsPowMul f)
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : Γ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {A' : S} {a : A'} :
    IsTopologicallyNilpotent a ↔ f (a : A) < 1 :=
  (IsInducing.subtypeVal.isTopologicallyNilpotent_map_iff
    (φ := SubsemiringClass.subtype A')).symm.trans
      (hpow.isTopologicallyNilpotent_iff_apply_lt_one hf)

end Archimedean

/-- Let `f` be a power-multiplicative function on a semiring which is less than one near zero, and
let `A'` be a subsemiring containing `{f < 1}`. If every topologically nilpotent element of the
semiring is a `q`-th power, then every topologically nilpotent element of `A'` is the `q`-th power
of an element of `A'`. -/
theorem IsPowMul.exists_pow_eq_of_isTopologicallyNilpotent {A S Γ : Type*} [Semiring A]
    [TopologicalSpace A] [SetLike S A] [SubsemiringClass S A] [MonoidWithZero Γ] [LinearOrder Γ]
    [ZeroLEOneClass Γ] [PosMulMono Γ] {f : A → Γ} (hpow : IsPowMul f) (hf : ∀ᶠ a in 𝓝 0, f a < 1)
    {A' : S} (hA' : ∀ a, f a < 1 → a ∈ A') {q : ℕ}
    (hroot : ∀ a : A, IsTopologicallyNilpotent a → ∃ b, b ^ q = a) {a : A'}
    (ha : IsTopologicallyNilpotent a) : ∃ b : A', b ^ q = a := by
  have ha' : IsTopologicallyNilpotent (a : A) :=
    (IsInducing.subtypeVal.isTopologicallyNilpotent_map_iff
      (φ := SubsemiringClass.subtype A')).2 ha
  obtain ⟨b, hb⟩ := hroot a ha'
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨a, Subtype.ext (by simpa using hb)⟩
  have h : f (a : A) < 1 := hpow.apply_lt_one_of_isTopologicallyNilpotent hf ha'
  rw [← hb, hpow b (Nat.one_le_iff_ne_zero.2 hq)] at h
  exact ⟨⟨b, hA' b (lt_of_not_ge fun h₁ ↦ h.not_ge (one_le_pow₀ h₁))⟩, Subtype.ext hb⟩

/-- Let the topology near zero of a ring be that of a nonarchimedean ring seminorm `f`. Then the
topology of every subring of `{f ≤ 1}` is linear: the sets `{f < ε}` are left ideals of the
subring. Any nonnegative submultiplicative nonarchimedean function `f` with values in a linearly
ordered monoid with zero is allowed. -/
theorem IsNonarchimedean.isLinearTopology_of_forall_mem_apply_le_one {A S F Γ : Type*} [Ring A]
    [TopologicalSpace A] [SetLike S A] [SubringClass S A] [MonoidWithZero Γ] [LinearOrder Γ]
    [MulPosMono Γ] [FunLike F A Γ] [NonnegHomClass F A Γ] [SubmultiplicativeHomClass F A Γ]
    {f : F} (hna : IsNonarchimedean f)
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : Γ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {A' : S}
    (hA' : ∀ a ∈ A', f a ≤ 1) : IsLinearTopology A' A' :=
  IsNonarchimedean.isLinearTopology (f := fun a : A' ↦ f a)
    (fun a b ↦ by simpa only [AddMemClass.coe_add] using hna a b)
    (by rw [nhds_subtype_eq_comap]; exact hf.comap Subtype.val)
    fun a b ↦ by
      rw [smul_eq_mul, MulMemClass.coe_mul]
      exact (map_mul_le_mul f _ _).trans
        (mul_le_of_le_one_left (apply_nonneg f _) (hA' a a.property))

/-- Let the topology near zero of a commutative ring be that of a power-multiplicative ring seminorm
`f`. Then the topology of every subring of `{f ≤ 1}` is linear. The seminorm is nonarchimedean,
since it is at most one on the natural numbers, which lie in the subring. -/
theorem IsPowMul.isLinearTopology_of_forall_mem_apply_le_one {A S F : Type*} [CommRing A]
    [TopologicalSpace A] [SetLike S A] [SubringClass S A] [FunLike F A ℝ] [RingSeminormClass F A ℝ]
    {f : F} (hpow : IsPowMul f)
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {A' : S}
    (hA' : ∀ a ∈ A', f a ≤ 1) : IsLinearTopology A' A' :=
  (hpow.isNonarchimedean_of_forall_natCast_le_one (map_add_le_add f) (map_mul_le_mul f) fun n ↦
    hA' n (natCast_mem A' n)).isLinearTopology_of_forall_mem_apply_le_one hf hA'
