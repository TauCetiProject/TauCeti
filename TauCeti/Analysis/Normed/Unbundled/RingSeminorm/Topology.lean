/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Algebra.LinearTopology
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# Topological rings whose topology is given by a ring seminorm

Let `f` be a ring seminorm on a ring `A` with a topology for which the sets `{f < ε}` form a basis
of neighbourhoods of zero. If `f` is power-multiplicative, the topologically nilpotent elements of
`A` are those with `f < 1`. If `f` is nonarchimedean, the topology of every subring of `{f ≤ 1}` is
linear. The versions for the norm of a normed ring are in
`TauCeti.Analysis.Normed.Ring.UnitBall`.

## Main results

* `IsPowMul.apply_lt_one_of_isTopologicallyNilpotent`: a power-multiplicative function which is
  less than one near zero is less than one at topologically nilpotent elements.
* `IsPowMul.isTopologicallyNilpotent_iff_apply_lt_one`: if the topology near zero is that of a
  power-multiplicative seminorm `f`, the topologically nilpotent elements are those with `f < 1`.
* `IsPowMul.isTopologicallyNilpotent_subtype_iff_apply_lt_one`: the same for the elements of a
  subring.
* `IsNonarchimedean.isLinearTopology_of_forall_mem_apply_le_one`: if the topology near zero is that
  of a nonarchimedean ring seminorm `f`, the topology of every subring of `{f ≤ 1}` is linear.
* `IsPowMul.isLinearTopology_of_forall_mem_apply_le_one`: the same for a power-multiplicative ring
  seminorm on an algebra over a local ring with finite residue field in which a generator of the
  maximal ideal vanishes.
-/

public section

open Filter Topology

/-- A power-multiplicative function which is less than one near zero is less than one at every
topologically nilpotent element. -/
theorem IsPowMul.apply_lt_one_of_isTopologicallyNilpotent {A : Type*} [MonoidWithZero A]
    [TopologicalSpace A] {f : A → ℝ} (hpow : IsPowMul f) (hf : ∀ᶠ a in 𝓝 0, f a < 1) {a : A}
    (ha : IsTopologicallyNilpotent a) : f a < 1 := by
  obtain ⟨n, hn, hn₀⟩ := ((ha.eventually hf).and (eventually_ge_atTop 1)).exists
  rw [hpow a hn₀] at hn
  exact lt_of_not_ge fun h ↦ hn.not_ge (one_le_pow₀ h)

/-- **Topological nilpotence for a power-multiplicative seminorm.** If the topology near zero is
that of a power-multiplicative ring seminorm `f`, then `a` is topologically nilpotent exactly when
`f a < 1`. Any nonnegative power-multiplicative function `f` is allowed. -/
theorem IsPowMul.isTopologicallyNilpotent_iff_apply_lt_one {A F : Type*} [MonoidWithZero A]
    [TopologicalSpace A] [FunLike F A ℝ] [NonnegHomClass F A ℝ] {f : F} (hpow : IsPowMul f)
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {a : A} :
    IsTopologicallyNilpotent a ↔ f a < 1 := by
  refine ⟨hpow.apply_lt_one_of_isTopologicallyNilpotent (hf.mem_of_mem one_pos),
    fun ha ↦ hf.tendsto_right_iff.2 fun ε hε ↦ ?_⟩
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg f a) ha
  filter_upwards [hlim.eventually_lt_const hε, eventually_ge_atTop 1] with n hn hn₀
  exact (hpow a hn₀).trans_lt hn

/-- Let the topology of a ring near zero be that of a nonnegative power-multiplicative function `f`.
An element `a` of a subring is topologically nilpotent for the subspace topology exactly when
`f a < 1`. -/
theorem IsPowMul.isTopologicallyNilpotent_subtype_iff_apply_lt_one {A S F : Type*} [Ring A]
    [TopologicalSpace A] [SetLike S A] [SubringClass S A] [FunLike F A ℝ] [NonnegHomClass F A ℝ]
    {f : F} (hpow : IsPowMul f)
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {A' : S} {a : A'} :
    IsTopologicallyNilpotent a ↔ f (a : A) < 1 :=
  (IsInducing.subtypeVal.isTopologicallyNilpotent_map_iff
    (φ := SubringClass.subtype A')).symm.trans (hpow.isTopologicallyNilpotent_iff_apply_lt_one hf)

/-- Let the topology near zero of a ring be that of a nonarchimedean ring seminorm `f`. Then the
topology of every subring of `{f ≤ 1}` is linear: the sets `{f < ε}` are left ideals of the
subring. -/
theorem IsNonarchimedean.isLinearTopology_of_forall_mem_apply_le_one {A S F : Type*} [Ring A]
    [TopologicalSpace A] [SetLike S A] [SubringClass S A] [FunLike F A ℝ] [RingSeminormClass F A ℝ]
    {f : F} (hna : IsNonarchimedean f)
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {A' : S}
    (hA' : ∀ a ∈ A', f a ≤ 1) : IsLinearTopology A' A' :=
  IsNonarchimedean.isLinearTopology (f := fun a : A' ↦ f a) (fun a b ↦ hna a b)
    (by rw [nhds_subtype_eq_comap]; exact hf.comap Subtype.val)
    fun a b ↦ (map_mul_le_mul f _ _).trans
      (mul_le_of_le_one_left (apply_nonneg f _) (hA' a a.property))

open IsLocalRing in
/-- Let `A` be an algebra over a local ring with finite residue field in which a generator of the
maximal ideal vanishes. If the topology near zero is that of a power-multiplicative ring seminorm
`f`, then the topology of every subring of `{f ≤ 1}` is linear. -/
theorem IsPowMul.isLinearTopology_of_forall_mem_apply_le_one {O A S F : Type*} [CommRing O]
    [IsLocalRing O] [Finite (ResidueField O)] [CommRing A] [Algebra O A] [TopologicalSpace A]
    [SetLike S A] [SubringClass S A] [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F}
    (hpow : IsPowMul f) {π : O} (hO : maximalIdeal O ≤ Ideal.span {π})
    (hπ : algebraMap O A π = 0) {A' : S}
    (hA' : ∀ a ∈ A', f a ≤ 1)
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) :
    IsLinearTopology A' A' :=
  (hpow.isNonarchimedean_of_algebraMap_eq_zero hO hπ).isLinearTopology_of_forall_mem_apply_le_one
    hf hA'
