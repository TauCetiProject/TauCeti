/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import TauCeti.LinearAlgebra.Determinant.RankOne

/-!
# Rank-one coordinates on a pointwise hyperplane stabilizer

For a nonzero linear form `l`, a linear automorphism fixing `ker l` pointwise is uniquely
of the form `x ↦ x + l(x) • u`, with `1 + l(u) ≠ 0`. A vector `e` with `l(e) = 1` splits
these coordinates into a translation in `ker l` and a unit scaling the quotient. This
parametrizes the determinant-weighted sums over the stabilizer.
-/

public section

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A linear automorphism fixes the kernel of `l` pointwise exactly when its difference
from the identity is `l` times a vector. A vector `e` with `l e = 1` recovers that vector
as `g e - e`. -/
theorem mem_fixingSubgroup_ker_iff {l : V →ₗ[K] K} {e : V} (he : l e = 1)
    (g : V ≃ₗ[K] V) :
    g ∈ fixingSubgroup (V ≃ₗ[K] V) (l.ker : Set V) ↔ ∀ x, g x = x + l x • (g e - e) := by
  rw [mem_fixingSubgroup_iff]
  simp only [LinearEquiv.smul_def, SetLike.mem_coe, mem_ker]
  constructor
  · intro hg x
    have hx : l (x - l x • e) = 0 := by simp [he]
    have hh := hg _ hx
    rw [map_sub, map_smul] at hh
    calc
      g x = (g x - l x • g e) + l x • g e := (sub_add_cancel _ _).symm
      _ = _ := by rw [hh, smul_sub]; abel
  · intro hg x hx
    simp [hg x, hx]

section FiniteDimensional

variable [FiniteDimensional K V]

/-- The rank-one update of the identity with vector `u` and linear form `l`, when its
normal multiplier `1 + l u` is nonzero. -/
noncomputable def rankOneUpdate (l : V →ₗ[K] K) (u : V) (hu : 1 + l u ≠ 0) : V ≃ₗ[K] V :=
  LinearMap.equivOfIsUnitDet (f := 1 + l.smulRight u) (l.det_one_add_smulRight u ▸ hu.isUnit)

/-- A rank-one update acts by adding `l x • u` to `x`. -/
@[simp] theorem rankOneUpdate_apply (l : V →ₗ[K] K) (u : V) (hu : 1 + l u ≠ 0) (x : V) :
    l.rankOneUpdate u hu x = x + l x • u := by
  simp [rankOneUpdate]

/-- The determinant of a rank-one update is its multiplier on the one-dimensional quotient
by the kernel of the linear form (and is `1` for the zero form). -/
@[simp] theorem det_rankOneUpdate (l : V →ₗ[K] K) (u : V) (hu : 1 + l u ≠ 0) :
    (l.rankOneUpdate u hu : V →ₗ[K] V).det = 1 + l u := by
  rw [rankOneUpdate, LinearMap.coe_equivOfIsUnitDet, det_one_add_smulRight]

/-- Choosing `e` with `l e = 1` identifies the pointwise stabilizer of `ker l` with the
vectors `u` for which `1 + l u` is nonzero. This is a parametrization of the elements,
not an identification of the stabilizer with an additive subgroup. -/
noncomputable def rankOneUpdateEquiv (l : V →ₗ[K] K) (e : V) (he : l e = 1) :
    {u : V // 1 + l u ≠ 0} ≃ fixingSubgroup (V ≃ₗ[K] V) (l.ker : Set V) where
  toFun u := ⟨l.rankOneUpdate u u.property, by
    rw [mem_fixingSubgroup_iff]
    intro x hx
    simp [LinearEquiv.smul_def, mem_ker.mp hx]⟩
  invFun g := ⟨(g : V ≃ₗ[K] V) e - e, by
    let f : V ≃ₗ[K] V := g
    have hf := (mem_fixingSubgroup_ker_iff he f).mp g.property
    have hmap : (f : V →ₗ[K] V) = 1 + l.smulRight (f e - e) := by
      apply LinearMap.ext
      intro x
      simpa only [LinearEquiv.coe_coe, LinearMap.add_apply, one_apply_eq_self, smulRight_apply]
        using hf x
    have hdet := f.isUnit_det'.ne_zero
    rwa [hmap, det_one_add_smulRight] at hdet⟩
  left_inv u := by
    apply Subtype.ext
    simp [he]
  right_inv g := by
    apply Subtype.ext
    ext x
    rw [rankOneUpdate_apply]
    exact ((mem_fixingSubgroup_ker_iff he (g : V ≃ₗ[K] V)).mp g.property x).symm

/-- The automorphism at coordinate `u` in `rankOneUpdateEquiv` is the rank-one update by `u`. -/
@[simp] theorem coe_rankOneUpdateEquiv_apply (l : V →ₗ[K] K) (e : V) (he : l e = 1)
    (u : {u : V // 1 + l u ≠ 0}) :
    (l.rankOneUpdateEquiv e he u : V ≃ₗ[K] V) = l.rankOneUpdate u u.property := (rfl)

/-- Read the rank-one vector off the displacement of the transverse vector. -/
@[simp] theorem coe_rankOneUpdateEquiv_symm_apply (l : V →ₗ[K] K) (e : V) (he : l e = 1)
    (g : fixingSubgroup (V ≃ₗ[K] V) (l.ker : Set V)) :
    ((l.rankOneUpdateEquiv e he).symm g : V) = (g : V ≃ₗ[K] V) e - e := (rfl)

end FiniteDimensional

/-- A transverse vector splits the rank-one coordinates into a kernel vector and the
unit `1 + l u`. The inverse takes `(v, a)` to `v + (a - 1) • e`. -/
noncomputable def kerProdUnitsEquivRankOne (l : V →ₗ[K] K) (e : V) (he : l e = 1) :
    l.ker × Kˣ ≃ {u : V // 1 + l u ≠ 0} where
  toFun p := ⟨p.1 + ((p.2 : K) - 1) • e, by
    simp [mem_ker.mp p.1.property, he, add_comm (1 : K)]⟩
  invFun u := (⟨(u : V) - l u • e, by simp [he]⟩, Units.mk0 _ u.property)
  left_inv p := by
    have h : l ((p.1 : V) + ((p.2 : K) - 1) • e) = (p.2 : K) - 1 := by
      simp [mem_ker.mp p.1.property, he]
    apply Prod.ext
    · apply Subtype.ext
      simp [h]
    · apply Units.ext
      simp [h, add_comm (1 : K)]
  right_inv u := by
    apply Subtype.ext
    simp [add_sub_cancel_left]

/-- The vector associated to `(v, a)` under the split rank-one parametrization. -/
@[simp] theorem coe_kerProdUnitsEquivRankOne_apply (l : V →ₗ[K] K) (e : V) (he : l e = 1)
    (v : l.ker) (a : Kˣ) :
    (l.kerProdUnitsEquivRankOne e he (v, a) : V) = v + ((a : K) - 1) • e := (rfl)

/-- The first coordinate of an update is the component of its vector in the hyperplane. -/
@[simp] theorem coe_kerProdUnitsEquivRankOne_symm_fst (l : V →ₗ[K] K) (e : V) (he : l e = 1)
    (u : {u : V // 1 + l u ≠ 0}) :
    (((l.kerProdUnitsEquivRankOne e he).symm u).1 : V) = (u : V) - l u • e := (rfl)

/-- The second coordinate of an update is its normal multiplier. -/
@[simp] theorem coe_kerProdUnitsEquivRankOne_symm_snd (l : V →ₗ[K] K) (e : V) (he : l e = 1)
    (u : {u : V // 1 + l u ≠ 0}) :
    (((l.kerProdUnitsEquivRankOne e he).symm u).2 : K) = 1 + l u := (rfl)

end LinearMap
