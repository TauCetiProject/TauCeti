/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.BondarevaShapley
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Analysis.Convex.Cone.Caratheodory
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Polyhedron.HoffmanKruskal
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Minimal balanced collections and the sharp Bondareva–Shapley theorem

A balanced collection is minimal precisely when its coalition incidence vectors are linearly
independent. In particular it determines its weights uniquely and has at most as many members
as there are players. We allow the grand coalition, so for a nonempty player set the collection
consisting of the grand coalition alone is also minimal balanced.

These weights are exactly the extreme points of the set of balanced weights. Although this set
is unbounded in the empty-coalition coordinate, its face where that coordinate vanishes is
compact. When the empty coalition has nonpositive worth, testing only the extreme points
therefore suffices to decide nonemptiness of the core.

## References

* L. S. Shapley, *On balanced sets and cores*, RAND RM-4601-PR (1965), Section 1,
  Lemma 2 and Theorem 2 (there only proper coalitions are considered).
-/

public section

open Finset Function
open scoped Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Set (Finset ι)} {w : Finset ι → ℝ}

/-- A collection of nonempty coalitions is balanced if it is the support of a balanced weight.
By nonnegativity, the support consists precisely of the coalitions of positive weight. -/
def IsBalancedCollection (C : Set (Finset ι)) : Prop :=
  ∅ ∉ C ∧ ∃ w, IsBalanced w ∧ support w = C

/-- A balanced collection excludes the empty coalition and admits weights supported exactly
on the collection. -/
theorem isBalancedCollection_iff :
    IsBalancedCollection C ↔ ∅ ∉ C ∧ ∃ w, IsBalanced w ∧ support w = C :=
  Iff.rfl

/-- The support of a balanced weight is a balanced collection exactly when the empty
coalition has zero weight. -/
@[simp]
theorem IsBalanced.isBalancedCollection_support_iff (hw : IsBalanced w) :
    IsBalancedCollection (support w) ↔ w ∅ = 0 := by
  rw [isBalancedCollection_iff, notMem_support]
  exact ⟨And.left, fun h ↦ ⟨h, w, hw, rfl⟩⟩

/-- Balance expressed as a nonnegative combination of incidence vectors giving the all-ones
vector. -/
theorem isBalanced_iff_sum_smul_eq_one :
    IsBalanced w ↔ 0 ≤ w ∧ ∑ S, w S • (fun i ↦ if i ∈ S then (1 : ℝ) else 0) = (1 : ι → ℝ) := by
  simp [isBalanced_iff, Pi.le_def, funext_iff, mul_ite, sum_filter]

private theorem IsBalanced.eq_of_linearIndepOn (hw : IsBalanced w) {z : Finset ι → ℝ}
    (hz : IsBalanced z) (hsub : support z ⊆ support w)
    (hli : LinearIndepOn ℝ (fun (S : Finset ι) i ↦ if i ∈ S then (1 : ℝ) else 0) (support w)) :
    z = w := by
  apply sub_eq_zero.mp
  refine funext (Fintype.linearIndepOn_iff.mp hli (z - w) (fun S hS ↦ ?_) ?_)
  · simp [support_subset_iff'.mp hsub S hS, notMem_support.mp hS]
  · simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, (isBalanced_iff_sum_smul_eq_one.mp hw).2,
      (isBalanced_iff_sum_smul_eq_one.mp hz).2, sub_self]

/-- A balanced collection is minimal under inclusion exactly when the incidence vectors of
its coalitions are linearly independent. -/
theorem IsBalancedCollection.minimal_iff_linearIndepOn (hC : IsBalancedCollection C) :
    Minimal IsBalancedCollection C ↔
      LinearIndepOn ℝ (fun (S : Finset ι) i ↦ if i ∈ S then (1 : ℝ) else 0) C := by
  obtain ⟨h0, w, hw, rfl⟩ := isBalancedCollection_iff.mp hC
  obtain ⟨hw₀, hw₁⟩ := isBalanced_iff_sum_smul_eq_one.mp hw
  constructor
  · intro hmin
    -- Conic Carathéodory preserves the covering equations and can only shrink the support.
    obtain ⟨z, hz, hzero, hsum, hli⟩ := exists_nonneg_sum_smul_eq_and_linearIndepOn
      (fun (S : Finset ι) i ↦ if i ∈ S then (1 : ℝ) else 0) hw₀
    have hsub : support z ⊆ support w := support_subset_iff'.mpr (by simpa using hzero)
    have hz' : IsBalancedCollection (support z) := isBalancedCollection_iff.mpr
      ⟨fun h ↦ h0 (hsub h), z, isBalanced_iff_sum_smul_eq_one.mpr ⟨hz, hsum.trans hw₁⟩, rfl⟩
    rwa [← hmin.eq_of_le hz' hsub]
  · intro hli
    refine ⟨hC, fun D hD hsub ↦ ?_⟩
    obtain ⟨-, z, hz, rfl⟩ := isBalancedCollection_iff.mp hD
    exact le_of_eq (congrArg support (hw.eq_of_linearIndepOn hz hsub hli).symm)

/-- The weights on a minimal balanced collection are unique. -/
theorem _root_.Minimal.existsUnique_isBalanced (hC : Minimal IsBalancedCollection C) :
    ∃! w, IsBalanced w ∧ support w = C := by
  have hli := hC.prop.minimal_iff_linearIndepOn.mp hC
  obtain ⟨-, w, hw, rfl⟩ := isBalancedCollection_iff.mp hC.prop
  refine ⟨w, ⟨hw, rfl⟩, ?_⟩
  rintro z ⟨hz, heq⟩
  exact hw.eq_of_linearIndepOn hz heq.le hli

/-- A minimal balanced collection contains at most as many coalitions as there are players. -/
theorem _root_.Minimal.ncard_le_of_isBalancedCollection (hC : Minimal IsBalancedCollection C) :
    C.ncard ≤ Fintype.card ι := by
  classical
  have hli := hC.prop.minimal_iff_linearIndepOn.mp hC
  rw [LinearIndepOn] at hli
  simpa only [Set.fintypeCard_eq_ncard, Module.finrank_pi] using hli.fintype_card_le_finrank

/-- A balanced weight is extreme exactly when the coalitions of positive weight have linearly
independent incidence vectors. -/
theorem IsBalanced.mem_extremePoints_iff_linearIndepOn (hw : IsBalanced w) :
    w ∈ Set.extremePoints ℝ {z : Finset ι → ℝ | IsBalanced z} ↔
      LinearIndepOn ℝ (fun (S : Finset ι) i ↦ if i ∈ S then (1 : ℝ) else 0) (support w) := by
  let A : Matrix ι (Finset ι) ℝ := fun i S ↦ if i ∈ S then 1 else 0
  have hA (z : Finset ι → ℝ) (i : ι) : (A *ᵥ z) i = ∑ S with i ∈ S, z S := by
    simp [A, Matrix.mulVec, dotProduct, sum_filter, ite_mul]
  -- Write each covering equation as two tight inequalities for the vertex criterion.
  let D := A.fromRows (-A)
  let b := Sum.elim (1 : ι → ℝ) (-1 : ι → ℝ)
  have heq : {z : Finset ι → ℝ | IsBalanced z} = {z | 0 ≤ z ∧ D *ᵥ z ≤ b} := by
    ext z
    simp [isBalanced_iff, D, b, Pi.le_def, Sum.forall, Matrix.neg_mulVec, hA,
      ← forall_and, le_antisymm_iff]
  have hDw : D *ᵥ w = b := by
    ext i
    cases i <;> simp [D, b, Matrix.neg_mulVec, hA, hw.sum_eq_one]
  rw [heq, Matrix.mem_extremePoints_nonneg_iff_forall_tight ⟨hw.nonneg, hDw.le⟩,
    Fintype.linearIndepOn_iff]
  refine forall_congr' fun c ↦ ?_
  rw [← and_imp, ← and_imp, and_comm]
  simp [hDw, D, b, Matrix.neg_mulVec, Sum.forall, hA, funext_iff, mul_ite, sum_filter]

/-- **Shapley's extreme point criterion.** The extreme balanced weights are precisely the
balanced weights supported on minimal balanced collections. In particular the empty coalition
has weight zero. -/
@[simp]
theorem mem_extremePoints_setOf_isBalanced_iff :
    w ∈ Set.extremePoints ℝ {z : Finset ι → ℝ | IsBalanced z} ↔
      IsBalanced w ∧ Minimal IsBalancedCollection (support w) := by
  constructor
  · intro h
    have hw : IsBalanced w := h.1
    have hli := hw.mem_extremePoints_iff_linearIndepOn.mp h
    have h0 : w ∅ = 0 := by
      by_contra hne
      exact hli.ne_zero (mem_support.mpr hne) (by ext; simp)
    exact ⟨hw, (hw.isBalancedCollection_support_iff.mpr h0).minimal_iff_linearIndepOn.mpr hli⟩
  · rintro ⟨hw, hmin⟩
    exact hw.mem_extremePoints_iff_linearIndepOn.mpr (hmin.prop.minimal_iff_linearIndepOn.mp hmin)

/-- The normalized balanced weights form a face: the empty-coalition weight is minimized there. -/
theorem isExtreme_setOf_isBalanced_empty_eq_zero :
    IsExtreme ℝ {w : Finset ι → ℝ | IsBalanced w} {w | IsBalanced w ∧ w ∅ = 0} := by
  let f : (Finset ι → ℝ) →ₗ[ℝ] ℝ := -LinearMap.proj ∅
  have h : ∀ w ∈ {w : Finset ι → ℝ | IsBalanced w}, f w ≤ 0 := by
    intro w hw
    simpa [f] using hw.nonneg ∅
  simpa [f] using f.isExtreme_setOf_eq_of_le h

/-- **Sharp Bondareva–Shapley theorem.** When the empty coalition has nonpositive worth, the
core is nonempty exactly when the balanced inequalities hold at all extreme balanced weights. -/
theorem core_nonempty_iff_forall_mem_extremePoints {v : Finset ι → ℝ} (hv : v ∅ ≤ 0) :
    (core v).Nonempty ↔
      ∀ w ∈ Set.extremePoints ℝ {w : Finset ι → ℝ | IsBalanced w}, ∑ S, w S * v S ≤ v univ := by
  rw [core_nonempty_iff_forall_isBalanced]
  refine ⟨fun h w hw ↦ h w hw.1, fun h w hw ↦ ?_⟩
  obtain ⟨z, hz, hz₀, heq⟩ := hw.exists_empty_eq_zero
  obtain ⟨u, hu, hmax⟩ := isCompact_setOf_isBalanced_empty_eq_zero.exists_mem_extremePoints_isMaxOn
    ⟨z, hz, hz₀⟩ (LinearMap.toContinuousLinearMap (dotProductEquiv ℝ _ v))
  have hzu := hmax (a := z) ⟨hz, hz₀⟩
  simp only [Set.mem_ofPred_eq, LinearMap.coe_toContinuousLinearMap', dotProductEquiv_apply_apply]
    at hzu
  calc
    ∑ S, w S * v S = z ⬝ᵥ v + w ∅ * v ∅ :=
      (congrArg (· ⬝ᵥ v) heq).trans (by rw [add_dotProduct, single_dotProduct])
    _ ≤ z ⬝ᵥ v := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hw.nonneg ∅) hv)
    _ ≤ u ⬝ᵥ v := by simpa only [dotProduct_comm v] using hzu
    _ ≤ v univ := h u
      (isExtreme_setOf_isBalanced_empty_eq_zero.extremePoints_subset_extremePoints hu)

/-! With one player and worth one only at the empty coalition, every extreme balanced
inequality holds but the core is empty. -/

example :
    let v : Finset (Fin 1) → ℝ := Pi.single ∅ 1
    ¬ (core v).Nonempty ∧
      ∀ w ∈ Set.extremePoints ℝ {w : Finset (Fin 1) → ℝ | IsBalanced w},
        ∑ S, w S * v S ≤ v univ := by
  intro v
  constructor
  · intro h
    have hv : 0 < v ∅ := by simp [v]
    exact hv.not_ge (empty_nonpos_of_core_nonempty h)
  · intro w hw
    obtain ⟨hb, hmin⟩ := mem_extremePoints_setOf_isBalanced_iff.mp hw
    have h0 := hb.isBalancedCollection_support_iff.mp hmin.prop
    simp [v, Pi.single_apply, mul_ite, h0]

end TauCeti
