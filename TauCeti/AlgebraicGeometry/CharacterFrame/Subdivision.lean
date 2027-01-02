/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Rat.Defs
public import TauCeti.AlgebraicGeometry.CharacterFrame.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rays, subdivisions, and conflict counts

A *ray* in the axis lattice `ℤ^T` consists of a nonzero vector `r ≥ 0` and a positive integer `q`.
Subdividing a character frame `F` along a ray adds one new axis `∗` (represented by `none` in
`Option T`), assigns to each old index `j ∈ J` the remainder `⟨deg j, r⟩ % q` and to each old axis
`t ∈ T` the remainder `r t`, and measures vectors `c ∈ ℤ^(Option T)` by their height
`⟨c|_T, r⟩ - q * c none`.

This file defines rays, remainders, heights, and subdivisions (`CharacterFrame.IsSubdivision`),
constructs the canonical subdivision `CharacterFrame.subdivide` over any linearly ordered
`ℚ`-vector space, and proves:

* `CharacterFrame.subdivide_isSubdivision`, `CharacterFrame.subdivide_hasBounds`,
  `CharacterFrame.subdivide_refines`: the canonical subdivision has bounds and refines `F`, and
  leaves weights unchanged when `q = 1` (`CharacterFrame.subdivide_weight_eq_of_q_eq_one`).
* `CharacterFrame.IsSubdivision.refinesComparisons`: every subdivision preserves the refinement of
  comparisons over a base frame `F₀`.
* `CharacterFrame.exists_ray_conflictCount_lt`: if a comparison `d` has nonnegative weight at some
  point `x` and a negative coordinate at some axis of nonzero radius there, some ray with `q = 1`
  strictly decreases the conflict count of `d` along every subdivision.
-/

public section

namespace TauCeti

namespace CharacterFrame

/-- A *ray* in `ℤ^T`: a nonzero vector `r ≥ 0` together with a positive integer `q`. -/
@[ext]
structure Ray (T : Type*) where
  /-- The direction vector. -/
  r : T → ℤ
  /-- Every entry of the direction vector is nonnegative. -/
  r_nonneg : ∀ t, 0 ≤ r t
  /-- The direction vector is nonzero. -/
  r_ne_zero : r ≠ 0
  /-- The denominator. -/
  q : ℕ
  /-- The denominator is positive. -/
  q_pos : 0 < q

variable {X J T T₀ Γ : Type*}

namespace Ray

lemma exists_pos (ray : Ray T) : ∃ t : T, 0 < ray.r t := by
  by_contra h
  push Not at h
  apply ray.r_ne_zero
  ext t
  exact le_antisymm (h t) (ray.r_nonneg t)

lemma q_int_pos (ray : Ray T) : (0 : ℤ) < ray.q :=
  Int.natCast_pos.2 ray.q_pos

/-- The *remainder* of an extended index `i ∈ J ⊕ T` for a frame `F` along `ray`:
`⟨deg j, r⟩ mod q` for `j ∈ J`, and `r t` for an axis `t ∈ T`. -/
def remainder [Fintype T] (ray : Ray T) (F : CharacterFrame X J T Γ) : J ⊕ T → ℤ
  | .inl j => (∑ t, F.deg j t * ray.r t) % (ray.q : ℤ)
  | .inr t => ray.r t

@[simp]
lemma remainder_inl [Fintype T] (ray : Ray T) (F : CharacterFrame X J T Γ) (j : J) :
    ray.remainder F (.inl j) = (∑ t, F.deg j t * ray.r t) % (ray.q : ℤ) := (rfl)

@[simp]
lemma remainder_inr [Fintype T] (ray : Ray T) (F : CharacterFrame X J T Γ) (t : T) :
    ray.remainder F (.inr t) = ray.r t := (rfl)

lemma remainder_nonneg [Fintype T] (ray : Ray T) (F : CharacterFrame X J T Γ) (i : J ⊕ T) :
    0 ≤ ray.remainder F i := by
  cases i with
  | inl j => exact Int.emod_nonneg _ (ne_of_gt ray.q_int_pos)
  | inr t => exact ray.r_nonneg t

lemma remainder_inl_lt [Fintype T] (ray : Ray T) (F : CharacterFrame X J T Γ) (j : J) :
    ray.remainder F (.inl j) < (ray.q : ℤ) :=
  Int.emod_lt_of_pos _ ray.q_int_pos

lemma remainder_lt_of_r_lt [Fintype T] (ray : Ray T) (F : CharacterFrame X J T Γ)
    (hr : ∀ t, ray.r t < (ray.q : ℤ)) (i : J ⊕ T) : ray.remainder F i < (ray.q : ℤ) := by
  cases i with
  | inl j => exact ray.remainder_inl_lt F j
  | inr t => exact hr t

lemma remainder_inl_eq_zero_of_q_eq_one [Fintype T] (ray : Ray T) (hq : ray.q = 1)
    (F : CharacterFrame X J T Γ) (j : J) : ray.remainder F (.inl j) = 0 := by
  simp [hq]

/-- The *height* homomorphism `ℤ^(Option T) →+ ℤ`, sending `c` to `⟨c|_T, r⟩ - q * c none`. -/
def height [Fintype T] (ray : Ray T) : (Option T → ℤ) →+ ℤ where
  toFun c := (∑ t, c (some t) * ray.r t) - (ray.q : ℤ) * c none
  map_zero' := by simp
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
    ring

lemma height_apply [Fintype T] (ray : Ray T) (c : Option T → ℤ) :
    ray.height c = (∑ t, c (some t) * ray.r t) - (ray.q : ℤ) * c none := (rfl)

@[simp]
lemma height_single_none [Fintype T] [DecidableEq T] (ray : Ray T) :
    ray.height (Pi.single none 1) = -(ray.q : ℤ) := by
  simp [height_apply]

@[simp]
lemma height_single_some [Fintype T] [DecidableEq T] (ray : Ray T) (t : T) :
    ray.height (Pi.single (some t) 1) = ray.r t := by
  simp [height_apply, Pi.single_apply]

/-- A vector in `ℤ^(Option T)` is determined by its restriction to `T` and its height. -/
lemma eq_of_some_eq_of_height_eq [Fintype T] (ray : Ray T) {c₁ c₂ : Option T → ℤ}
    (hsome : ∀ t, c₁ (some t) = c₂ (some t)) (hh : ray.height c₁ = ray.height c₂) :
    c₁ = c₂ := by
  funext t
  cases t with
  | some t => exact hsome t
  | none =>
    simp only [height_apply, hsome] at hh
    have hmul : (ray.q : ℤ) * c₁ none = (ray.q : ℤ) * c₂ none := by omega
    exact mul_left_cancel₀ (ne_of_gt ray.q_int_pos) hmul

end Ray

/-- `F'` (with axes `Option T`, where `none` is the new axis `∗`) is a *subdivision* of `F` along
`ray`: old characters are projections of new ones, heights of old characters are remainders,
active indices stay active, some old index of positive remainder becomes active at every point,
`∗` is active whenever an old active index has positive remainder, and when `∗` is active every
active old index was already active. -/
def IsSubdivision [Fintype T] [DecidableEq T] [AddCommGroup Γ]
    (F' : CharacterFrame X J (Option T) Γ) (F : CharacterFrame X J T Γ)
    (v : X → J → Γ) (ray : Ray T) : Prop :=
  (∀ j t, F'.deg j (some t) = F.deg j t) ∧
  (∀ i : J ⊕ T, ray.height (F'.char (i.map id some)) = ray.remainder F i) ∧
  (∀ x (i : J ⊕ T), F.IsActive v x i → F'.IsActive v x (i.map id some)) ∧
  (∀ x, ∃ i : J ⊕ T, 0 < ray.remainder F i ∧ F'.IsActive v x (i.map id some)) ∧
  (∀ x, (∃ i : J ⊕ T, F.IsActive v x i ∧ 0 < ray.remainder F i) → F'.IsActive v x (.inr none)) ∧
  (∀ x, F'.IsActive v x (.inr none) → ∀ i : J ⊕ T, F'.IsActive v x (i.map id some) →
    F.IsActive v x i)

lemma isSubdivision_iff [Fintype T] [DecidableEq T] [AddCommGroup Γ]
    (F' : CharacterFrame X J (Option T) Γ) (F : CharacterFrame X J T Γ)
    (v : X → J → Γ) (ray : Ray T) :
    F'.IsSubdivision F v ray ↔
      (∀ j t, F'.deg j (some t) = F.deg j t) ∧
      (∀ i : J ⊕ T, ray.height (F'.char (i.map id some)) = ray.remainder F i) ∧
      (∀ x (i : J ⊕ T), F.IsActive v x i → F'.IsActive v x (i.map id some)) ∧
      (∀ x, ∃ i : J ⊕ T, 0 < ray.remainder F i ∧ F'.IsActive v x (i.map id some)) ∧
      (∀ x, (∃ i : J ⊕ T, F.IsActive v x i ∧ 0 < ray.remainder F i) →
        F'.IsActive v x (.inr none)) ∧
      (∀ x, F'.IsActive v x (.inr none) → ∀ i : J ⊕ T, F'.IsActive v x (i.map id some) →
        F.IsActive v x i) :=
  Iff.rfl

section OrderedRat

/-! Monotonicity of rational scalar multiplication in a linearly ordered `ℚ`-vector space. -/

variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

private lemma qsmul_nonneg_of_nonneg_aux {q : ℚ} (hq : 0 ≤ q) {x : Γ} (hx : 0 ≤ x) :
    0 ≤ q • x := by
  have hmul : q.den • (q • x) = q.num.toNat • x := by
    rw [← Nat.cast_smul_eq_nsmul ℚ q.den, ← Nat.cast_smul_eq_nsmul ℚ q.num.toNat, smul_smul]
    congr 1
    rw [← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.2 hq), mul_comm]
    exact Rat.mul_den_eq_num q
  exact (nsmul_nonneg_iff q.pos.ne').1 (hmul ▸ nsmul_nonneg hx _)

private lemma zsmul_le_of_le_inv_qsmul {m : ℤ} (hm : 0 < m) {s a : Γ}
    (h : s ≤ ((m : ℚ)⁻¹) • a) : m • s ≤ a := by
  have hsub : 0 ≤ ((m : ℚ)⁻¹) • a - s := sub_nonneg.2 h
  have hqm : 0 ≤ (m : ℚ) := by positivity
  have hprod : 0 ≤ (m : ℚ) • (((m : ℚ)⁻¹) • a - s) := qsmul_nonneg_of_nonneg_aux hqm hsub
  have heq : (m : ℚ) • (((m : ℚ)⁻¹) • a - s) = a - m • s := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (by positivity), one_smul, Int.cast_smul_eq_zsmul]
  exact sub_nonneg.1 (heq ▸ hprod)

private lemma le_inv_qsmul_of_zsmul_le {m : ℤ} (hm : 0 < m) {s a : Γ}
    (h : m • s ≤ a) : s ≤ ((m : ℚ)⁻¹) • a := by
  have hsub : 0 ≤ a - m • s := sub_nonneg.2 h
  have hqm : 0 ≤ (m : ℚ)⁻¹ := by positivity
  have hprod : 0 ≤ ((m : ℚ)⁻¹) • (a - m • s) := qsmul_nonneg_of_nonneg_aux hqm hsub
  have heq : ((m : ℚ)⁻¹) • (a - m • s) = ((m : ℚ)⁻¹) • a - s := by
    rw [smul_sub, ← Int.cast_smul_eq_zsmul ℚ m s, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]
  exact sub_nonneg.1 (heq ▸ hprod)

private lemma zsmul_eq_zero_imp {m : ℤ} (hm : 0 < m) {x : Γ} (h : m • x = 0) : x = 0 := by
  have h1 := le_inv_qsmul_of_zsmul_le hm h.le
  have h2 := le_inv_qsmul_of_zsmul_le hm (show m • (-x) ≤ 0 by rw [smul_neg, h, neg_zero])
  simp only [smul_zero] at h1 h2
  exact le_antisymm h1 (neg_nonpos.1 h2)

end OrderedRat

section Subdivide

variable [Fintype J] [Fintype T]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

/-- The gap between the weight of an old index `i ∈ J ⊕ T` and its value (axes having value
`0`). -/
private def gap (F : CharacterFrame X J T Γ) (v : X → J → Γ) (x : X) : J ⊕ T → Γ
  | .inl j => F.weight x j - v x j
  | .inr t => F.radius x t

/-- The finset of old indices of positive remainder along `ray`. -/
private def posRemSet (F : CharacterFrame X J T Γ) (ray : Ray T) : Finset (J ⊕ T) :=
  Finset.univ.filter fun i ↦ 0 < ray.remainder F i

omit [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ] in
private lemma posRemSet_nonempty (F : CharacterFrame X J T Γ) (ray : Ray T) :
    (posRemSet F ray).Nonempty := by
  obtain ⟨t, ht⟩ := ray.exists_pos
  exact ⟨.inr t, by simp [posRemSet, ht]⟩

/-- The step size `s(x) = min { (rem i)⁻¹ • gap i | rem i > 0 }` of the canonical subdivision
along `ray` at `x`. -/
def stepSize (F : CharacterFrame X J T Γ) (v : X → J → Γ) (ray : Ray T) (x : X) : Γ :=
  (posRemSet F ray).inf' (posRemSet_nonempty F ray) fun i ↦
    ((ray.remainder F i : ℚ)⁻¹) • gap F v x i

private lemma stepSize_nonneg {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    (hb : F.HasBounds v) (ray : Ray T) (x : X) : 0 ≤ stepSize F v ray x := by
  refine Finset.le_inf' _ _ fun i hi ↦ ?_
  have hrem : 0 < ray.remainder F i := (Finset.mem_filter.1 hi).2
  have hgap : 0 ≤ gap F v x i := by
    cases i with
    | inl j => exact sub_nonneg.2 (hb.val_le_weight x j)
    | inr t => exact hb.radius_nonneg x t
  exact qsmul_nonneg_of_nonneg_aux (by positivity) hgap

private lemma rem_smul_stepSize_le_gap {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    (hb : F.HasBounds v) (ray : Ray T) (x : X) (i : J ⊕ T) :
    ray.remainder F i • stepSize F v ray x ≤ gap F v x i := by
  have hrem_nn := ray.remainder_nonneg F i
  rcases hrem_nn.eq_or_lt with h0 | hpos
  · rw [← h0, zero_smul]
    cases i with
    | inl j => exact sub_nonneg.2 (hb.val_le_weight x j)
    | inr t => exact hb.radius_nonneg x t
  · refine zsmul_le_of_le_inv_qsmul hpos ?_
    exact Finset.inf'_le _ (by simp [posRemSet, hpos])

omit [IsOrderedAddMonoid Γ] in
private lemma exists_pos_rem_eq_gap (F : CharacterFrame X J T Γ) (v : X → J → Γ)
    (ray : Ray T) (x : X) :
    ∃ i : J ⊕ T, 0 < ray.remainder F i ∧
      ray.remainder F i • stepSize F v ray x = gap F v x i := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' (posRemSet_nonempty F ray)
    (fun i ↦ ((ray.remainder F i : ℚ)⁻¹) • gap F v x i)
  have hpos : 0 < ray.remainder F i := (Finset.mem_filter.1 hi).2
  refine ⟨i, hpos, ?_⟩
  change ray.remainder F i • (posRemSet F ray).inf' _ _ = _
  rw [hmin, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- The canonical subdivision of `F` along `ray` with respect to `v`. -/
def subdivide (F : CharacterFrame X J T Γ) (v : X → J → Γ) (ray : Ray T) :
    CharacterFrame X J (Option T) Γ where
  deg j := fun
    | some t => F.deg j t
    | none => (∑ t, F.deg j t * ray.r t) / (ray.q : ℤ)
  radius x := fun
    | some t => F.radius x t - ray.r t • stepSize F v ray x
    | none => (ray.q : ℤ) • stepSize F v ray x

omit [IsOrderedAddMonoid Γ] in
@[simp]
lemma subdivide_deg_some (F : CharacterFrame X J T Γ) (v : X → J → Γ) (ray : Ray T)
    (j : J) (t : T) : (F.subdivide v ray).deg j (some t) = F.deg j t := (rfl)

omit [IsOrderedAddMonoid Γ] in
@[simp]
lemma subdivide_deg_none (F : CharacterFrame X J T Γ) (v : X → J → Γ) (ray : Ray T) (j : J) :
    (F.subdivide v ray).deg j none = (∑ t, F.deg j t * ray.r t) / (ray.q : ℤ) := (rfl)

omit [IsOrderedAddMonoid Γ] in
@[simp]
lemma subdivide_radius_some (F : CharacterFrame X J T Γ) (v : X → J → Γ) (ray : Ray T)
    (x : X) (t : T) :
    (F.subdivide v ray).radius x (some t) = F.radius x t - ray.r t • F.stepSize v ray x := (rfl)

omit [IsOrderedAddMonoid Γ] in
@[simp]
lemma subdivide_radius_none (F : CharacterFrame X J T Γ) (v : X → J → Γ) (ray : Ray T) (x : X) :
    (F.subdivide v ray).radius x none = (ray.q : ℤ) • F.stepSize v ray x := (rfl)

omit [IsOrderedAddMonoid Γ] in
lemma subdivide_weight (F : CharacterFrame X J T Γ) (v : X → J → Γ) (ray : Ray T)
    (x : X) (j : J) :
    (F.subdivide v ray).weight x j =
      F.weight x j - ray.remainder F (.inl j) • stepSize F v ray x := by
  simp only [weight_def, subdivide, Ray.remainder_inl]
  rw [Fintype.sum_option]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
  have hdiv : (∑ t, F.deg j t * ray.r t) / (ray.q : ℤ) * (ray.q : ℤ) +
      (∑ t, F.deg j t * ray.r t) % (ray.q : ℤ) = ∑ t, F.deg j t * ray.r t := by
    rw [mul_comm]; exact Int.mul_ediv_add_emod _ _
  have hsub : (∑ t, F.deg j t * ray.r t) / (ray.q : ℤ) * (ray.q : ℤ) =
      (∑ t, F.deg j t * ray.r t) - (∑ t, F.deg j t * ray.r t) % (ray.q : ℤ) := by omega
  rw [hsub, sub_smul]
  abel

omit [IsOrderedAddMonoid Γ] in
lemma subdivide_weight_eq_of_q_eq_one (F : CharacterFrame X J T Γ) (v : X → J → Γ)
    {ray : Ray T} (hq : ray.q = 1) (x : X) (j : J) :
    (F.subdivide v ray).weight x j = F.weight x j := by
  rw [subdivide_weight, ray.remainder_inl_eq_zero_of_q_eq_one hq, zero_smul, sub_zero]

omit [IsOrderedAddMonoid Γ] in
private lemma subdivide_isActive_map_iff (F : CharacterFrame X J T Γ) (v : X → J → Γ)
    (ray : Ray T) (x : X) (i : J ⊕ T) :
    (F.subdivide v ray).IsActive v x (i.map id some) ↔
      ray.remainder F i • stepSize F v ray x = gap F v x i := by
  cases i with
  | inl j =>
    simp only [Sum.map_inl, id_eq, isActive_inl, subdivide_weight, gap]
    constructor <;> intro h
    · rw [h]; abel
    · rw [h]; abel
  | inr t =>
    simp only [Sum.map_inr, isActive_inr, subdivide, Ray.remainder_inr, gap, sub_eq_zero]
    exact eq_comm

/-- The canonical subdivision has bounds whenever `F` does. -/
theorem subdivide_hasBounds {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    (hb : F.HasBounds v) (ray : Ray T) : (F.subdivide v ray).HasBounds v := by
  rw [hasBounds_iff]
  refine ⟨fun x t ↦ ?_, fun x j ↦ ?_⟩
  · cases t with
    | some t =>
      exact sub_nonneg.2 (rem_smul_stepSize_le_gap hb ray x (.inr t))
    | none =>
      exact zsmul_nonneg (stepSize_nonneg hb ray x) ray.q_int_pos.le
  · rw [subdivide_weight]
    have h := rem_smul_stepSize_le_gap hb ray x (.inl j)
    simp only [gap] at h
    exact le_sub_iff_add_le.2 (by rwa [← le_sub_iff_add_le'])

/-- The canonical subdivision refines `F` whenever `F` has bounds. -/
theorem subdivide_refines {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    (hb : F.HasBounds v) (ray : Ray T) : (F.subdivide v ray).Refines F := by
  rw [refines_iff]
  refine ⟨fun x j ↦ ?_, fun x hx ↦ ?_, fun i j hij ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [subdivide_weight]
    exact sub_le_self _ (zsmul_nonneg (stepSize_nonneg hb ray x) (ray.remainder_nonneg F (.inl j)))
  · have hs : stepSize F v ray x = 0 := by
      obtain ⟨t, ht⟩ := ray.exists_pos
      have hle := rem_smul_stepSize_le_gap hb ray x (.inr t)
      simp only [Ray.remainder_inr, gap, hx, Pi.zero_apply] at hle
      exact le_antisymm (by
        have := le_inv_qsmul_of_zsmul_le ht hle
        simpa only [smul_zero] using this) (stepSize_nonneg hb ray x)
    funext t
    cases t <;> simp [subdivide, hx, hs]
  · funext t
    cases t <;> simp [subdivide, hij]
  · funext t
    cases t <;> simp [subdivide, hj]
  · intro t
    cases t with
    | some t => exact hj t
    | none =>
      simp only [subdivide_deg_none, Pi.zero_apply]
      have hsum : ∑ t, F.deg j t * ray.r t ≤ 0 :=
        Finset.sum_nonpos fun t _ ↦ mul_nonpos_of_nonpos_of_nonneg (hj t) (ray.r_nonneg t)
      have hdiv := Int.mul_ediv_add_emod (∑ t, F.deg j t * ray.r t) (ray.q : ℤ)
      have hmod := Int.emod_nonneg (∑ t, F.deg j t * ray.r t) ray.q_int_pos.ne'
      nlinarith [ray.q_int_pos]

/-- The canonical subdivision satisfies `IsSubdivision` whenever `F` has bounds. -/
theorem subdivide_isSubdivision [DecidableEq T] {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    (hb : F.HasBounds v) (ray : Ray T) : (F.subdivide v ray).IsSubdivision F v ray := by
  refine ⟨fun _ _ ↦ rfl, fun i ↦ ?_, fun x i hi ↦ ?_, fun x ↦ ?_, fun x ⟨i, hi, hpos⟩ ↦ ?_,
    fun x hnone i hi ↦ ?_⟩
  · cases i with
    | inl j =>
      simp only [Sum.map_inl, id_eq, char_inl, Ray.height_apply, subdivide_deg_some,
        subdivide_deg_none, Ray.remainder_inl]
      have := Int.mul_ediv_add_emod (∑ t, F.deg j t * ray.r t) (ray.q : ℤ)
      omega
    | inr t => simp
  · rw [subdivide_isActive_map_iff]
    have hgap0 : gap F v x i = 0 := by
      cases i with
      | inl j => simp only [isActive_inl] at hi; simp [gap, hi]
      | inr t => simp only [isActive_inr] at hi; simp [gap, hi]
    have hrem_nn := ray.remainder_nonneg F i
    rcases hrem_nn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_smul, hgap0]
    · have hs : stepSize F v ray x = 0 := by
        have hle := rem_smul_stepSize_le_gap hb ray x i
        rw [hgap0] at hle
        exact le_antisymm (by
          simpa only [smul_zero] using le_inv_qsmul_of_zsmul_le hpos hle)
          (stepSize_nonneg hb ray x)
      rw [hs, smul_zero, hgap0]
  · obtain ⟨i, hpos, heq⟩ := exists_pos_rem_eq_gap F v ray x
    exact ⟨i, hpos, (subdivide_isActive_map_iff F v ray x i).2 heq⟩
  · have hgap0 : gap F v x i = 0 := by
      cases i with
      | inl j => simp only [isActive_inl] at hi; simp [gap, hi]
      | inr t => simp only [isActive_inr] at hi; simp [gap, hi]
    have hs : stepSize F v ray x = 0 := by
      have hle := rem_smul_stepSize_le_gap hb ray x i
      rw [hgap0] at hle
      exact le_antisymm (by
        simpa only [smul_zero] using le_inv_qsmul_of_zsmul_le hpos hle)
        (stepSize_nonneg hb ray x)
    simp [isActive_inr, subdivide, hs]
  · simp only [isActive_inr, subdivide] at hnone
    have hs : stepSize F v ray x = 0 := zsmul_eq_zero_imp ray.q_int_pos hnone
    rw [subdivide_isActive_map_iff, hs, smul_zero] at hi
    cases i with
    | inl j => simp only [isActive_inl]; exact (sub_eq_zero.1 hi.symm).symm
    | inr t => simp only [isActive_inr]; exact hi.symm

end Subdivide

section Comparisons

variable [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T] [Fintype T₀]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

omit [DecidableEq T] [IsOrderedAddMonoid Γ] in
private lemma sum_mul_rem_le {F : CharacterFrame X J T Γ} {F₀ : CharacterFrame X J T₀ Γ}
    {v : X → J → Γ} {ray : Ray T} {x : X} {d : J → ℤ} {j : J}
    (hb : F.HasBounds v) (hr : F.Refines F₀)
    (hrem0 : ∀ i : J ⊕ T, F.IsActive v x i → ray.remainder F i = 0)
    (hadm : ∀ i, ¬ F₀.IsActive v x (.inl i) → d i ≤ (Pi.single j 1 : J → ℤ) i) :
    ∑ i, d i * ray.remainder F (.inl i) ≤ ray.remainder F (.inl j) := by
  have hterm : ∀ i : J,
      d i * ray.remainder F (.inl i) ≤ (Pi.single j 1 : J → ℤ) i * ray.remainder F (.inl i) := by
    intro i
    by_cases hi : F.IsActive v x (.inl i)
    · simp [hrem0 (.inl i) hi]
    · exact mul_le_mul_of_nonneg_right
        (hadm i (hr.not_isActive_inl_of_not_isActive hb hi))
        (ray.remainder_nonneg F (.inl i))
  calc ∑ i, d i * ray.remainder F (.inl i)
      ≤ ∑ i, (Pi.single j 1 : J → ℤ) i * ray.remainder F (.inl i) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ray.remainder F (.inl j) := by simp [Pi.single_apply]

omit [DecidableEq J] [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
private lemma q_mul_sum_deg_none {F' : CharacterFrame X J (Option T) Γ}
    {F : CharacterFrame X J T Γ} {v : X → J → Γ} {ray : Ray T}
    (hsub : F'.IsSubdivision F v ray) (d : J → ℤ) :
    (ray.q : ℤ) * ∑ i, d i * F'.deg i none =
      (∑ s, (∑ i, d i * F.deg i s) * ray.r s) - ∑ i, d i * ray.remainder F (.inl i) := by
  have hi : ∀ i, (ray.q : ℤ) * F'.deg i none =
      (∑ s, F.deg i s * ray.r s) - ray.remainder F (.inl i) := fun i ↦ by
    have hh := hsub.2.1 (.inl i)
    simp only [Sum.map_inl, id_eq, char_inl, Ray.height_apply, hsub.1] at hh
    omega
  calc (ray.q : ℤ) * ∑ i, d i * F'.deg i none
      = ∑ i, d i * ((ray.q : ℤ) * F'.deg i none) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i, d i * ((∑ s, F.deg i s * ray.r s) - ray.remainder F (.inl i)) := by
        simp_rw [hi]
    _ = (∑ i, ∑ s, d i * (F.deg i s * ray.r s)) - ∑ i, d i * ray.remainder F (.inl i) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (∑ s, (∑ i, d i * F.deg i s) * ray.r s) - ∑ i, d i * ray.remainder F (.inl i) := by
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring

omit [IsOrderedAddMonoid Γ] in
/-- Every subdivision of a frame `F` that has bounds, refines `F₀`, and refines the comparisons
of `D` over `F₀` still refines those comparisons. -/
theorem IsSubdivision.refinesComparisons {F' : CharacterFrame X J (Option T) Γ}
    {F : CharacterFrame X J T Γ} {F₀ : CharacterFrame X J T₀ Γ} {v : X → J → Γ}
    {ray : Ray T} {D : Set (J → ℤ)}
    (hsub : F'.IsSubdivision F v ray) (hb : F.HasBounds v) (hr : F.Refines F₀)
    (hc : F.RefinesComparisons F₀ v D) : F'.RefinesComparisons F₀ v D := by
  rw [refinesComparisons_iff] at hc ⊢
  intro x d hd hadm hwt t ht
  cases t with
  | some t =>
    have htF : F.radius x t ≠ 0 := fun h0 ↦
      ht ((isActive_inr F' v x (some t)).1 (hsub.2.2.1 x (.inr t) ((isActive_inr F v x t).2 h0)))
    simp_rw [hsub.1]
    exact hc x d hd hadm hwt t htF
  | none =>
    have hrem0 : ∀ i : J ⊕ T, F.IsActive v x i → ray.remainder F i = 0 := fun i hi ↦ by
      by_contra hne
      exact ht ((isActive_inr F' v x none).1
        (hsub.2.2.2.2.1 x ⟨i, hi, lt_of_le_of_ne (ray.remainder_nonneg F i) (Ne.symm hne)⟩))
    have hdot_nn : 0 ≤ ∑ s, (∑ j, d j * F.deg j s) * ray.r s :=
      Finset.sum_nonneg fun s _ ↦ by
        rcases (ray.r_nonneg s).eq_or_lt with h0 | hpos
        · simp [← h0]
        · exact mul_nonneg (hc x d hd hadm hwt s fun hz ↦
            hpos.ne' (hrem0 (.inr s) ((isActive_inr F v x s).2 hz))) (ray.r_nonneg s)
    obtain ⟨j, hj⟩ := (isAdmissible_iff F₀ v x d).1 hadm
    have hrem_le := sum_mul_rem_le hb hr hrem0 hj
    have hq_mul := q_mul_sum_deg_none hsub d
    have hgt : -(ray.q : ℤ) < (ray.q : ℤ) * ∑ i, d i * F'.deg i none := by
      have := ray.remainder_inl_lt F j; omega
    by_contra hneg; push Not at hneg
    have := mul_le_mul_of_nonneg_left (show ∑ i, d i * F'.deg i none ≤ -1 by omega)
      ray.q_int_pos.le
    linarith

end Comparisons

section ConflictCount

variable [Fintype J] [Fintype T] [AddCommGroup Γ]

/-- The set of conflict pairs `(t, t')` of `d ∈ ℤ^J` for a frame `F`: axes with `δ t < 0 < δ t'`
that both have nonzero radius at some common point `x`. -/
noncomputable def conflictSet (F : CharacterFrame X J T Γ) (d : J → ℤ) : Finset (T × T) := by
  classical
  exact Finset.univ.filter fun p ↦
    (∑ j, d j * F.deg j p.1) < 0 ∧ 0 < (∑ j, d j * F.deg j p.2) ∧
      ∃ x, F.radius x p.1 ≠ 0 ∧ F.radius x p.2 ≠ 0

/-- The *conflict count* of `d ∈ ℤ^J` for `F`: the cardinality of `conflictSet F d`. -/
noncomputable def conflictCount (F : CharacterFrame X J T Γ) (d : J → ℤ) : ℕ :=
  (F.conflictSet d).card

lemma mem_conflictSet_iff (F : CharacterFrame X J T Γ) (d : J → ℤ) (p : T × T) :
    p ∈ F.conflictSet d ↔
      (∑ j, d j * F.deg j p.1) < 0 ∧ 0 < (∑ j, d j * F.deg j p.2) ∧
        ∃ x, F.radius x p.1 ≠ 0 ∧ F.radius x p.2 ≠ 0 := by
  classical
  simp [conflictSet]

/-- Construct a ray with `q = 1` supported on `{t₀, t₁}` orthogonal to `δ` when
`δ t₀ < 0 < δ t₁`. -/
private def conflictRay [DecidableEq T] (δ : T → ℤ) {t₀ t₁ : T}
    (hδ₀ : δ t₀ < 0) (hδ₁ : 0 < δ t₁) : Ray T where
  r := δ t₁ • Pi.single t₀ 1 + (-δ t₀) • Pi.single t₁ 1
  r_nonneg t := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> linarith
  r_ne_zero h0 := by
    have hne : t₀ ≠ t₁ := fun h ↦ (h ▸ hδ₀).not_gt hδ₁
    have := congrFun h0 t₀
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hne,
      ite_true, ite_false, mul_one, mul_zero, add_zero, Pi.zero_apply] at this
    omega
  q := 1
  q_pos := Nat.one_pos

omit [Fintype J] in
private lemma exists_pos_coord_of_sum_nonneg [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {δ : T → ℤ} {ρ : T → Γ} (hρ : ∀ t, 0 ≤ ρ t) (hsum : 0 ≤ ∑ t, δ t • ρ t)
    {t₀ : T} (hr₀ : ρ t₀ ≠ 0) (hδ₀ : δ t₀ < 0) :
    ∃ t₁, ρ t₁ ≠ 0 ∧ 0 < δ t₁ := by
  have hr₀_pos : 0 < ρ t₀ := lt_of_le_of_ne (hρ t₀) (Ne.symm hr₀)
  have hterm₀ : δ t₀ • ρ t₀ < 0 := by
    have : 0 < (-δ t₀) • ρ t₀ := zsmul_pos hr₀_pos (by omega)
    simpa only [neg_smul, Left.neg_pos_iff] using this
  have hex : ∃ t₁, 0 < δ t₁ • ρ t₁ := by
    by_contra h; push Not at h
    have hlt := (Finset.sum_lt_sum (fun t _ ↦ h t) ⟨t₀, Finset.mem_univ t₀, hterm₀⟩).trans_eq
      Finset.sum_const_zero
    exact hlt.not_ge hsum
  obtain ⟨t₁, ht₁_pos⟩ := hex
  have hr₁_ne : ρ t₁ ≠ 0 := fun h0 ↦ by simp [h0] at ht₁_pos
  have hr₁_pos : 0 < ρ t₁ := lt_of_le_of_ne (hρ t₁) (Ne.symm hr₁_ne)
  refine ⟨t₁, hr₁_ne, ?_⟩
  by_contra hle; push Not at hle
  have : 0 ≤ (-δ t₁) • ρ t₁ := zsmul_nonneg hr₁_pos.le (by omega)
  rw [neg_smul, Left.nonneg_neg_iff] at this
  exact ht₁_pos.not_ge this

/-- If `F` has bounds, `⟨d, w(x)⟩ ≥ 0`, and some axis `t` with nonzero radius at `x` has
`(∑ j, d j • deg j) t < 0`, then some ray with `q = 1` strictly lowers the conflict count of `d`
along every subdivision. -/
theorem exists_ray_conflictCount_lt [DecidableEq T] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    (hb : F.HasBounds v) {d : J → ℤ} {x₀ : X} {t₀ : T}
    (hwt : 0 ≤ ∑ j, d j • F.weight x₀ j) (hr₀ : F.radius x₀ t₀ ≠ 0)
    (hδ₀ : ∑ j, d j * F.deg j t₀ < 0) :
    ∃ ray : Ray T, ray.q = 1 ∧
      ∀ F' : CharacterFrame X J (Option T) Γ, F'.IsSubdivision F v ray →
        F'.conflictCount d < F.conflictCount d := by
  let δ : T → ℤ := fun t ↦ ∑ j, d j * F.deg j t
  obtain ⟨t₁, hr₁_ne, hδ₁⟩ := exists_pos_coord_of_sum_nonneg (hb.radius_nonneg x₀)
    (by rwa [← F.sum_zsmul_weight]) hr₀ hδ₀
  let ray := conflictRay δ hδ₀ hδ₁
  refine ⟨ray, rfl, fun F' hsub ↦ ?_⟩
  have hδ_none : ∑ j, d j * F'.deg j none = 0 := by
    have hq_mul := q_mul_sum_deg_none hsub d
    have hrem := ray.remainder_inl_eq_zero_of_q_eq_one rfl F
    simp only [hrem, mul_zero, Finset.sum_const_zero, sub_zero, show (ray.q : ℤ) = 1 from rfl,
      one_mul] at hq_mul
    refine hq_mul.trans ?_
    simp only [ray, conflictRay, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  have hpair_none : ∀ x, F'.radius x (some t₀) = 0 ∨ F'.radius x (some t₁) = 0 := fun x ↦ by
    obtain ⟨i, hpos, hact⟩ := hsub.2.2.2.1 x
    cases i with
    | inl j => simp [ray.remainder_inl_eq_zero_of_q_eq_one rfl] at hpos
    | inr t =>
      simp only [Ray.remainder_inr, ray, conflictRay, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply] at hpos
      rw [Sum.map_inr, isActive_inr] at hact
      by_cases ht0 : t = t₀; · left; exact ht0 ▸ hact
      by_cases ht1 : t = t₁; · right; exact ht1 ▸ hact
      simp [ht0, ht1] at hpos
  let emb : Option T × Option T → T × T := fun p ↦ (p.1.getD t₀, p.2.getD t₀)
  have hmaps : ∀ p ∈ F'.conflictSet d, emb p ∈ (F.conflictSet d).erase (t₀, t₁) := fun p hp ↦ by
    rw [mem_conflictSet_iff] at hp; rcases hp with ⟨hp1, hp2, x, hx1, hx2⟩
    rcases p with ⟨a | a, b | b⟩
    · simp only [hδ_none, lt_self_iff_false] at hp1
    · simp only [hδ_none, lt_self_iff_false] at hp1
    · simp only [hδ_none, lt_self_iff_false] at hp2
    · refine Finset.mem_erase.2 ⟨fun heq ↦ (hpair_none x).elim
          ((Prod.mk.inj heq).1 ▸ hx1) ((Prod.mk.inj heq).2 ▸ hx2),
        (mem_conflictSet_iff F d (a, b)).2 ⟨by simpa only [hsub.1] using hp1,
          by simpa only [hsub.1] using hp2, x,
          fun h0 ↦ hx1 ((isActive_inr F' v x (some a)).1
            (hsub.2.2.1 x (.inr a) ((isActive_inr F v x a).2 h0))),
          fun h0 ↦ hx2 ((isActive_inr F' v x (some b)).1
            (hsub.2.2.1 x (.inr b) ((isActive_inr F v x b).2 h0)))⟩⟩
  have hinj : Set.InjOn emb (F'.conflictSet d : Set (Option T × Option T)) := by
    intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    rw [Finset.mem_coe, mem_conflictSet_iff] at hp₁ hp₂
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all [emb]
  exact lt_of_le_of_lt (Finset.card_le_card_of_injOn emb hmaps hinj)
    (Finset.card_erase_lt_of_mem ((mem_conflictSet_iff F d (t₀, t₁)).2 ⟨hδ₀, hδ₁, x₀, hr₀, hr₁_ne⟩))

end ConflictCount

end CharacterFrame

end TauCeti
