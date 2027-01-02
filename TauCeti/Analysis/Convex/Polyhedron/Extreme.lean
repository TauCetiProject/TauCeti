/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Extreme points of a polyhedron

Let `f : ι → Module.Dual 𝕜 E` be a finite family of linear functionals on a vector space over a
linearly ordered field, and `c : ι → 𝕜`. The *polyhedron* they cut out is the intersection of
half-spaces

`P = {x | c j ≤ f j x for every j}`

(`TauCeti.polyhedron f c`). A constraint `j` is *active* at `x` when `f j x = c j`
(`TauCeti.activeSet f c x`).

The vertices of `P` are characterized by their active constraints: a point `x` of `P` is an
extreme point exactly when the only vector annihilated by every active functional at `x` is zero
(`TauCeti.mem_extremePoints_polyhedron_iff`). If some nonzero `w` is annihilated by the active
functionals, the inactive constraints have slack at `x`, so `x ± t w` stays in `P` for a small
`t > 0` and `x` is the midpoint of a nondegenerate segment. Conversely, if `x` lies in an open
segment of `P`, every active constraint is attained at both ends, so the segment is parallel to
a vector annihilated by the active functionals. In finite dimension this says that the active
functionals span the dual space.

For each set `s` of constraints, the points of `P` where every constraint in `s` is active form
an extreme subset of `P` (`TauCeti.isExtreme_polyhedron_inter_setOf_subset_activeSet`), the face
cut out by `s`. The extreme points of a face are therefore vertices of `P` at which every
constraint in `s` is active. Within the affine subspace where the constraints in `s` are active,
a nonempty face is cut out by the constraints `m ∉ s` active somewhere on it
(`TauCeti.polyhedron_inter_setOf_subset_activeSet_eq_of_nonempty`): if a point of that subspace
violated some constraint, the first constraint to become active along the segment from a point of
the face to it would be one of these.

## Main definitions

* `TauCeti.polyhedron f c`: the polyhedron `{x | ∀ j, c j ≤ f j x}`.
* `TauCeti.activeSet f c x`: the constraints active at `x`.

## Main results

* `TauCeti.convex_polyhedron`: a polyhedron is convex.
* `TauCeti.activeSet_comp`: relabelling the constraints pulls back the active constraints.
* `TauCeti.isExtreme_polyhedron_inter_setOf_subset_activeSet`: the face where a set of
  constraints is active is an extreme subset.
* `TauCeti.polyhedron_inter_setOf_subset_activeSet_eq_of_nonempty`: within the affine subspace
  where the constraints in `s` are active, a nonempty face is cut out by the constraints outside
  `s` that are active somewhere on it.
* `TauCeti.exists_pos_forall_add_smul_mem_polyhedron`: the inactive constraints leave room to move
  a little from a point in any direction that does not decrease the active ones.
* `TauCeti.exists_pos_add_smul_mem_polyhedron_iff`: the directions entering a polyhedron at a
  point are those on which the active functionals are nonnegative.
* `TauCeti.exists_lineMap_mem_polyhedron_mem_activeSet`: a segment that leaves the polyhedron does
  so through the wall of a constraint violated at its end.
* `TauCeti.exists_nonneg_sum_smul_eq_of_isMinOn`: a linear functional minimized over the
  polyhedron at `x` is a nonnegative combination of the functionals active at `x`, by Farkas' lemma.
* `TauCeti.mem_span_image_activeSet_of_isMinOn`: a linear functional minimized over the
  polyhedron at `x` is a linear combination of the functionals active at `x`.
* `TauCeti.mem_extremePoints_polyhedron_iff`: the vertices are the points of the polyhedron at
  which the active functionals have no common nonzero zero.
* `TauCeti.injOn_activeSet_extremePoints_polyhedron`,
  `TauCeti.finite_extremePoints_polyhedron`: a vertex is determined by its active constraints, so
  there are finitely many vertices.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Section 8.5.
-/

public section

open Set

namespace TauCeti

variable {𝕜 E ι : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The constraints `j` that are active at `x`, those with `f j x = c j`. -/
def activeSet (f : ι → Module.Dual 𝕜 E) (c : ι → 𝕜) (x : E) : Set ι :=
  {j | f j x = c j}

@[simp]
theorem mem_activeSet {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜} {x : E} {j : ι} :
    j ∈ activeSet f c x ↔ f j x = c j := Iff.rfl

/-- Listing the constraints along `e` pulls the active constraints back along `e`. -/
@[simp]
theorem activeSet_comp {ι' : Type*} {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜} (e : ι' → ι)
    (x : E) : activeSet (f ∘ e) (c ∘ e) x = e ⁻¹' activeSet f c x :=
  (rfl)

variable [LinearOrder 𝕜]

/-- The polyhedron `{x | ∀ j, c j ≤ f j x}` cut out by the half-spaces `c j ≤ f j x`. -/
def polyhedron (f : ι → Module.Dual 𝕜 E) (c : ι → 𝕜) : Set E :=
  {x | ∀ j, c j ≤ f j x}

variable {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜} {x : E} {j : ι}

@[simp]
theorem mem_polyhedron : x ∈ polyhedron f c ↔ ∀ j, c j ≤ f j x := Iff.rfl

/-- A constraint that is not active at a point of a polyhedron holds strictly there. -/
theorem lt_of_mem_polyhedron_of_notMem_activeSet (hx : x ∈ polyhedron f c)
    (hj : j ∉ activeSet f c x) : c j < f j x :=
  (mem_polyhedron.1 hx j).lt_of_ne fun h ↦ hj (mem_activeSet.2 h.symm)

variable [IsStrictOrderedRing 𝕜]

/-- A polyhedron is convex. -/
theorem convex_polyhedron : Convex 𝕜 (polyhedron f c) := by
  intro x hx y hy a b ha hb hab j
  calc c j = a * c j + b * c j := by rw [← add_mul, hab, one_mul]
    _ ≤ a * f j x + b * f j y := by gcongr <;> simp_all
    _ = f j (a • x + b • y) := by simp

/-- If `x` lies in the open segment between two points of a polyhedron, every constraint active
at `x` is active at both endpoints. -/
theorem mem_activeSet_of_mem_openSegment {x₁ x₂ : E} (hx₁ : x₁ ∈ polyhedron f c)
    (hx₂ : x₂ ∈ polyhedron f c) (hx : x ∈ openSegment 𝕜 x₁ x₂) (hj : j ∈ activeSet f c x) :
    j ∈ activeSet f c x₁ ∧ j ∈ activeSet f c x₂ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have h₁ := hx₁ j
  have h₂ := hx₂ j
  simp only [mem_activeSet, map_add, map_smul, smul_eq_mul] at hj ⊢
  have hsum : a * (f j x₁ - c j) + b * (f j x₂ - c j) = 0 := by
    linear_combination hj - c j * hab
  have e₁ : a * (f j x₁ - c j) = 0 := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 h₁), mul_nonneg hb.le (sub_nonneg.2 h₂)]
  have e₂ : b * (f j x₂ - c j) = 0 := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 h₁), mul_nonneg hb.le (sub_nonneg.2 h₂)]
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 e₁).resolve_left ha.ne'),
    sub_eq_zero.1 ((mul_eq_zero.1 e₂).resolve_left hb.ne')⟩

/-- The points of a polyhedron at which every constraint in `s` is active form an extreme subset
of the polyhedron: the face cut out by `s`. -/
theorem isExtreme_polyhedron_inter_setOf_subset_activeSet (s : Set ι) :
    IsExtreme 𝕜 (polyhedron f c) (polyhedron f c ∩ {x | s ⊆ activeSet f c x}) := by
  refine ⟨inter_subset_left, fun x₁ hx₁ x₂ hx₂ x hx hseg ↦ ?_⟩
  exact ⟨hx₁, fun j hj ↦ (mem_activeSet_of_mem_openSegment hx₁ hx₂ hseg (hx.2 hj)).1⟩

/-- **Slack of the inactive constraints.** At a point `x` of a polyhedron cut out by finitely many
half-spaces, there is `t > 0` such that, for `|s| ≤ t`, the point `x + s • w` stays in the
polyhedron as soon as the move does not decrease any constraint active at `x`. -/
theorem exists_pos_forall_add_smul_mem_polyhedron [Finite ι] (hx : x ∈ polyhedron f c) (w : E) :
    ∃ t > 0, ∀ s : 𝕜, |s| ≤ t → (∀ j ∈ activeSet f c x, 0 ≤ s * f j w) →
      x + s • w ∈ polyhedron f c := by
  have := Fintype.ofFinite ι
  -- The time `t = (1 + S)⁻¹` uses less than the slack of every inactive constraint, where `S`
  -- bounds every ratio `|f j w| / (f j x - c j)`.
  set S := ∑ j, |f j w| / (f j x - c j)
  have hterm (j : ι) : 0 ≤ |f j w| / (f j x - c j) :=
    div_nonneg (abs_nonneg _) (sub_nonneg.2 (hx j))
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hterm j
  refine ⟨(1 + S)⁻¹, inv_pos.2 (by linarith), fun s hs hact j ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  rcases (hx j).eq_or_lt with h | h
  · linarith [hact j h.symm]
  · have hle : |f j w| / (f j x - c j) ≤ S :=
      Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ j)
    rw [div_le_iff₀ (sub_pos.2 h)] at hle
    have hbound : (1 + S)⁻¹ * |f j w| ≤ f j x - c j := by
      rw [inv_mul_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg (f j w)]
    have : |s * f j w| ≤ (1 + S)⁻¹ * |f j w| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    linarith [neg_abs_le (s * f j w)]

/-- A direction `w` entering a polyhedron at `x` is nonnegative on every functional active at
`x`. -/
theorem nonneg_of_add_smul_mem_polyhedron {w : E} (hj : j ∈ activeSet f c x) {t : 𝕜}
    (ht : 0 < t) (hxw : x + t • w ∈ polyhedron f c) : 0 ≤ f j w := by
  have h := mem_polyhedron.1 hxw j
  rw [map_add, map_smul, smul_eq_mul, mem_activeSet.1 hj] at h
  exact nonneg_of_mul_nonneg_right (by linarith) ht

/-- **Directions entering a polyhedron.** At a point `x` of a polyhedron cut out by finitely many
half-spaces, moving in direction `w` stays in the polyhedron for some positive time exactly when
every functional active at `x` is nonnegative on `w`. -/
theorem exists_pos_add_smul_mem_polyhedron_iff [Finite ι] {w : E} (hx : x ∈ polyhedron f c) :
    (∃ t : 𝕜, 0 < t ∧ x + t • w ∈ polyhedron f c) ↔ ∀ j ∈ activeSet f c x, 0 ≤ f j w := by
  refine ⟨fun ⟨t, ht, hxw⟩ j hj ↦ nonneg_of_add_smul_mem_polyhedron hj ht hxw, fun hw ↦ ?_⟩
  obtain ⟨t, ht, hslack⟩ := exists_pos_forall_add_smul_mem_polyhedron hx w
  exact ⟨t, ht, hslack t (abs_of_pos ht).le fun j hj ↦ mul_nonneg ht.le (hw j hj)⟩

/-- **Minimizing functionals are nonnegative combinations of the active constraints.** If a
linear functional `g` attains its minimum over a polyhedron cut out by finitely many half-spaces
at a point `x`, then `g = ∑ j, μ j • f j` with `μ ≥ 0` supported on the constraints active at
`x`. -/
theorem exists_nonneg_sum_smul_eq_of_isMinOn [Fintype ι] (hx : x ∈ polyhedron f c)
    {g : Module.Dual 𝕜 E} (hg : IsMinOn g (polyhedron f c) x) :
    ∃ μ : ι → 𝕜, 0 ≤ μ ∧ (∀ j ∉ activeSet f c x, μ j = 0) ∧ ∑ j, μ j • f j = g := by
  classical
  set s := activeSet f c x
  -- `g` is nonnegative on the directions that do not decrease the active constraints, since the
  -- inactive constraints leave room to move from `x` in such a direction.
  have hdir (w : E) (hw : ∀ j, s.indicator (-f) j w ≤ 0) : (-g) w ≤ 0 := by
    obtain ⟨t, ht, hmem⟩ := (exists_pos_add_smul_mem_polyhedron_iff (w := w) hx).2 fun j hj ↦ by
      simpa [s, indicator_of_mem hj] using hw j
    have hle := isMinOn_iff.1 hg _ hmem
    simp only [map_add, map_smul, smul_eq_mul, le_add_iff_nonneg_right] at hle
    simpa using nonneg_of_mul_nonneg_right hle ht
  obtain ⟨μ, hμ, ν, hsum⟩ := (forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
    (s.indicator (-f)) (Empty.elim : Empty → Module.Dual 𝕜 E) (-g)).1 fun w hw _ ↦ hdir w hw
  refine ⟨s.indicator μ, indicator_nonneg fun j _ ↦ hμ j,
    fun j hj ↦ indicator_of_notMem hj μ, ?_⟩
  rw [← neg_neg g, ← hsum]
  simp [indicator_neg', ← indicator_smul_apply, ← indicator_smul_apply_left]

/-- **Minimizing functionals are spanned by the active constraints.** If a linear functional `g`
attains its minimum over a polyhedron cut out by finitely many half-spaces at a point `x`, then
`g` is a linear combination of the functionals of the constraints active at `x`. This is the linear
part of `TauCeti.exists_nonneg_sum_smul_eq_of_isMinOn`. -/
theorem mem_span_image_activeSet_of_isMinOn [Finite ι] (hx : x ∈ polyhedron f c)
    {g : Module.Dual 𝕜 E} (hg : IsMinOn g (polyhedron f c) x) :
    g ∈ Submodule.span 𝕜 (f '' activeSet f c x) := by
  have := Fintype.ofFinite ι
  obtain ⟨μ, -, hμ, hsum⟩ := exists_nonneg_sum_smul_eq_of_isMinOn hx hg
  exact Fintype.mem_span_image_iff_exists_fun_support.2
    ⟨μ, fun j hj ↦ by_contra fun h ↦ hj (hμ j h), hsum⟩

/-- **Vertices of a polyhedron.** A point `x` of a polyhedron cut out by finitely many
half-spaces is an extreme point exactly when the only vector annihilated by all the functionals
active at `x` is zero. -/
theorem mem_extremePoints_polyhedron_iff [Finite ι] :
    x ∈ extremePoints 𝕜 (polyhedron f c) ↔
      x ∈ polyhedron f c ∧ ∀ w, (∀ j ∈ activeSet f c x, f j w = 0) → w = 0 := by
  constructor
  · rintro ⟨hx, hext⟩
    refine ⟨hx, fun w hw ↦ ?_⟩
    -- The inactive constraints have slack at `x`, so `x ± t w` stays in the polyhedron for a
    -- small `t > 0`.
    obtain ⟨t, ht₀, hslack⟩ := exists_pos_forall_add_smul_mem_polyhedron hx w
    have hmem (s : 𝕜) (hs : |s| ≤ t) : x + s • w ∈ polyhedron f c :=
      hslack s hs fun j hj ↦ by simp [hw j hj]
    have hseg : x ∈ openSegment 𝕜 (x + t • w) (x + (-t) • w) :=
      ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, ← smul_assoc, ← smul_assoc,
          ← add_smul]
        norm_num⟩
    have h := hext (hmem t (abs_of_pos ht₀).le) (hmem (-t) (by simp [abs_of_pos ht₀])) hseg
    exact (smul_eq_zero.1 (add_eq_left.1 h)).resolve_left ht₀.ne'
  · rintro ⟨hx, hker⟩
    refine mem_extremePoints_iff_left.2 ⟨hx, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    refine (sub_eq_zero.1 (hker _ fun j hj ↦ ?_))
    rw [map_sub, mem_activeSet.1 (mem_activeSet_of_mem_openSegment hx₁ hx₂ hseg hj).1,
      mem_activeSet.1 hj, sub_self]

/-- **A vertex is determined by its active constraints.** Two vertices of a polyhedron cut out by
finitely many half-spaces at which the same constraints are active are equal. -/
theorem injOn_activeSet_extremePoints_polyhedron [Finite ι] :
    InjOn (activeSet f c) (extremePoints 𝕜 (polyhedron f c)) := by
  intro x hx y _ hxy
  refine sub_eq_zero.1 ((mem_extremePoints_polyhedron_iff.1 hx).2 (x - y) fun j hj ↦ ?_)
  have hj' := hxy ▸ hj
  rw [mem_activeSet] at hj hj'
  rw [map_sub, hj, hj', sub_self]

/-- A polyhedron cut out by finitely many half-spaces has finitely many vertices. -/
theorem finite_extremePoints_polyhedron [Finite ι] : (extremePoints 𝕜 (polyhedron f c)).Finite :=
  Set.Finite.of_finite_image (Set.toFinite _) injOn_activeSet_extremePoints_polyhedron


/-- The segment from a point `x` of a polyhedron to a point `y` outside it leaves the polyhedron
through the wall of a constraint that `y` violates. -/
theorem exists_lineMap_mem_polyhedron_mem_activeSet [Finite ι] {y : E} (hx : x ∈ polyhedron f c)
    (hy : y ∉ polyhedron f c) :
    ∃ k, f k y < c k ∧ ∃ t : 𝕜, 0 ≤ t ∧ t ≤ 1 ∧
      AffineMap.lineMap x y t ∈ polyhedron f c ∧ k ∈ activeSet f c (AffineMap.lineMap x y t) := by
  rw [mem_polyhedron] at hx hy
  push Not at hy
  -- Stop at the first of the violated constraints.
  obtain ⟨k, hk, hkmin⟩ := exists_min_image {k | f k y < c k}
    (fun k ↦ (f k x - c k) / (f k x - f k y)) (toFinite _) hy
  have hk0 : f k y < c k := hk
  have hden : 0 < f k x - f k y := by linarith [hx k]
  set t := (f k x - c k) / (f k x - f k y) with ht
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hx k)) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hval (l : ι) : f l (AffineMap.lineMap x y t) = f l x - t * (f l x - f l y) := by
    simp only [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul]
    ring
  refine ⟨k, hk0, t, ht0, ht1, mem_polyhedron.mpr fun l ↦ ?_, mem_activeSet.mpr ?_⟩
  · rw [hval]
    rcases lt_or_ge (f l y) (c l) with hl | hl
    · have hl' : 0 < f l x - f l y := by linarith [hx l]
      linarith [(le_div_iff₀ hl').mp (hkmin l hl)]
    · nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hl),
        mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (hx l))]
  · rw [hval, ht, div_mul_cancel₀ _ hden.ne', sub_sub_cancel]

/-- If a point `x` makes every constraint in `s` active but violates some constraint, and the face
cut out by `s` is nonempty, then `x` violates a constraint `m ∉ s` that is active somewhere on that
face: the segment from a point of the face to `x` leaves the polyhedron through one. -/
private theorem exists_notMem_lt_of_lt [Finite ι] {s : Set ι}
    (hs : (polyhedron f c ∩ {x | s ⊆ activeSet f c x}).Nonempty)
    (hxs : ∀ j ∈ s, f j x = c j) {k : ι} (hk : f k x < c k) :
    ∃ m ∉ s, (polyhedron f c ∩ {x | insert m s ⊆ activeSet f c x}).Nonempty ∧ f m x < c m := by
  obtain ⟨z, hzP, hzs⟩ := hs
  obtain ⟨m, hmx, t, -, -, htP, htm⟩ := exists_lineMap_mem_polyhedron_mem_activeSet hzP
    fun hx ↦ (mem_polyhedron.mp hx k).not_gt hk
  refine ⟨m, fun hm ↦ hmx.ne (hxs m hm), ⟨_, htP, insert_subset htm fun j hj ↦ ?_⟩, hmx⟩
  simp [AffineMap.lineMap_apply_module', mem_activeSet.mp (hzs hj), hxs j hj]

/-- **Faces are cut out by the constraints meeting them.** Within the affine subspace where the
constraints in `s` are active, a nonempty face of a polyhedron cut out by finitely many
half-spaces is cut out by the constraints `m ∉ s` that are active somewhere on the face; the other
constraints are redundant there. -/
theorem polyhedron_inter_setOf_subset_activeSet_eq_of_nonempty [Finite ι] {s : Set ι}
    (hs : (polyhedron f c ∩ {x | s ⊆ activeSet f c x}).Nonempty) :
    polyhedron f c ∩ {x | s ⊆ activeSet f c x} =
      {x | (∀ j ∈ s, f j x = c j) ∧ ∀ m ∉ s,
        (polyhedron f c ∩ {x | insert m s ⊆ activeSet f c x}).Nonempty → c m ≤ f m x} := by
  refine Subset.antisymm (fun x hx ↦ ⟨fun j hj ↦ hx.2 hj, fun m _ _ ↦ hx.1 m⟩) ?_
  rintro x ⟨hxs, hxF⟩
  refine ⟨fun k ↦ ?_, fun j hj ↦ hxs j hj⟩
  by_contra! hk
  obtain ⟨m, hms, hm, hmx⟩ := exists_notMem_lt_of_lt hs hxs hk
  exact (hxF m hms hm).not_gt hmx

end TauCeti
