/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import TauCeti.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projectivization.Independence

/-!
# Lines and their meets in projective space

For a division ring `K` and a `K`-module `V`, Mathlib calls a set of points of `ℙ K V` collinear
(`Projectivization.IsCollinear`) when it lies in the projectivization of a subspace of dimension
at most two. This file reads collinearity through the line spanned by two distinct points, the
two-dimensional submodule `x.submodule ⊔ y.submodule`, and derives the incidence facts on which
the classical configuration theorems rest.

## Main results

* `Projectivization.finrank_submodule_sup_submodule`: the line through two distinct points is
  two-dimensional.
* `Projectivization.rep_mem_span_pair_iff_submodule_le`: `z` lies on the line through `x` and
  `y` exactly when its representative lies in the span of their representatives.
* `Projectivization.isCollinear_of_forall_submodule_le`: a set lying on the line through two
  points is collinear.
* `Projectivization.IsCollinear.submodule_le_sup_of_mem_of_ne`: every point of a collinear set
  lies on the line through any two distinct points of the set.
* `Projectivization.isCollinear_triple_iff_submodule_le_sup`: three points `x, y, z` with
  `x ≠ y` are collinear exactly when `z` lies on the line through `x` and `y`.
* `Projectivization.mem_span_of_isCollinear_mk`: if the points of nonzero vectors `u, v, w` are
  collinear and the first two are distinct, then `w` lies in the span of `u` and `v`.
* `Projectivization.linearIndependent_iff_not_isCollinear_mk`: three nonzero vectors are linearly
  independent exactly when their points are not collinear.
* `Projectivization.meet_unique`: two lines through distinct pairs of points, the four points
  not being collinear, meet in at most one point.
* `Projectivization.exists_mk_eq_and_mk_rep_add_eq`: a third point `a'` of the line through
  distinct points `o` and `a` has representatives `w` of `a` and `o.rep + w` of `a'`.
* `Projectivization.exists_mk_rep_add_smul_eq`: such a point is the point of
  `o.rep + β • a.rep` for a nonzero scalar `β`.
* `Projectivization.isCollinear_mk_of_smul_add_smul_eq`: the points of `u`, `v` and
  `r • u + s • v` are collinear.
* `Projectivization.isCollinear_of_rank_le_two`: if `V` has rank at most two, every set of points
  is collinear.
* `Projectivization.isCollinear_mk_iff_det_eq_zero`: three points of the projective plane are
  collinear exactly when the determinant of their representatives is zero.

-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- If three points are not collinear, the first and second are different. -/
theorem ne₁₂_of_not_isCollinear {x y z : ℙ K V} (h : ¬ IsCollinear {x, y, z}) : x ≠ y := by
  rintro rfl
  simp [isCollinear_pair] at h

/-- If three points are not collinear, the first and third are different. -/
theorem ne₁₃_of_not_isCollinear {x y z : ℙ K V} (h : ¬ IsCollinear {x, y, z}) : x ≠ z := by
  rintro rfl
  simp [isCollinear_pair] at h

/-- If three points are not collinear, the second and third are different. -/
theorem ne₂₃_of_not_isCollinear {x y z : ℙ K V} (h : ¬ IsCollinear {x, y, z}) : y ≠ z := by
  rintro rfl
  simp [isCollinear_pair] at h

/-- A triple whose second point repeats the first is collinear. -/
theorem isCollinear_triple_self (x y : ℙ K V) : IsCollinear {x, x, y} := by
  simp [isCollinear_pair]

/-- A triple whose third point repeats the first is collinear. -/
theorem isCollinear_triple_left_self (x y : ℙ K V) : IsCollinear {x, y, x} := by
  simp [isCollinear_pair]

/-- A triple whose third point repeats the second is collinear. -/
theorem isCollinear_triple_right_self (x y : ℙ K V) : IsCollinear {x, y, y} := by
  simp [isCollinear_pair]

/-- The line through two distinct points of `ℙ K V` is two-dimensional. -/
theorem finrank_submodule_sup_submodule {x y : ℙ K V} (hxy : x ≠ y) :
    Module.finrank K ↥(x.submodule ⊔ y.submodule) = 2 := by
  rw [submodule_eq, submodule_eq, ← Submodule.span_insert,
    ← Matrix.range_cons_cons_empty x.rep y.rep ![],
    finrank_span_eq_card (linearIndependent_pair_iff_ne.2 hxy), Fintype.card_fin]

/-- A set of points lying on the line through two points `x` and `y` is collinear. -/
theorem isCollinear_of_forall_submodule_le {S : Set (ℙ K V)} (x y : ℙ K V)
    (h : ∀ z ∈ S, z.submodule ≤ x.submodule ⊔ y.submodule) : IsCollinear S := by
  refine ⟨(x.submodule ⊔ y.submodule).projectivization, ?_, ?_, fun z hz => ?_⟩
  · rw [Subspace.submodule.apply_symm_apply, submodule_eq, submodule_eq]
    infer_instance
  · rw [Subspace.submodule.apply_symm_apply]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    rw [finrank_submodule, finrank_submodule]
  · exact (Submodule.mem_projectivization_iff_submodule_le _ _).2 (h z hz)

/-- Every point of a collinear set lies on the line through any two distinct points of the set. -/
theorem IsCollinear.submodule_le_sup_of_mem_of_ne {S : Set (ℙ K V)} (hS : IsCollinear S)
    {x y z : ℙ K V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) :
    z.submodule ≤ x.submodule ⊔ y.submodule := by
  obtain ⟨M, hfin, hM, hSM⟩ := hS
  have hle (p : ℙ K V) (hp : p ∈ S) : p.submodule ≤ Subspace.submodule M := by
    rw [← Submodule.mem_projectivization_iff_submodule_le, Submodule.projectivization,
      OrderIso.symm_apply_apply]
    exact hSM hp
  have heq : x.submodule ⊔ y.submodule = Subspace.submodule M :=
    Submodule.eq_of_le_of_finrank_le (sup_le (hle x hx) (hle y hy))
      (hM.trans (finrank_submodule_sup_submodule hxy).ge)
  exact heq ▸ hle z hz

/-- Three points `x, y, z` with `x ≠ y` are collinear exactly when `z` lies on the line through
`x` and `y`. -/
theorem isCollinear_triple_iff_submodule_le_sup {x y z : ℙ K V} (hxy : x ≠ y) :
    IsCollinear {x, y, z} ↔ z.submodule ≤ x.submodule ⊔ y.submodule := by
  refine ⟨fun h => h.submodule_le_sup_of_mem_of_ne (by simp) (by simp) (by simp) hxy,
    fun h => isCollinear_of_forall_submodule_le x y ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  exact ⟨le_sup_left, le_sup_right, h⟩

/-- The representative of `z` lies in the span of the representatives of `x` and `y`
exactly when its projective submodule lies in their supremum. -/
theorem rep_mem_span_pair_iff_submodule_le (x y z : ℙ K V) :
    z.rep ∈ Submodule.span K {x.rep, y.rep} ↔ z.submodule ≤ x.submodule ⊔ y.submodule := by
  -- Turn both spans into submodule expressions before replacing the singleton spans.
  rw [← Set.singleton_union, Submodule.span_union, ← Submodule.span_singleton_le_iff_mem]
  simp only [← submodule_eq]

/-- Three points given by nonzero vectors `u`, `v`, `w` are collinear when `w` lies in the span
of `u` and `v`. -/
theorem isCollinear_mk_of_mem_span {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : w ∈ Submodule.span K {u, v}) : IsCollinear {mk K u hu, mk K v hv, mk K w hw} := by
  refine isCollinear_of_forall_submodule_le (mk K u hu) (mk K v hv) ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    submodule_mk, ← Submodule.span_insert, Submodule.span_singleton_le_iff_mem]
  exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp), h⟩

/-- If the points given by nonzero vectors `u`, `v`, `w` are collinear and the first two are
distinct, then `w` lies in the span of `u` and `v`. -/
theorem mem_span_of_isCollinear_mk {u v w : V} {hu : u ≠ 0} {hv : v ≠ 0} {hw : w ≠ 0}
    (huv : mk K u hu ≠ mk K v hv) (h : IsCollinear {mk K u hu, mk K v hv, mk K w hw}) :
    w ∈ Submodule.span K {u, v} := by
  rwa [isCollinear_triple_iff_submodule_le_sup huv, submodule_mk, submodule_mk, submodule_mk,
    ← Submodule.span_insert, Submodule.span_singleton_le_iff_mem] at h

/-- Three nonzero vectors are linearly independent exactly when their points are not
collinear. -/
theorem linearIndependent_iff_not_isCollinear_mk {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) :
    LinearIndependent K ![u, v, w] ↔ ¬ IsCollinear {mk K u hu, mk K v hv, mk K w hw} := by
  rw [← Matrix.Fin.cons_vecCons, linearIndependent_finCons, Matrix.range_cons_cons_empty,
    ← independent_mk_iff_LinearIndependent hv hw, independent_pair_iff_ne]
  refine ⟨fun ⟨hvw, hu'⟩ h => hu' ?_, fun h => ⟨ne₂₃_of_not_isCollinear h, fun hu' => h ?_⟩⟩
  · rw [Set.insert_comm, Set.pair_comm] at h
    exact mem_span_of_isCollinear_mk hvw h
  · rw [Set.insert_comm, Set.pair_comm]
    exact isCollinear_mk_of_mem_span hv hw hu hu'

/-- Three points given by nonzero vectors `u`, `v`, `w` are collinear when `w = r • u + s • v`. -/
theorem isCollinear_mk_of_smul_add_smul_eq {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (r s : K) (h : r • u + s • v = w) : IsCollinear {mk K u hu, mk K v hv, mk K w hw} :=
  isCollinear_mk_of_mem_span hu hv hw (Submodule.mem_span_pair.2 ⟨r, s, h⟩)

/-- The points given by nonzero vectors `u`, `v` and `u - v` are collinear. -/
theorem isCollinear_mk_sub {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u - v ≠ 0) :
    IsCollinear {mk K u hu, mk K v hv, mk K (u - v) huv} :=
  isCollinear_mk_of_mem_span _ _ _ <|
    Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))

/-- Two lines, through the distinct points `x ≠ y` and `x' ≠ y'`, with the four points not
collinear, meet in at most one point: a point collinear with `x, y` and with `x', y'` is
unique. -/
theorem meet_unique {x y x' y' p q : ℙ K V} (hxy : x ≠ y) (hxy' : x' ≠ y')
    (h : ¬ IsCollinear {x, y, x', y'})
    (hp : IsCollinear {x, y, p}) (hp' : IsCollinear {x', y', p})
    (hq : IsCollinear {x, y, q}) (hq' : IsCollinear {x', y', q}) : p = q := by
  by_contra hpq
  rw [isCollinear_triple_iff_submodule_le_sup hxy] at hp hq
  rw [isCollinear_triple_iff_submodule_le_sup hxy'] at hp' hq'
  -- The line through `p` and `q` is both the line `xy` and the line `x'y'`.
  have hline {a b : ℙ K V} (hpa : p.submodule ≤ a.submodule ⊔ b.submodule)
      (hqa : q.submodule ≤ a.submodule ⊔ b.submodule) :
      a.submodule ≤ p.submodule ⊔ q.submodule ∧ b.submodule ≤ p.submodule ⊔ q.submodule := by
    have hS : IsCollinear {p, q, a, b} := isCollinear_of_forall_submodule_le a b <| by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      exact ⟨hpa, hqa, le_sup_left, le_sup_right⟩
    exact ⟨hS.submodule_le_sup_of_mem_of_ne (by simp) (by simp) (by simp) hpq,
      hS.submodule_le_sup_of_mem_of_ne (by simp) (by simp) (by simp) hpq⟩
  obtain ⟨hx, hy⟩ := hline hp hq
  obtain ⟨hx', hy'⟩ := hline hp' hq'
  refine h (isCollinear_of_forall_submodule_le p q ?_)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  exact ⟨hx, hy, hx', hy'⟩

/-- A point `a'` of the line through two distinct points `o` and `a`, distinct from both, has
representatives of the form `w` for `a` and `o.rep + w` for `a'`. -/
theorem exists_mk_eq_and_mk_rep_add_eq {o a a' : ℙ K V} (h : IsCollinear {o, a, a'})
    (hoa : o ≠ a) (hoa' : o ≠ a') (haa' : a ≠ a') :
    ∃ (w : V) (hw : w ≠ 0) (hw' : o.rep + w ≠ 0), mk K w hw = a ∧ mk K (o.rep + w) hw' = a' := by
  rw [isCollinear_triple_iff_submodule_le_sup hoa, ← rep_mem_span_pair_iff_submodule_le,
    Submodule.mem_span_pair] at h
  obtain ⟨s, t, hst⟩ := h
  have hs : s ≠ 0 := by
    rintro rfl
    refine haa' (Eq.symm ?_)
    rw [← mk_rep a', ← mk_rep a, mk_eq_mk_iff']
    exact ⟨t, by simpa using hst⟩
  have ht : t ≠ 0 := by
    rintro rfl
    refine hoa' (Eq.symm ?_)
    rw [← mk_rep a', ← mk_rep o, mk_eq_mk_iff']
    exact ⟨s, by simpa using hst⟩
  have hw : (s⁻¹ * t) • a.rep ≠ 0 := smul_ne_zero (mul_ne_zero (inv_ne_zero hs) ht) a.rep_ne_zero
  have hsum : o.rep + (s⁻¹ * t) • a.rep = s⁻¹ • a'.rep := by
    rw [← hst, smul_add, smul_smul, inv_mul_cancel₀ hs, one_smul, smul_smul]
  refine ⟨_, hw, hsum ▸ smul_ne_zero (inv_ne_zero hs) a'.rep_ne_zero, ?_, ?_⟩
  · conv_rhs => rw [← mk_rep a]
    exact (mk_eq_mk_iff' K _ _ hw a.rep_ne_zero).2 ⟨_, rfl⟩
  · conv_rhs => rw [← mk_rep a']
    exact (mk_eq_mk_iff' K _ _ _ a'.rep_ne_zero).2 ⟨s⁻¹, hsum.symm⟩

/-- A point `b` of the line through two distinct points `o` and `a`, distinct from both, is the
point of `o.rep + β • a.rep` for a nonzero scalar `β`. -/
theorem exists_mk_rep_add_smul_eq {o a b : ℙ K V} (h : IsCollinear {o, a, b})
    (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) :
    ∃ (β : K) (_ : β ≠ 0) (hb : o.rep + β • a.rep ≠ 0), mk K (o.rep + β • a.rep) hb = b := by
  obtain ⟨w, hw, hw', hwa, hwb⟩ := exists_mk_eq_and_mk_rep_add_eq h hoa hob hab
  obtain ⟨β, rfl⟩ := (mk_eq_mk_iff' K w a.rep hw a.rep_ne_zero).1 (hwa.trans (mk_rep a).symm)
  exact ⟨β, fun hβ => hw (by rw [hβ, zero_smul]), hw', hwb⟩

/-- If `V` has rank at most two, every set of points of `ℙ K V` is collinear. -/
theorem isCollinear_of_rank_le_two (h : Module.rank K V ≤ 2) (S : Set (ℙ K V)) :
    IsCollinear S :=
  (IsCollinear_iff_rank S).2 ⟨⊤, by rwa [map_top, rank_top], by
    rw [← Subspace.span_univ]
    exact (Set.subset_univ S).trans (Subspace.subset_span _)⟩

section Field

variable {F : Type*} [Field F]

/-- Three points `[u]`, `[v]`, `[w]` of the projective plane are collinear exactly when the
determinant with rows `u`, `v`, `w` is zero. -/
theorem isCollinear_mk_iff_det_eq_zero {u v w : Fin 3 → F} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) :
    IsCollinear {mk F u hu, mk F v hv, mk F w hw} ↔ (Matrix.of ![u, v, w]).det = 0 := by
  rw [← not_iff_not, ← linearIndependent_iff_not_isCollinear_mk hu hv hw, ← ne_eq,
    ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit,
    Matrix.row_of]

end Field

end Projectivization
