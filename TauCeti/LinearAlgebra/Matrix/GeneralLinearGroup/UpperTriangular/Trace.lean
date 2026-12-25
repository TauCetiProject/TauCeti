/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
-- Non-public: the diagonals of trace `c` are the tuples of units with sum `c`.
import TauCeti.FieldTheory.Finite.UnitsSum
-- Non-public: the fibres of the diagonal projection have the size of its kernel.
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Card
-- Non-public: a permutation matrix is upper triangular only for the identity.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
-- Non-public: `Matrix.trace_transvection_mul`.
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic
-- Non-public: reindexing a matrix along an equivalence keeps its trace.
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Invertible matrices with a given trace

Let `K` be a field with `q` elements and `B` the group of upper-triangular matrices in `GLₙ(K)`.
Away from `B` the trace is equidistributed: if a set `S` of invertible matrices is disjoint from `B`
and stable under left multiplication by upper-unitriangular matrices, then each `c : K` is the
trace of exactly `|S| / q` elements of `S`. Indeed, let `g ∈ S`, let `r` be the first column of `g`
with a nonzero entry below the diagonal and `s > r` the last row where it has one. Adding `x` times
row `s` to row `r` keeps `r` and `s`, and adds `x * g s r` to the trace.

This applies to the double cosets `B P_w B` with `w ≠ 1` and to the complement of `B`. On `B`
itself the trace depends only on the diagonal, a tuple of units, and it is not equidistributed. The
two counts together give the number of invertible matrices of trace `c`.

## Main results

* `TauCeti.natCard_mul_natCard_trace_eq_of_forall_mul_mem`: equidistribution of the trace on a set
  disjoint from `B` and stable under upper-unitriangular matrices.
* `TauCeti.natCard_mul_natCard_doubleCoset_trace_eq`: equidistribution on `B P_w B` for `w ≠ 1`.
* `TauCeti.natCard_upperTriangularGroup_trace_eq`: the elements of trace `c` in `B`.
* `TauCeti.natCard_mul_natCard_GL_trace_eq`, `TauCeti.natCard_mul_natCard_GL_trace_eq_zero`:
  the elements of trace `c`, and of trace zero, in `GLₙ(K)`.
* `TauCeti.sub_one_mul_natCard_GL_trace_eq_add`: all nonzero traces are equally frequent.
* `Module.Basis.natCard_generalLinearGroup_trace_eq`: the same numbers count the linear
  automorphisms with a given trace.
* `TauCeti.natCard_mul_natCard_generalLinearGroup_trace_eq_zero`: the linear automorphisms of trace
  zero.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Proposition 1.10.15.
-/

public section

namespace TauCeti

open Matrix Module

section Equidistribution

variable {m : Type*} [Fintype m] [LinearOrder m] {K : Type*} [Field K]

/-- `IsPivot A r s` says that `r` is the first column of `A` with a nonzero entry below the
diagonal, and `s` the last row in which column `r` has one. -/
private structure IsPivot (A : Matrix m m K) (r s : m) : Prop where
  lt : r < s
  ne_zero : A s r ≠ 0
  eq_zero_of_lt : ∀ j < r, ∀ i, j < i → A i j = 0
  eq_zero_of_gt : ∀ i, s < i → A i r = 0

omit [Fintype m] in
private theorem exists_isPivot [Finite m] {A : Matrix m m K} (hA : ¬ A.IsUpperTriangular) :
    ∃ p : m × m, IsPivot A p.1 p.2 := by
  obtain ⟨r, ⟨i, hri, hi⟩, hr⟩ := wellFounded_lt.has_min {j | ∃ i, j < i ∧ A i j ≠ 0} <| by
    by_contra! h
    exact hA fun i j hij ↦ by_contra fun hne ↦ (h ▸ ⟨i, hij, hne⟩ : j ∈ (∅ : Set m))
  obtain ⟨s, ⟨hrs, hs⟩, hmax⟩ := wellFounded_gt.has_min {i | r < i ∧ A i r ≠ 0} ⟨i, hri, hi⟩
  exact ⟨(r, s), hrs, hs, fun j hj i hij ↦ by_contra fun hne ↦ hr j ⟨i, hij, hne⟩ hj,
    fun i hi ↦ by_contra fun hne ↦ hmax i ⟨hrs.trans hi, hne⟩ hi⟩

omit [Fintype m] in
private theorem IsPivot.unique {A : Matrix m m K} {r s r' s' : m} (h : IsPivot A r s)
    (h' : IsPivot A r' s') : r = r' ∧ s = s' := by
  obtain rfl : r = r' := le_antisymm
    (not_lt.mp fun hlt ↦ h'.ne_zero (h.eq_zero_of_lt _ hlt _ h'.lt))
    (not_lt.mp fun hlt ↦ h.ne_zero (h'.eq_zero_of_lt _ hlt _ h.lt))
  exact ⟨rfl, le_antisymm (not_lt.mp fun hlt ↦ h.ne_zero (h'.eq_zero_of_gt _ hlt))
    (not_lt.mp fun hlt ↦ h'.ne_zero (h.eq_zero_of_gt _ hlt))⟩

/-- Adding a multiple of row `s` to row `r` keeps the pivot `(r, s)`. -/
private theorem IsPivot.transvection_mul {A : Matrix m m K} {r s : m} (h : IsPivot A r s) (x : K) :
    IsPivot (transvection r s x * A) r s where
  lt := h.lt
  ne_zero := by rw [transvection_mul_apply_of_ne _ _ _ _ h.lt.ne']; exact h.ne_zero
  eq_zero_of_lt j hj i hij := by
    rcases eq_or_ne i r with rfl | hi
    · rw [transvection_mul_apply_same, h.eq_zero_of_lt j hj i hij,
        h.eq_zero_of_lt j hj s (hj.trans h.lt), mul_zero, add_zero]
    · rw [transvection_mul_apply_of_ne _ _ _ _ hi, h.eq_zero_of_lt j hj i hij]
  eq_zero_of_gt i hi := by
    rw [transvection_mul_apply_of_ne _ _ _ _ (h.lt.trans hi).ne', h.eq_zero_of_gt i hi]

/-- **Equidistribution of the trace off the upper-triangular group.** Let `S` be a set of invertible
matrices over a field with `q` elements, none of them upper triangular, that is stable under left
multiplication by upper-unitriangular matrices. Then for every `c`, exactly `|S| / q` elements of
`S` have trace `c`. -/
theorem natCard_mul_natCard_trace_eq_of_forall_mul_mem {S : Set (GL m K)}
    (hS : ∀ u ∈ upperUnitriangularGroup m K, ∀ g ∈ S, u * g ∈ S)
    (hdisj : Disjoint S (upperTriangularGroup m K)) (c : K) :
    Nat.card K * Nat.card {g : GL m K // g ∈ S ∧ (g : Matrix m m K).trace = c} = Nat.card S := by
  choose p hp using fun g : S ↦ exists_isPivot (A := ((g : GL m K) : Matrix m m K))
    fun h ↦ Set.disjoint_left.mp hdisj g.property (UpperTriangularGroup.mem_iff.mpr h)
  -- Shift `g` by the transvection of parameter `x` at its pivot.
  let shift (g : S) (x : K) : S := ⟨transvectionUnit (hp g).lt.ne x * g,
    hS _ (transvectionUnit_mem_upperUnitriangularGroup (hp g).lt x) g g.property⟩
  have hval (g : S) (x : K) : ((shift g x : GL m K) : Matrix m m K) =
      transvection (p g).1 (p g).2 x * ((g : GL m K) : Matrix m m K) := by
    rw [Units.val_mul, coe_transvectionUnit]
  have hpivot (g : S) (x : K) : p (shift g x) = p g := by
    have h := (hp (shift g x)).unique (hval g x ▸ (hp g).transvection_mul x)
    exact Prod.ext h.1 h.2
  have hneg (g : S) (x : K) : shift (shift g x) (-x) = g := Subtype.ext <| by
    simp only [shift]
    rw [transvectionUnit_congr _ (hp g).lt.ne (congrArg Prod.fst (hpivot g x))
      (congrArg Prod.snd (hpivot g x)), ← mul_assoc, ← transvectionUnit_add, neg_add_cancel,
      transvectionUnit_zero, one_mul]
  have htrace (g : S) (x : K) : ((shift g x : GL m K) : Matrix m m K).trace =
      ((g : GL m K) : Matrix m m K).trace + x * (g : GL m K) (p g).2 (p g).1 := by
    rw [hval, trace_transvection_mul]
  have hentry (g : S) (x : K) : (shift g x : GL m K) (p g).2 (p g).1 =
      (g : GL m K) (p g).2 (p g).1 := by
    rw [hval, transvection_mul_apply_of_ne _ _ _ _ (hp g).lt.ne']
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective
    (fun y ↦ shift ⟨y.2.val, y.2.property.1⟩ y.1) ⟨?_, fun h ↦ ?_⟩)
  · rintro ⟨x, g, hg, hgc⟩ ⟨x', g', hg', hgc'⟩ (heq : shift ⟨g, hg⟩ x = shift ⟨g', hg'⟩ x')
    have hpp : p ⟨g, hg⟩ = p ⟨g', hg'⟩ := by rw [← hpivot _ x, heq, hpivot]
    have hent := hentry ⟨g, hg⟩ x
    rw [heq, hpp, hentry] at hent
    have htr := htrace ⟨g, hg⟩ x
    rw [heq, htrace, hpp, ← hent, hgc, hgc'] at htr
    obtain rfl := mul_right_cancel₀ (hp ⟨g', hg'⟩).ne_zero (add_left_cancel htr)
    have hgg : (⟨g, hg⟩ : S) = ⟨g', hg'⟩ := by rw [← hneg ⟨g, hg⟩ x', heq, hneg]
    cases hgg
    rfl
  · set x := (c - ((h : GL m K) : Matrix m m K).trace) / (h : GL m K) (p h).2 (p h).1 with hx
    refine ⟨(-x, ⟨shift h x, (shift h x).property, ?_⟩), hneg h x⟩
    rw [htrace, hx, div_mul_cancel₀ _ (hp h).ne_zero, add_sub_cancel]

/-- **Equidistribution of the trace on a double coset** `B P_w B` of the upper-triangular group of a
field with `q` elements, for `w ≠ 1`: each `c` is the trace of `|B P_w B| / q` of its elements.
The hypothesis cannot be dropped: `B P_1 B = B`, where the traces are counted by
`TauCeti.natCard_upperTriangularGroup_trace_eq`. -/
theorem natCard_mul_natCard_doubleCoset_trace_eq {w : Equiv.Perm m} (hw : w ≠ 1) (c : K) :
    Nat.card K * Nat.card {g : GL m K // g ∈ DoubleCoset.doubleCoset (permutationGL w)
        (upperTriangularGroup m K) (upperTriangularGroup m K) ∧ (g : Matrix m m K).trace = c} =
      Nat.card (DoubleCoset.doubleCoset (permutationGL (k := K) w)
        (upperTriangularGroup m K) (upperTriangularGroup m K)) := by
  refine natCard_mul_natCard_trace_eq_of_forall_mul_mem (fun u hu g hg ↦ ?_)
    (Set.disjoint_left.mpr fun g hg hgB ↦ ?_) c
  · obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    exact DoubleCoset.mem_doubleCoset.mpr ⟨u * a, mul_mem
      (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu) ha, b, hb, by
        simp only [mul_assoc]⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    exact hw (UpperTriangularGroup.permutationGL_mem_upperTriangularGroup_iff.mp
      ((Subgroup.mul_mem_cancel_left _ ha).mp ((Subgroup.mul_mem_cancel_right _ hb).mp hgB)))

end Equidistribution

/-- The kernel of the diagonal projection is the upper-unitriangular group, of order
`|R| ^ (n.choose 2)`. -/
private theorem natCard_ker_diag (m : Type*) [Fintype m] [LinearOrder m] (R : Type*)
    [CommRing R] : Nat.card (UpperTriangularGroup.diag (m := m) (R := R)).ker =
      Nat.card R ^ (Fintype.card m).choose 2 := by
  rw [UpperTriangularGroup.ker_diag, ← natCard_upperUnitriangularGroup]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup).toEquiv

/-- The upper-triangular invertible matrices of trace `c` over a commutative ring `R` are counted
by their diagonals, the tuples of units with sum `c`, and by their
`(Fintype.card m).choose 2` entries above the diagonal. -/
theorem natCard_upperTriangularGroup_trace_eq {m : Type*} [Fintype m] [LinearOrder m]
    {R : Type*} [CommRing R] (c : R) :
    Nat.card {g : upperTriangularGroup m R // ((g : GL m R) : Matrix m m R).trace = c} =
      Nat.card R ^ (Fintype.card m).choose 2 * Nat.card {x : m → Rˣ // ∑ i, (x i : R) = c} := by
  have h := UpperTriangularGroup.diag.natCard_preimage_of_surjective
    (UpperTriangularGroup.diag_surjective (m := m) (R := R)) {x | ∑ i, (x i : R) = c}
  rw [natCard_ker_diag, mul_comm] at h
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ by simp [trace])).trans h

section Count

/-- The count of `natCard_mul_natCard_GL_trace_eq` for a linearly ordered index type, which gives
a meaning to upper-triangular matrices: the trace is equidistributed off the upper-triangular group,
and on it the trace is that of the diagonal. -/
private theorem natCard_mul_natCard_GL_trace_eq_of_linearOrder {m : Type*} [Fintype m]
    [LinearOrder m] {K : Type*} [Field K] [Finite K] [DecidableEq K] (c : K) :
    (Nat.card K : ℤ) * Nat.card {g : GL m K // (g : Matrix m m K).trace = c} =
      Nat.card (GL m K) + (-1) ^ Fintype.card m * (if c = 0 then (Nat.card K : ℤ) - 1 else -1) *
        Nat.card K ^ (Fintype.card m).choose 2 := by
  classical
  set B := upperTriangularGroup m K
  have hoff := natCard_mul_natCard_trace_eq_of_forall_mul_mem (S := (B : Set (GL m K))ᶜ)
    (fun u hu g hg h ↦ hg ((Subgroup.mul_mem_cancel_left _
      (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu)).mp h))
    disjoint_compl_left c
  have hon := natCard_upperTriangularGroup_trace_eq (m := m) c
  have hdiag := natCard_mul_natCard_units_sum_eq (ι := m) c
  have hcard : Nat.card B = (Nat.card K - 1) ^ Fintype.card m *
      Nat.card K ^ (Fintype.card m).choose 2 := by
    have h := UpperTriangularGroup.diag.natCard_preimage_of_surjective
      (UpperTriangularGroup.diag_surjective (m := m) (R := K)) Set.univ
    rwa [Set.preimage_univ, Nat.card_univ, Nat.card_univ, natCard_ker_diag, Nat.card_fun,
      Nat.card_units, Nat.card_eq_fintype_card (α := m)] at h
  have hGL : Nat.card B + Nat.card ((B : Set (GL m K))ᶜ : Set (GL m K)) = Nat.card (GL m K) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl (B : Set (GL m K)))
  have htrace : Nat.card {g : B // ((g : GL m K) : Matrix m m K).trace = c} +
      Nat.card {g : GL m K // g ∈ (B : Set (GL m K))ᶜ ∧ (g : Matrix m m K).trace = c} =
        Nat.card {g : GL m K // (g : Matrix m m K).trace = c} := by
    rw [← Nat.card_congr (Equiv.sumCompl fun g : {g : GL m K // (g : Matrix m m K).trace = c} ↦
      (g : GL m K) ∈ B), Nat.card_sum]
    let P (g : GL m K) : Prop := (g : Matrix m m K).trace = c
    have hcomm (Q : GL m K → Prop) : {g : GL m K // Q g ∧ P g} ≃ {g : Subtype P // Q g} :=
      (Equiv.subtypeEquivRight fun _ ↦ and_comm).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter P Q).symm
    exact congrArg₂ (· + ·)
      (Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ B) P).trans (hcomm _)))
      (Nat.card_congr (hcomm (· ∉ B)))
  rw [← htrace, ← hGL, hcard, hon, ← hoff]
  push_cast [Nat.cast_sub (Nat.card_pos (α := K))]
  linear_combination (Nat.card K : ℤ) ^ (Fintype.card m).choose 2 * hdiag

variable {m : Type*} [Fintype m] [DecidableEq m] {K : Type*} [Field K] [Finite K]

/-- **The number of invertible matrices of trace `c`** over a field with `q` elements, multiplied by
`q`, is `|GLₙ(K)| + (-1) ^ n * (q - 1) * q ^ (n.choose 2)` for `c = 0` and
`|GLₙ(K)| - (-1) ^ n * q ^ (n.choose 2)` for `c ≠ 0`. -/
theorem natCard_mul_natCard_GL_trace_eq [DecidableEq K] (c : K) :
    (Nat.card K : ℤ) * Nat.card {g : GL m K // (g : Matrix m m K).trace = c} =
      Nat.card (GL m K) + (-1) ^ Fintype.card m * (if c = 0 then (Nat.card K : ℤ) - 1 else -1) *
        Nat.card K ^ (Fintype.card m).choose 2 := by
  let e := (Fintype.equivFin m).reindexGL K
  have he : {g : GL m K // (g : Matrix m m K).trace = c} ≃
      {g : GL (Fin (Fintype.card m)) K //
        (g : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) K).trace = c} :=
    e.toEquiv.subtypeEquiv fun g ↦ by
      have h := trace_reindex_self (Fintype.equivFin m) (g : Matrix m m K)
      rw [reindex_apply] at h
      simp [e, h]
  rw [Nat.card_congr he, Nat.card_congr e.toEquiv, natCard_mul_natCard_GL_trace_eq_of_linearOrder,
    Fintype.card_fin]

/-- **The number of invertible matrices of trace zero** over a field with `q` elements, multiplied
by `q`, is `|GLₙ(K)| + (-1) ^ n * (q - 1) * q ^ (n.choose 2)`. -/
theorem natCard_mul_natCard_GL_trace_eq_zero :
    (Nat.card K : ℤ) * Nat.card {g : GL m K // (g : Matrix m m K).trace = 0} =
      Nat.card (GL m K) + (-1) ^ Fintype.card m * ((Nat.card K : ℤ) - 1) *
        Nat.card K ^ (Fintype.card m).choose 2 := by
  classical
  simpa using natCard_mul_natCard_GL_trace_eq (m := m) (0 : K)

/-- Every nonzero `c` is the trace of the same number of invertible matrices over a field with `q`
elements: the invertible matrices of nonzero trace number `q - 1` times those of trace `c`. -/
theorem sub_one_mul_natCard_GL_trace_eq_add {c : K} (hc : c ≠ 0) :
    (Nat.card K - 1) * Nat.card {g : GL m K // (g : Matrix m m K).trace = c} +
      Nat.card {g : GL m K // (g : Matrix m m K).trace = 0} = Nat.card (GL m K) := by
  classical
  have h := natCard_mul_natCard_GL_trace_eq (m := m) c
  have h0 := natCard_mul_natCard_GL_trace_eq_zero (m := m) (K := K)
  rw [ite_eq_right hc] at h
  have hq : (Nat.card K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  zify [Nat.card_pos (α := K)]
  apply mul_left_cancel₀ hq
  linear_combination ((Nat.card K : ℤ) - 1) * h + h0

/-- The linear automorphisms with a given trace of a module with a finite basis are as many as the
invertible matrices with that trace. -/
theorem _root_.Module.Basis.natCard_generalLinearGroup_trace_eq {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (b : Basis m R V) (c : R) :
    Nat.card {f : LinearMap.GeneralLinearGroup R V // LinearMap.trace R V f = c} =
      Nat.card {g : GL m R // (g : Matrix m m R).trace = c} :=
  Nat.card_congr <| ((Matrix.GeneralLinearGroup.toLin' b).toEquiv.subtypeEquiv fun g ↦ by
    have h : (Matrix.GeneralLinearGroup.toLin' b g : V →ₗ[R] V) =
        b.equivFun.symm.conj (g : Matrix m m R).mulVecLin := by
      ext v
      simp [Matrix.GeneralLinearGroup.toLin', Matrix.GeneralLinearGroup.toLin,
        LinearEquiv.conj_apply]
    rw [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, h, LinearMap.trace_conj',
      trace_mulVecLin_eq]).symm

/-- **The number of linear automorphisms of trace zero** of an `n`-dimensional space over a field
with `q` elements, multiplied by `q`, is
`|GL(V)| + (-1) ^ n * (q - 1) * q ^ (n.choose 2)`. -/
theorem natCard_mul_natCard_generalLinearGroup_trace_eq_zero (V : Type*) [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    (Nat.card K : ℤ) *
        Nat.card {f : LinearMap.GeneralLinearGroup K V // LinearMap.trace K V f = 0} =
      Nat.card (LinearMap.GeneralLinearGroup K V) +
        (-1) ^ finrank K V * ((Nat.card K : ℤ) - 1) * Nat.card K ^ (finrank K V).choose 2 := by
  rw [(finBasis K V).natCard_generalLinearGroup_trace_eq,
    ← Nat.card_congr (Matrix.GeneralLinearGroup.toLin' (finBasis K V)).toEquiv,
    natCard_mul_natCard_GL_trace_eq_zero, Fintype.card_fin]

end Count

end TauCeti

end
