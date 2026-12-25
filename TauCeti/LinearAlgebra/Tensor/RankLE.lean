/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.LinearAlgebra.CoordTensor.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Tensors of bounded rank

A tensor with parties `ι` and dimensions `n : ι → ℕ` is a function `T : (∀ p, Fin (n p)) → F`.
It is of rank at most `r`, `IsRankLE r T`, when it is a sum of `r` products of vectors, one for
each party: `T x = ∑ i, ∏ p, A p (x p) i` for factor matrices `A p` with `r` columns. This is
`TauCeti.CoordTensor.HasDecomposition` for the coordinate tensor with format `n` and array `T`.

With at least one party, the tensors of rank at most `r` are those whose
`TauCeti.CoordTensor.tensorRank` is at most `r`, and the predicate is monotone in `r`, since zero
columns pad a shorter sum. With no party a tensor is a scalar, a product over the parties is `1`,
and `IsRankLE r T` says that the scalar is `r`.

A tensor of rank at most one is a product `T x = ∏ p, u p (x p)`. For such a tensor, exchanging
one coordinate between two index tuples `x` and `y` does not change the product `T x * T y`; over
a semifield, with at least one party, these quadratic equations characterise the tensors of rank
at most one. Hence the tensors of rank at most one form a closed set, over a Hausdorff semifield
with continuous multiplication.

## Main definitions

* `TauCeti.IsRankLE`: the tensors that are sums of `r` products of vectors.

## Main results

* `TauCeti.isRankLE_iff`, `TauCeti.isRankLE_iff_hasDecomposition`: unfolding `IsRankLE`.
* `TauCeti.isRankLE_iff_tensorRank_le`: with at least one party, the tensors of rank at most `r`
  are those of tensor rank at most `r`.
* `TauCeti.IsRankLE.mono`: with at least one party, `IsRankLE r T` is monotone in `r`.
* `TauCeti.isRankLE_zero_iff`, `TauCeti.isRankLE_iff_of_isEmpty`, `TauCeti.isRankLE_one_iff`:
  rank at most zero, the case of no party, and rank at most one.
* `TauCeti.IsRankLE.mul_eq_update_mul_update`, `TauCeti.isRankLE_one_iff_forall_mul_eq`: the
  quadratic equations of the tensors of rank at most one.
* `TauCeti.isClosed_setOf_isRankLE_one`: the tensors of rank at most one form a closed set.

The characterisation of rank at most one by exchanging a coordinate and the closedness of rank
one are adapted from B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>),
`NASC/LowRankApproximation/Tensors.lean` (`hasTensorRankLE_one_iff_swap`,
`isClosed_setOf_hasTensorRankLE_one`).

## References

* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in Computational
  Mathematics 42, Springer, 2012: Definition 3.32, p. 62, and Lemma 9.11, p. 255.
* L.-H. Lim, *Tensors in computations*, Acta Numerica 30 (2021), 555–764: (3.41), p. 619.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] {n : ι → ℕ}

section CommSemiring

variable {F : Type*} [CommSemiring F]

/-- `IsRankLE r T`: the tensor `T` is a sum of `r` products of vectors, one for each party, that
is, there are factor matrices `A p` with `r` columns with `T x = ∑ i, ∏ p, A p (x p) i` for every
index `x`. With at least one party, zero columns pad a shorter sum, so that these are the tensors
of rank at most `r`; with no party, `IsRankLE r T` says that the scalar `T` is `r`. -/
def IsRankLE (r : ℕ) (T : (∀ p, Fin (n p)) → F) : Prop :=
  (⟨n, T⟩ : CoordTensor F ι).HasDecomposition r

/-- `IsRankLE r T` says that the coordinate tensor with format `n` and array `T` has a
decomposition with `r` terms. -/
theorem isRankLE_iff_hasDecomposition {r : ℕ} {T : (∀ p, Fin (n p)) → F} :
    IsRankLE r T ↔ (⟨n, T⟩ : CoordTensor F ι).HasDecomposition r :=
  Iff.rfl

/-- Unfolding `IsRankLE`. -/
theorem isRankLE_iff {r : ℕ} {T : (∀ p, Fin (n p)) → F} :
    IsRankLE r T ↔
      ∃ A : ∀ p, Matrix (Fin (n p)) (Fin r) F, T = fun x ↦ ∑ i, ∏ p, A p (x p) i :=
  CoordTensor.hasDecomposition_iff

/-- **Rank sets**: with at least one party, the tensors that are sums of `r` products of vectors
are those of tensor rank at most `r`. -/
theorem isRankLE_iff_tensorRank_le [Nonempty ι] (r : ℕ) (T : (∀ p, Fin (n p)) → F) :
    IsRankLE r T ↔ (⟨n, T⟩ : CoordTensor F ι).tensorRank ≤ r :=
  CoordTensor.tensorRank_le_iff.symm

/-- With at least one party, a sum of `r` products of vectors is a sum of `s` products for every
`s ≥ r`. -/
theorem IsRankLE.mono [Nonempty ι] {r s : ℕ} {T : (∀ p, Fin (n p)) → F} (h : IsRankLE r T)
    (hrs : r ≤ s) : IsRankLE s T :=
  (isRankLE_iff_tensorRank_le s T).mpr (((isRankLE_iff_tensorRank_le r T).mp h).trans hrs)

/-- The only sum of no products is the zero tensor. -/
@[simp]
theorem isRankLE_zero_iff {T : (∀ p, Fin (n p)) → F} : IsRankLE 0 T ↔ T = 0 := by
  rw [isRankLE_iff]
  constructor
  · rintro ⟨A, rfl⟩
    exact funext fun x ↦ by simp
  · rintro rfl
    exact ⟨fun _ ↦ 0, funext fun x ↦ by simp⟩

/-- With no party, a tensor is a scalar, every product over the parties is `1`, and a sum of `r`
products is the scalar `r`. -/
theorem isRankLE_iff_of_isEmpty [IsEmpty ι] {r : ℕ} {T : (∀ p, Fin (n p)) → F} :
    IsRankLE r T ↔ T = fun _ ↦ (r : F) := by
  rw [isRankLE_iff]
  constructor
  · rintro ⟨A, rfl⟩
    exact funext fun x ↦ by simp
  · rintro rfl
    exact ⟨fun p ↦ isEmptyElim p, funext fun x ↦ by simp⟩

/-- A tensor is one product of vectors exactly when `T x = ∏ p, u p (x p)` for some vectors
`u p`, one for each party. -/
theorem isRankLE_one_iff {T : (∀ p, Fin (n p)) → F} :
    IsRankLE 1 T ↔ ∃ u : ∀ p, Fin (n p) → F, ∀ x, T x = ∏ p, u p (x p) := by
  rw [isRankLE_iff]
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨fun p a ↦ A p a 0, fun x ↦ (congrFun hA x).trans (Fin.sum_univ_one _)⟩
  · rintro ⟨u, hu⟩
    exact ⟨fun p a _ ↦ u p a,
      funext fun x ↦ (hu x).trans (Fin.sum_univ_one fun _ ↦ ∏ p, u p (x p)).symm⟩

/-- For a product of vectors `T`, exchanging the coordinate of one party `p` between two index
tuples `x` and `y` does not change the product of the two entries of `T`. -/
theorem IsRankLE.mul_eq_update_mul_update [DecidableEq ι] {T : (∀ p, Fin (n p)) → F}
    (h : IsRankLE 1 T) (x y : ∀ p, Fin (n p)) (p : ι) :
    T x * T y = T (Function.update y p (x p)) * T (Function.update x p (y p)) := by
  obtain ⟨u, hu⟩ := isRankLE_one_iff.mp h
  have key (z : ∀ q, Fin (n q)) (a : Fin (n p)) :
      T (Function.update z p a) = u p a * ∏ q ∈ univ \ {p}, u q (z q) := by
    rw [hu, prod_congr rfl fun q _ ↦ Function.apply_update u z p a q,
      prod_update_of_mem (mem_univ p)]
  have hx := key x (x p)
  have hy := key y (y p)
  rw [Function.update_eq_self] at hx hy
  rw [hx, hy, key y (x p), key x (y p)]
  ring

end CommSemiring

section Semifield

variable {F : Type*} [Semifield F]

omit [Fintype ι] in
/-- If exchanging any one coordinate between two index tuples does not change the product of the
two entries of `T`, and `T y ≠ 0`, then the entry of `T` at the tuple that agrees with `x` on a
set `s` of parties and with `y` elsewhere is `T y` times the product over `p ∈ s` of the ratios
`T (Function.update y p (x p)) / T y`. -/
private theorem apply_piecewise_eq_mul_prod_div [DecidableEq ι] {T : (∀ p, Fin (n p)) → F}
    (h : ∀ x y p, T x * T y = T (Function.update y p (x p)) * T (Function.update x p (y p)))
    {y : ∀ p, Fin (n p)} (hy : T y ≠ 0) (x : ∀ p, Fin (n p)) (s : Finset ι) :
    T (s.piecewise x y) = T y * ∏ p ∈ s, T (Function.update y p (x p)) / T y := by
  induction s using Finset.induction_on with
  | empty => rw [piecewise_empty, prod_empty, mul_one]
  | insert p s hp ih =>
    have hback : Function.update (Function.update (s.piecewise x y) p (x p)) p (y p) =
        s.piecewise x y := by
      rw [Function.update_idem, ← piecewise_eq_of_notMem s x y hp, Function.update_eq_self]
    -- exchange the coordinate of party `p` between the new tuple and `y`
    have he := h (Function.update (s.piecewise x y) p (x p)) y p
    rw [Function.update_self, hback, ih] at he
    rw [piecewise_insert, prod_insert hp, eq_div_of_mul_eq hy he]
    ring

/-- **The equations of rank one**: over a semifield, with at least one party, a tensor `T` is a
product of vectors exactly when exchanging the coordinate of any one party `p` between any two
index tuples `x` and `y` does not change the product of the two entries of `T`. -/
theorem isRankLE_one_iff_forall_mul_eq [DecidableEq ι] [Nonempty ι] {T : (∀ p, Fin (n p)) → F} :
    IsRankLE 1 T ↔ ∀ x y p,
      T x * T y = T (Function.update y p (x p)) * T (Function.update x p (y p)) := by
  refine ⟨fun h x y p ↦ h.mul_eq_update_mul_update x y p, fun h ↦ ?_⟩
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  by_cases hzero : T = 0
  · exact isRankLE_one_iff.mpr ⟨0, fun x ↦ by simp [hzero]⟩
  obtain ⟨y, hy⟩ : ∃ y, T y ≠ 0 := Function.ne_iff.mp hzero
  refine isRankLE_one_iff.mpr
    ⟨fun p a ↦ (if p = p₀ then T y else 1) * (T (Function.update y p a) / T y), fun x ↦ ?_⟩
  rw [prod_mul_distrib, prod_ite_eq' univ p₀ fun _ ↦ T y, ite_eq_left (mem_univ p₀),
    ← apply_piecewise_eq_mul_prod_div h hy x univ, piecewise_univ]

/-- **Rank one is closed** (Hackbusch, Lemma 9.11): over a Hausdorff semifield with continuous
multiplication, the tensors that are one product of vectors form a closed set. With no party
this is the set of the single scalar `1`. -/
theorem isClosed_setOf_isRankLE_one [TopologicalSpace F] [T2Space F] [ContinuousMul F] :
    IsClosed {T : (∀ p, Fin (n p)) → F | IsRankLE 1 T} := by
  classical
  cases isEmpty_or_nonempty ι
  · simp only [isRankLE_iff_of_isEmpty, Nat.cast_one, Set.ofPred_eq_eq_singleton]
    exact isClosed_singleton
  · simp only [isRankLE_one_iff_forall_mul_eq, Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun p ↦
      isClosed_eq ((continuous_apply x).mul (continuous_apply y))
        ((continuous_apply (Function.update y p (x p))).mul
          (continuous_apply (Function.update x p (y p))))

end Semifield

end TauCeti
