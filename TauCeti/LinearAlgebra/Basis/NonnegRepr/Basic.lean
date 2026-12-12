/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Integral bases with nonnegative coordinates in each other

Let `b` and `b'` be two bases of a free `ℤ`-module `M` such that every vector of each basis has
nonnegative coordinates in the other basis. Then the two bases consist of the same vectors: there
is an equivalence `e` of their index sets with `b' (e k) = b k`
(`Module.Basis.exists_equiv_apply_eq_of_repr_nonneg`).

Equivalently, the change-of-basis matrices are mutually inverse matrices with nonnegative integer
entries, and such matrices are permutation matrices. The proof reads the coordinates of a vector
`b' l` in `b'` through `b`: they are `δ_(l l') = ∑ k, c k * d k l'`, where `c k ≥ 0` are the
coordinates of `b' l` in `b` and `d k l' ≥ 0` those of `b k` in `b'`. The equation for `l' = l`
singles out one `k₀` with `c k₀ = 1`, and every other `k` with `c k ≠ 0` would have `d k = 0`,
that is `b k = 0`. So `b' l = b k₀`.

Over `ℝ` the conclusion fails, since `b'` may rescale `b` by positive factors. For the simplicial
cones of a smooth vertex of a Delzant polytope this is the statement that the cone determines its
primitive inward normals.
-/

public section

namespace Module.Basis

variable {ι κ M : Type*} [AddCommGroup M]

/-- If every vector of `b` has nonnegative coordinates in `b'` and every vector of `b'` has
nonnegative coordinates in `b`, then each vector of `b'` is a vector of `b`. -/
private theorem exists_apply_eq_of_repr_nonneg [Finite ι] (b : Basis ι ℤ M)
    (b' : Basis κ ℤ M) (h : ∀ l k, 0 ≤ b.repr (b' l) k) (h' : ∀ k l, 0 ≤ b'.repr (b k) l)
    (l : κ) : ∃ k, b' l = b k := by
  classical
  have := Fintype.ofFinite ι
  set c : ι → ℤ := fun k ↦ b.repr (b' l) k
  set d : ι → κ → ℤ := fun k l' ↦ b'.repr (b k) l'
  have hc : b' l = ∑ k, c k • b k := (b.sum_repr (b' l)).symm
  -- The coordinates of `b' l` in `b'`, read through `b`.
  have hsum (l' : κ) : ∑ k, c k * d k l' = Finsupp.single l 1 l' := by
    have h1 := congrArg (fun x ↦ b'.repr x l') hc
    simp only [repr_self, map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul] at h1
    exact h1.symm
  have hnn (k : ι) (l' : κ) : 0 ≤ c k * d k l' := mul_nonneg (h l k) (h' k l')
  -- Some term of the sum for `l' = l` is nonzero.
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun k ↦ c k * d k l) (by rw [hsum l, Finsupp.single_eq_same]; exact one_ne_zero)
  have hle : c k₀ * d k₀ l ≤ 1 := by
    rw [← Finsupp.single_eq_same (a := l) (b := (1 : ℤ)), ← hsum l]
    exact Finset.single_le_sum (fun k _ ↦ hnn k l) (Finset.mem_univ k₀)
  have hk₀1 : c k₀ * d k₀ l = 1 := le_antisymm hle (by have := hnn k₀ l; omega)
  have hck₀ : c k₀ = 1 := Int.eq_one_of_mul_eq_one_right (h l k₀) hk₀1
  -- Every other term of that sum vanishes.
  have hrest : ∀ k ≠ k₀, c k * d k l = 0 := by
    have h2 := hsum l
    rw [Finsupp.single_eq_same, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hk₀1,
      add_eq_left] at h2
    intro k hk
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k l).1 h2 k (by simp [hk])
  -- So `c k = 0` for `k ≠ k₀`: otherwise every coordinate of `b k` in `b'` would vanish.
  have hc0 : ∀ k ≠ k₀, c k = 0 := by
    intro k hk
    by_contra hck
    refine b.ne_zero k (b'.repr.injective ?_)
    ext l'
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hl' : l' = l
    · subst hl'
      exact (mul_eq_zero.1 (hrest k hk)).resolve_left hck
    · have h3 := hsum l'
      rw [Finsupp.single_eq_of_ne hl'] at h3
      exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k l').1 h3 k
        (Finset.mem_univ k))).resolve_left hck
  refine ⟨k₀, ?_⟩
  rw [hc, Finset.sum_eq_single k₀ (fun k _ hk ↦ by rw [hc0 k hk, zero_smul]) (by simp), hck₀,
    one_smul]

/-- **Integral bases with nonnegative coordinates in each other agree up to reindexing.** If
every vector of the basis `b` of a `ℤ`-module has nonnegative coordinates in the basis `b'`, and
every vector of `b'` has nonnegative coordinates in `b`, then there is an equivalence `e` of the
index sets with `b' (e k) = b k` for every `k`. -/
theorem exists_equiv_apply_eq_of_repr_nonneg [Finite ι] [Finite κ] (b : Basis ι ℤ M)
    (b' : Basis κ ℤ M) (h : ∀ l k, 0 ≤ b.repr (b' l) k) (h' : ∀ k l, 0 ≤ b'.repr (b k) l) :
    ∃ e : ι ≃ κ, ∀ k, b' (e k) = b k := by
  choose f hf using exists_apply_eq_of_repr_nonneg b' b h' h
  choose g hg using exists_apply_eq_of_repr_nonneg b b' h h'
  refine ⟨⟨f, g, fun k ↦ b.injective ?_, fun l ↦ b'.injective ?_⟩, fun k ↦ (hf k).symm⟩
  · rw [← hg, ← hf]
  · rw [← hf, ← hg]

end Module.Basis
