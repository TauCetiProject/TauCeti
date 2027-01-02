/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Superbasic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Iwahori
public import TauCeti.NumberTheory.HeckeStacks.ADLV.LatticeStratification
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.BigOperators.Fin.IncreasingPairs
import TauCeti.GroupTheory.Perm.LongestElement
import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.FlagVariety
import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.Superbasic

/-!
# The virtual dimension bound for superbasic elements of `GL_n`

Let `k` be a field of characteristic `p`, let `m` be prime to `n + 1`, and let `b` be the superbasic
element of slope `m / (n + 1)` in `GL_(n+1)(W(k)[1/p])`. Let `λ` be a decreasing vector of integers
with sum `-m`, and let `w₀` be the longest permutation. This file shows that the virtual dimension
`d_{w₀ t_λ}(b)` is the largest dimension of an affine Deligne–Lusztig locus `X_w(b)` in the affine
flag variety, for `w` in the double coset of `t_λ` under the finite Weyl group. In particular
`dim X_w(b) ≤ d_w(b)` for `w = w₀ t_λ`, which is the longest element of the double coset. This is
the virtual dimension bound for one element of each double coset.

The virtual dimension is `ℓ(w₀) + (⟨2ρ, λ⟩ - n) / 2`, because the Newton point of `b` is central
and its defect is `n`. The second summand is the dimension of the spherical locus `X_{-λ}(b)`, by
Viehmann's formula, and the first one is the dimension of the finite flag variety.

In the definition of `d_w(b)`, the class of `b` is given by the element
`superbasicIwahoriWeylElement (n + 1) m` of the Iwahori–Weyl group, whose lift to monomial matrices
is `b` (`TauCeti.ADLV.iwahoriWeylLift_superbasicIwahoriWeylElement`).

If the sum of `λ` is not `-m`, then all these loci are empty.

## Main results

* `TauCeti.ADLV.exists_isGreatest_dimension_wittIwahoriLocus_wittSuperbasicElement`: the largest
  dimension of `X_w(b)` in a double coset is the virtual dimension of its longest element.
* `exists_dimension_wittIwahoriLocus_wittSuperbasicElement_inr_revPerm_mul_inl_le_virtualDimension`:
  the bound `dim X_w(b) ≤ d_w(b)` for the longest element `w` of a double coset.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_wittSuperbasicElement_eq_bot`: `X_w(b)` is empty if the
  translation part of `w` does not have the sum `-m`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §10.1, in particular Corollary 10.4.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, Theorem 2.1.
* E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*, Ann. Sci. École Norm. Sup.
  (4) 39 (2006), 513–526.
-/

public section

open Equiv SemidirectProduct TauCeti.FunctorOfPoints.Perfect TauCeti.GeneralLinear

namespace TauCeti.ADLV

universe v w u

variable {p : ℕ} [Fact p.Prime] {n m r : ℕ} {k : Type u} [Field k]

/-- **Emptiness.** Let `b` be the superbasic element of slope `m / h` in `GL_h(W(k)[1/p])`, for
`h = n + 1` and any `m`. If the sum of the translation part of `w` is not `-m`, then `X_w(b)` has no
points over perfect fields, so its dimension is `⊥`. -/
theorem dimension_wittIwahoriLocus_wittSuperbasicElement_eq_bot
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hw : ∑ i, (w.left i).toAdd ≠ -m) :
    dimension (wittIwahoriLocus.{w} r (wittSuperbasicElement p (n + 1) m k) w).toFunctor = ⊥ := by
  have h := dimension_wittIwahoriLocus_le_add (r := r) (wittSuperbasicElement p (n + 1) m k) w
  rwa [dimension_wittSphericalLocus_wittSuperbasicElement_eq_bot
    (by rwa [Finset.sum_neg_distrib, Ne, neg_eq_iff_eq_neg]), WithBot.bot_add, le_bot_iff] at h

variable [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {a : Fin (n + 1) → Multiplicative ℤ}

/-- **The virtual dimension is the largest dimension in a double coset.** Let `m` be prime to
`n + 1`, let `b` be the superbasic element of slope `m / (n + 1)`, and let `λ` be a decreasing
vector with sum `-m`. Then the virtual dimension of `w₀ t_λ` and `b`, for the longest permutation
`w₀`, is a natural number `d`, and it is the largest dimension of the loci `X_{x t_λ y}(b)` for
permutations `x` and `y`. -/
theorem exists_isGreatest_dimension_wittIwahoriLocus_wittSuperbasicElement [CharP k p]
    (hm : m.Coprime (n + 1)) (ha : Antitone a) (hsum : ∑ i, (a i).toAdd = -m) :
    ∃ d : ℕ, (d : ℚ) = (diagonalRootBase.{v} n).virtualDimension 1
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (inr Fin.revPerm * inl a))
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1)
          (superbasicIwahoriWeylElement (n + 1) m)) ∧
      IsGreatest (Set.range fun q : Perm (Fin (n + 1)) × Perm (Fin (n + 1)) ↦
        dimension (wittIwahoriLocus.{u} r (wittSuperbasicElement p (n + 1) m k)
          (inr q.1 * inl a * inr q.2)).toFunctor) d := by
  obtain ⟨d, hd, hd'⟩ := exists_dimension_wittSphericalLocus_wittSuperbasicElement_eq (k := k)
    (p := p) (r := r) hm (μ := fun i ↦ -(a i).toAdd) (by rw [Finset.sum_neg_distrib, hsum, neg_neg])
  have h := iSup_dimension_wittIwahoriLocus.{u, u} (r := r) (wittSuperbasicElement p (n + 1) m k)
    fun i ↦ -(a i).toAdd
  obtain ⟨x, y, hxy⟩ := exists_dimension_wittIwahoriLocus_eq_add.{u, u} (r := r)
    (wittSuperbasicElement p (n + 1) m k) fun i ↦ -(a i).toAdd
  simp only [hd, neg_neg, ofAdd_toAdd, ← Nat.cast_add] at h hxy
  refine ⟨d + (n + 1).choose 2, ?_, ⟨(x, y), by exact_mod_cast hxy⟩, ?_⟩
  · rw [virtualDimension_inr_mul_inl_of_isCycleOn
      (isCycleOn_superbasicIwahoriWeylElement_right hm) ha, permCoxeterSystem_length_revPerm]
    have hmono : Monotone fun i ↦ -(a i).toAdd := fun i j hij ↦
      neg_le_neg (Multiplicative.toAdd_le.2 (ha hij))
    rw [Fin.sum_sum_max_sub_of_monotone hmono] at hd'
    have hsum' : ∑ i : Fin (n + 1), ((n : ℚ) - 2 * (i : ℕ)) * (a i).toAdd = 2 * d + n := by
      have := congrArg (Int.cast : ℤ → ℚ) hd'
      push_cast at this
      rw [add_sub_cancel_right] at this
      rw [this]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_eq_mul]
      push_cast
      ring
    rw [hsum']
    push_cast
    ring
  · rintro _ ⟨q, rfl⟩
    exact (le_iSup _ q).trans_eq h

/-- **The virtual dimension bound for the longest elements of double cosets.** Let `m` be prime to
`n + 1`, let `b` be the superbasic element of slope `m / (n + 1)`, and let `w = w₀ t_λ` for a
decreasing vector `λ` with sum `-m` and the longest permutation `w₀`. Then `dim X_w(b) ≤ d_w(b)`,
and the virtual dimension `d_w(b)` is a natural number. -/
theorem
    exists_dimension_wittIwahoriLocus_wittSuperbasicElement_inr_revPerm_mul_inl_le_virtualDimension
    (hm : m.Coprime (n + 1)) (ha : Antitone a) (hsum : ∑ i, (a i).toAdd = -m) :
    ∃ d : ℕ, dimension (wittIwahoriLocus.{u} r (wittSuperbasicElement p (n + 1) m k)
        (inr Fin.revPerm * inl a)).toFunctor ≤ d ∧
      (d : ℚ) = (diagonalRootBase.{v} n).virtualDimension 1
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (inr Fin.revPerm * inl a))
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1)
          (superbasicIwahoriWeylElement (n + 1) m)) := by
  -- The virtual dimension does not depend on `k`, so it is a natural number in any case.
  obtain ⟨d, hd, -⟩ := exists_isGreatest_dimension_wittIwahoriLocus_wittSuperbasicElement.{v}
    (k := ZMod p) (p := p) (r := r) hm ha hsum
  refine ⟨d, dimension_le_iff.2 fun x ↦ ?_, hd⟩
  have : CharP k p := x.charP
  obtain ⟨d', hd', h⟩ := exists_isGreatest_dimension_wittIwahoriLocus_wittSuperbasicElement.{v}
    (k := k) (p := p) (r := r) hm ha hsum
  obtain rfl : d = d' := Nat.cast_injective (hd.trans hd'.symm)
  exact (trdeg_le_dimension x).trans (h.2 ⟨(Fin.revPerm, 1), by simp⟩)

end TauCeti.ADLV
