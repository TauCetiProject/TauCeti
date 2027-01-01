/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PPartition.OrderPolynomial
public import TauCeti.Combinatorics.PosetPolytope.LatticePoints

/-!
# The descent series of the order and chain polytopes

For a finite partial order `P` with `n` elements, the generating function of the numbers of lattice
points in the dilates `m • orderPolytope P` is rational, and its numerator counts the linear
extensions of `P` by descents: for every natural labelling `γ` of `P`, that is, a monotone injective
map to a linear order,

`∑_(m ≥ 0) #(m • orderPolytope P ∩ ℤ^P) z^m = (∑_w z^(des(γ ∘ w))) / (1 - z)^(n + 1)`,

the sum on the right over the linear extensions `w` of `P`, where `des` is the number of descents of
the word `γ ∘ w`. The chain polytope has the same series, because its dilates have equally many
lattice points. In Ehrhart theory the numerator is the `h*`-polynomial of the two polytopes.

The number of lattice points of `m • orderPolytope P` is the number of monotone maps from `P` to a
chain with `m + 1` elements. For a natural labelling these are the `(P, γ)`-partitions with values
in the chain, and the fundamental theorem of P-partitions splits them over the linear extensions.
The left side does not involve `γ`, so neither does the numerator
(`Monotone.pPartitionEulerianPolynomial_eq`).

The identities are stated for formal power series over any commutative ring, with the denominator
cleared. They include the empty poset, whose polytopes are a point.

## Main results

* `TauCeti.mk_ncard_intCast_mem_smul_orderPolytope_mul_one_sub_X_pow`: the descent series of the
  order polytope.
* `TauCeti.mk_ncard_intCast_mem_smul_chainPolytope_mul_one_sub_X_pow`: the descent series of the
  chain polytope.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Section 4.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Theorem 3.15.8.
* I. M. Gessel, *A historical survey of P-partitions*, arXiv:1506.03508, §2, (2.1)–(2.3).
-/

public section

open scoped Pointwise
open Finset PowerSeries

namespace TauCeti

variable {P L : Type*} [PartialOrder P] [Fintype P] [LinearOrder L] {γ : P → L}

open Classical in
/-- **The descent series of the order polytope** (Stanley): for a natural labelling `γ` of a poset
`P` with `n` elements, the numbers `L(m)` of lattice points of `m • orderPolytope P` satisfy
`(∑_m L(m) z^m) (1 - z)^(n + 1) = ∑_w z^(des(γ ∘ w))`, the sum over the linear extensions `w` of
`P`, where `des` is the number of descents of a word. -/
theorem mk_ncard_intCast_mem_smul_orderPolytope_mul_one_sub_X_pow (R : Type*) [CommRing R]
    (hγ : Monotone γ) (hinj : Function.Injective γ) :
    mk (fun m : ℕ ↦
        ({h : P → ℤ | (fun x ↦ (h x : ℝ)) ∈ (m : ℝ) • orderPolytope P}.ncard : R)) *
        (1 - X) ^ (Fintype.card P + 1) =
      ∑ w : LinExt P (Fintype.card P), X ^ #(descentSet (γ ∘ w.val)) := by
  rw [← mk_natCard_isPPartition_succ_mul_one_sub_X_pow R hinj]
  simp only [ncard_intCast_mem_smul_orderPolytope, hγ.natCard_isPPartition]

open Classical in
/-- **The descent series of the chain polytope** (Stanley): for a natural labelling `γ` of a poset
`P` with `n` elements, the numbers `L(m)` of lattice points of `m • chainPolytope P` satisfy
`(∑_m L(m) z^m) (1 - z)^(n + 1) = ∑_w z^(des(γ ∘ w))`, the sum over the linear extensions `w` of
`P`, where `des` is the number of descents of a word. -/
theorem mk_ncard_intCast_mem_smul_chainPolytope_mul_one_sub_X_pow (R : Type*) [CommRing R]
    (hγ : Monotone γ) (hinj : Function.Injective γ) :
    mk (fun m : ℕ ↦
        ({h : P → ℤ | (fun x ↦ (h x : ℝ)) ∈ (m : ℝ) • chainPolytope P}.ncard : R)) *
        (1 - X) ^ (Fintype.card P + 1) =
      ∑ w : LinExt P (Fintype.card P), X ^ #(descentSet (γ ∘ w.val)) := by
  simp only [ncard_intCast_mem_smul_chainPolytope_eq_orderPolytope (Nat.cast_nonneg _),
    mk_ncard_intCast_mem_smul_orderPolytope_mul_one_sub_X_pow R hγ hinj]

end TauCeti
