/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Counting vectors on an affine slice by a dot product

Let `k` be a division ring with `q` elements and `ι` a finite type with `n` elements. Fix
`i ∈ ι` and `x ∈ k`. The affine slice `{w : ι → k | w i = x}` has `q^{n-1}` elements
(`TauCeti.natCard_apply_eq`, in `TauCeti.SetTheory.Cardinal.Finite`). For `v : ι → k` the number
of `w` in the slice with `w ⬝ᵥ v ≠ 0` is:

* `q^{n-1} - q^{n-2}` if `v` is not a multiple of `eᵢ`, since then `w ↦ (w i, w ⬝ᵥ v)` maps
  `ι → k` onto `k²` and its fibre over `(x, 0)` has `q^{n-2}` elements
  (`TauCeti.natCard_apply_eq_dotProduct_ne_zero`); over any infinite ring there are infinitely
  many such `w` (`TauCeti.infinite_apply_eq_dotProduct_ne_zero`);
* `q^{n-1}` if `v` is a nonzero multiple of `eᵢ` and `x ≠ 0`, since then `w ⬝ᵥ v = x vᵢ`
  (`TauCeti.natCard_apply_eq_dotProduct_ne_zero_of_forall`).

These count the vectors `eᵢ + c`, `c` supported off `i`, that are not orthogonal to `v`, as in the
coset count for the stabiliser of a line modulo a prime
(`HeckeRing.GLn.sum_indicator_doubleCoset_inv_lineParahoric`).

## References

The counting argument follows grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0,
Copyright 2026 Anthropic PBC), `Lib/Adelic/TraceFormula/LineCount.lean`
(`New.card_forms_missing_line`).
-/

public section

open Matrix Function

namespace TauCeti

variable {ι k : Type*} [Fintype ι]

/-- **Infinitely many vectors on an affine slice are not orthogonal to `v`.** Over an infinite
ring, if `v : ι → k` is not a multiple of `eᵢ`, then for every `x` infinitely many `w` with
`w i = x` satisfy `w ⬝ᵥ v ≠ 0`: for `vₐ ≠ 0` with `a ≠ i`, the vectors `x eᵢ + s eₐ` with
`x vᵢ + s vₐ ≠ 0`, which form an infinite set, since otherwise some `s` and `s + 1` would both
be zeros, giving `vₐ = 0`. This distinguishes the count
`TauCeti.natCard_apply_eq_dotProduct_ne_zero`, whose `Nat.card` is then `0`, from an empty set. -/
theorem infinite_apply_eq_dotProduct_ne_zero [Ring k] [Infinite k] {i : ι} {v : ι → k}
    (hv : ∃ a, a ≠ i ∧ v a ≠ 0) (x : k) :
    Infinite {w : ι → k // w i = x ∧ w ⬝ᵥ v ≠ 0} := by
  classical
  obtain ⟨a, ha, hva⟩ := hv
  have hdot (s : k) : (Pi.single i x + Pi.single a s) ⬝ᵥ v = x * v i + s * v a := by
    rw [add_dotProduct, single_dotProduct, single_dotProduct]
  have hS : {s : k | x * v i + s * v a ≠ 0}.Infinite := fun hS ↦ by
    -- otherwise some `s` and `s + 1` are both zeros of `s ↦ x vᵢ + s vₐ`
    obtain ⟨s, hs⟩ :=
      (hS.union (hS.preimage (add_left_injective 1).injOn)).infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or,
      not_not] at hs
    have h := hs.2
    rw [add_mul, one_mul, ← add_assoc, hs.1, zero_add] at h
    exact hva h
  have := hS.to_subtype
  exact Infinite.of_injective (fun s : {s : k | x * v i + s * v a ≠ 0} ↦
    ⟨Pi.single i x + Pi.single a s,
      by rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm ha), add_zero],
      by rw [hdot]; exact s.property⟩) fun s s' h ↦ Subtype.ext <| by
        simpa [Pi.single_eq_of_ne ha] using congrFun (congrArg Subtype.val h) a

/-- **Vectors on an affine slice not orthogonal to `v`.** Over a finite division ring `k` with `q`
elements, if `v : ι → k` is not a multiple of `eᵢ`, then for every `x` exactly `q^{n-1} - q^{n-2}`
of the `q^{n-1}` vectors `w` with `w i = x` satisfy `w ⬝ᵥ v ≠ 0`, where `n = |ι|`: the map
`w ↦ (w i, w ⬝ᵥ v)` is onto `k²`, so its fibre over `(x, 0)` has `q^{n-2}` elements. For `k`
infinite both sides are `0`. -/
theorem natCard_apply_eq_dotProduct_ne_zero [DivisionRing k] {i : ι} {v : ι → k}
    (hv : ∃ a, a ≠ i ∧ v a ≠ 0) (x : k) :
    Nat.card {w : ι → k // w i = x ∧ w ⬝ᵥ v ≠ 0} =
      Nat.card k ^ (Fintype.card ι - 1) - Nat.card k ^ (Fintype.card ι - 2) := by
  classical
  obtain ⟨a, ha, hva⟩ := hv
  have hn : Fintype.card ι - 1 = Fintype.card ι - 2 + 1 := by
    have : 1 < Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨a, i, ha⟩
    omega
  cases finite_or_infinite k with
  | inr hk =>
    have := infinite_apply_eq_dotProduct_ne_zero ⟨a, ha, hva⟩ x
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite (α := k), hn,
      zero_pow (Nat.succ_ne_zero _), zero_tsub]
  | inl hk =>
  have := Fintype.ofFinite k
  set f : (ι → k) →+ k × k :=
    { toFun := fun w ↦ (w i, w ⬝ᵥ v)
      map_zero' := by simp
      map_add' := fun w w' ↦ by simp [add_dotProduct] }
  have hf (w : ι → k) : f w = (w i, w ⬝ᵥ v) := rfl
  have hsurj : Surjective f := fun y ↦
    ⟨Pi.single i y.fst + Pi.single a ((y.snd - y.fst * v i) / v a), by
      rw [hf, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm ha), add_zero,
        add_dotProduct, single_dotProduct, single_dotProduct, div_mul_cancel₀ _ hva,
        add_sub_cancel]⟩
  -- the kernel of `f` has `q^{n-2}` elements
  have hker : Nat.card f.ker = Nat.card k ^ (Fintype.card ι - 2) := by
    have h := AddSubgroup.card_ker_mul_card_of_surjective hsurj
    rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := ι), ← sq,
      show Fintype.card ι = Fintype.card ι - 2 + 2 by omega, pow_add] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos Nat.card_pos 2) h
  -- the slice splits into the vectors not orthogonal to `v` and the fibre of `f` over `(x, 0)`
  have hsplit : Nat.card {w : ι → k // w i = x ∧ w ⬝ᵥ v ≠ 0} +
      Nat.card {w : ι → k // f w = (x, 0)} = Nat.card {w : ι → k // w i = x} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, hf, Prod.mk.injEq]
    simp_rw [← Finset.filter_filter, ne_eq]
    rw [add_comm, Finset.card_filter_add_card_filter_not]
  rw [AddMonoidHom.card_fiber_eq_card_ker f (hsurj (x, 0)).choose_spec, hker, natCard_apply_eq,
    hn] at hsplit
  rw [hn]
  exact Nat.eq_sub_of_add_eq hsplit

/-- When `v` is a nonzero multiple of `eᵢ` and `x ≠ 0`, every vector `w` with `w i = x` has
`w ⬝ᵥ v = x vᵢ ≠ 0`, so all `|k|^{|ι| - 1}` of them are counted. -/
theorem natCard_apply_eq_dotProduct_ne_zero_of_forall [NonUnitalNonAssocSemiring k]
    [NoZeroDivisors k] {i : ι}
    {v : ι → k} (hvi : v i ≠ 0) (hv : ∀ a, a ≠ i → v a = 0) {x : k} (hx : x ≠ 0) :
    Nat.card {w : ι → k // w i = x ∧ w ⬝ᵥ v ≠ 0} = Nat.card k ^ (Fintype.card ι - 1) := by
  classical
  have h (w : ι → k) : w ⬝ᵥ v = w i * v i := by
    rw [dotProduct, Finset.sum_eq_single i (fun b _ hb ↦ by rw [hv b hb, mul_zero]) (by simp)]
  rw [← natCard_apply_eq i x]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ⟨And.left, fun hw ↦
    ⟨hw, by rw [h, hw]; exact mul_ne_zero hx hvi⟩⟩)

end TauCeti
