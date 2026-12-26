/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.LinearAlgebra.LinearIndependent.Iterate

/-!
# The equation `F x - x = v` over a separably closed field

Let `k` be a separably closed field of characteristic `p`, let `q = p ^ f` with `f ≠ 0`, and let
`F` be an endomorphism of a finite-dimensional `k`-vector space which is semilinear for the
`q`-power Frobenius. Then `F x - x = v` has a solution `x` for every `v`. No condition on `F` is
needed: it may have a kernel, and if `k` is not perfect, its range need not be a subspace.

For the proof, let `Fⁿ⁺¹ v = ∑ aᵢ Fⁱ v`. The vector `x = ∑ dⱼ Fʲ v` is a solution if its
coordinates satisfy `d₀ = a₀ t ^ q - 1` and `dⱼ₊₁ = dⱼ ^ q + aⱼ₊₁ t ^ q` for `t = dₙ`. These
equations give each `dⱼ` as a polynomial `Dⱼ` in `t` with derivative zero, and `Dₙ(t) = t` remains.
The polynomial `Dₙ - X` has derivative `-1`, so it is separable and has a root in `k`.

For `F x = a x ^ q` on `k` this is the Artin–Schreier equation `a x ^ q - x = v`.

## Main results

* `LinearMap.surjective_sub_id_iterateFrobenius`: the map `x ↦ F x - x` is surjective.

## References

* K. S. Kedlaya, *p-adic Differential Equations*, Cambridge University Press, 2010, §14.6 and §19.1,
  for the lift of fixed vectors that uses this equation.
-/

public section

open Finset Function Polynomial Submodule

namespace LinearMap

variable {k V : Type*} [Field k] [IsSepClosed k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {p f : ℕ} [Fact p.Prime] [CharP k p]

/-- **Solvability of `F x - x = v`.** Over a separably closed field of characteristic `p`, let `F`
be an endomorphism of a finite-dimensional space which is semilinear for the Frobenius
`c ↦ c ^ p ^ f` with `f ≠ 0`. Then `x ↦ F x - x` is surjective. -/
theorem surjective_sub_id_iterateFrobenius (hf : f ≠ 0)
    (F : V →ₛₗ[_root_.iterateFrobenius k p f] V) : Surjective fun x ↦ F x - x := by
  intro v
  obtain rfl | hv := eq_or_ne v 0
  · exact ⟨0, by simp⟩
  have hq0 : ((p ^ f : ℕ) : k) = 0 := by simp [hf]
  obtain ⟨n, -, hspan⟩ := exists_linearIndependent_iterate_mem_span (K := k) (v := v) F hv
  obtain ⟨a', ha'⟩ := (mem_span_range_iff_exists_fun k).1 hspan
  -- the coefficients of the relation `Fⁿ⁺¹ v = ∑ aᵢ Fⁱ v`, indexed by `ℕ`
  let a : ℕ → k := fun i ↦ if h : i < n + 1 then a' ⟨i, h⟩ else 0
  have hrel : F^[n + 1] v = ∑ i ∈ Finset.range (n + 1), a i • F^[i] v := by
    rw [← ha', ← Fin.sum_univ_eq_sum_range (fun i ↦ a i • F^[i] v)]
    simp [a, Fin.is_le]
  -- the coordinates of the solution, as polynomials in the last coordinate
  let D : ℕ → k[X] := Nat.rec (C (a 0) * X ^ p ^ f - 1)
    fun j P ↦ P ^ p ^ f + C (a (j + 1)) * X ^ p ^ f
  have hder (j : ℕ) : derivative (D j) = 0 := by
    cases j <;> simp [D, derivative_pow, hq0]
  have hsub : derivative (D n - X) = -1 := by simp [hder]
  have hsep : (D n - X).Separable := by
    rw [separable_def, hsub]
    exact isCoprime_one_right.neg_right
  obtain ⟨t, ht⟩ := IsSepClosed.exists_root (D n - X) (fun h ↦ by
    rw [eq_C_of_degree_eq_zero h, derivative_C] at hsub
    simp at hsub) hsep
  have hdn : (D n).eval t = t := by simpa [sub_eq_zero] using ht
  have hd0 : (D 0).eval t = a 0 * t ^ p ^ f - 1 := by simp [D]
  have hdsucc (j : ℕ) : (D (j + 1)).eval t = (D j).eval t ^ p ^ f + a (j + 1) * t ^ p ^ f := by
    simp [D]
  refine ⟨∑ j ∈ Finset.range (n + 1), (D j).eval t • F^[j] v, ?_⟩
  simp only [map_sum, map_smulₛₗ, _root_.iterateFrobenius_def, ← iterate_succ_apply' F]
  rw [sum_range_succ, hdn, hrel, sum_range_succ', sum_range_succ' _ n, hd0]
  simp only [hdsucc, add_smul, sub_smul, one_smul, mul_smul, smul_add, Finset.smul_sum,
    sum_add_distrib, iterate_zero, id_eq, smul_comm (t ^ p ^ f), Nat.succ_eq_add_one]
  abel

end LinearMap
