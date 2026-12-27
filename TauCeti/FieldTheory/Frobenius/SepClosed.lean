/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.LinearAlgebra.LinearIndependent.Iterate
import TauCeti.LinearAlgebra.Matrix.SemilinearMap

/-!
# The equation `F x - x = v` over a separably closed field

Let `k` be a separably closed field of characteristic `p`, let `q = p ^ f` with `f ≠ 0`, and let
`F` be an endomorphism of a finite-dimensional `k`-vector space which is semilinear for the
`q`-power Frobenius. Then `F x - x = v` has a solution `x` for every `v`. No condition on `F` is
needed: it may have a kernel, and if `k` is not perfect, its range need not be a subspace.

For the proof, let `Fⁿ⁺¹ v = ∑ aᵢ Fⁱ v`. The vector `x = ∑ dⱼ Fʲ v` is a solution if its
coordinates satisfy `d₀ = a₀ t ^ q - 1` and `dⱼ₊₁ = dⱼ ^ q + aⱼ₊₁ t ^ q` for `t = dₙ`. These
equations give each `dⱼ` as a polynomial `Dⱼ` in `t` with derivative zero, and `Dₙ(t) = t` remains.
This adapts the proof of `LinearMap.exists_ne_zero_isFixedPt_of_iterate_ne_zero_iterateFrobenius` in
`TauCeti.FieldTheory.Frobenius.FixedPoints`: the term `-1` in `d₀` is new.
The polynomial `Dₙ - X` has derivative `-1`, so it is separable and has a root in `k`.

The same holds if `F` is semilinear for the inverse of the `q`-power Frobenius. By induction on the
dimension, one can assume that `F` is surjective. Then it has a section which is semilinear for the
Frobenius.

For `F x = a x ^ q` on `k` this is the Artin–Schreier equation `a x ^ q - x = v`.

## Main results

* `LinearMap.surjective_sub_id_iterateFrobenius`: the map `x ↦ F x - x` is surjective.
* `LinearMap.surjective_sub_id_of_pow_eq`: the same for a map which is semilinear for the inverse of
  the `q`-power Frobenius.

## References

* K. S. Kedlaya, *p-adic Differential Equations*, Cambridge University Press, 2010, §14.6 and §19.1,
  for the lift of fixed vectors that uses this equation.
-/

public section

open Finset Function Module Polynomial Submodule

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
  obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun k).1 hspan
  -- the coordinates of the solution, as polynomials in the last coordinate
  let D : Fin (n + 1) → k[X] := Fin.induction (C (a 0) * X ^ p ^ f - 1)
    fun i P ↦ P ^ p ^ f + C (a i.succ) * X ^ p ^ f
  have hD0 : D 0 = C (a 0) * X ^ p ^ f - 1 := Fin.induction_zero ..
  have hDsucc (i : Fin n) : D i.succ = D i.castSucc ^ p ^ f + C (a i.succ) * X ^ p ^ f :=
    Fin.induction_succ ..
  have hder (i : Fin (n + 1)) : derivative (D i) = 0 := by
    cases i using Fin.cases <;> simp [hD0, hDsucc, derivative_pow, hq0]
  have hsub : derivative (D (Fin.last n) - X) = -1 := by simp [hder]
  have hsep : (D (Fin.last n) - X).Separable := by
    rw [separable_def, hsub]
    exact isCoprime_one_right.neg_right
  obtain ⟨t, ht⟩ := IsSepClosed.exists_root (D (Fin.last n) - X) (fun h ↦ by
    rw [eq_C_of_degree_eq_zero h, derivative_C] at hsub
    simp at hsub) hsep
  have hlast : (D (Fin.last n)).eval t = t := by simpa [sub_eq_zero] using ht
  refine ⟨∑ i, (D i).eval t • F^[i] v, ?_⟩
  beta_reduce
  -- `F` acts through the companion matrix, so only the coordinate of `v` changes
  rw [← sum_companion_mulVec_smul F ha, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  simp [Matrix.companion_mulVec_apply_zero, Matrix.companion_mulVec_apply_succ, hlast, hD0, hDsucc,
    _root_.iterateFrobenius_def, ← sub_smul]

/-- **Solvability of `F x - x = v`, for the inverse of the Frobenius.** Over a separably closed
field of characteristic `p`, let `F` be an endomorphism of a finite-dimensional space which is
semilinear for an endomorphism `τ` of the field with `τ c ^ p ^ f = c`, where `f ≠ 0`. Then
`x ↦ F x - x` is surjective. -/
theorem surjective_sub_id_of_pow_eq (hf : f ≠ 0) {τ : k →+* k} (hτ : ∀ c, τ c ^ p ^ f = c)
    (F : V →ₛₗ[τ] V) : Surjective fun x ↦ F x - x := by
  have hτ' (c : k) : τ (c ^ p ^ f) = c := by rw [map_pow, hτ]
  have : RingHomSurjective τ := ⟨fun c ↦ ⟨_, hτ' c⟩⟩
  induction hn : finrank k V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  intro v
  by_cases hF : range F = ⊤
  · -- a section `G` of `F` is semilinear for the Frobenius, and `x = G w` for `G w - w = -v`
    let b := finBasis k V
    choose w hw using fun i ↦ range_eq_top.1 hF (b i)
    let G : V →ₛₗ[_root_.iterateFrobenius k p f] V :=
      { toFun x := ∑ i, _root_.iterateFrobenius k p f (b.repr x i) • w i
        map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
        map_smul' c x := by simp [mul_smul, Finset.smul_sum] }
    have hG (x : V) : F (G x) = x := by
      simp [G, hw, _root_.iterateFrobenius_def, hτ', b.sum_repr]
    obtain ⟨x, hx⟩ := surjective_sub_id_iterateFrobenius hf G (-v)
    exact ⟨G x, by beta_reduce at hx ⊢; rw [hG, ← neg_sub, hx, neg_neg]⟩
  · -- the range of `F` contains `F v`, and `F` acts on it
    obtain ⟨⟨w, _⟩, hw⟩ := ih _ (hn ▸ finrank_lt hF)
      (F.restrict fun x (_ : x ∈ range F) ↦ mem_range_self F x) rfl ⟨F v, mem_range_self F v⟩
    refine ⟨w - v, ?_⟩
    have hw : F w - w = F v := by simpa using congrArg Subtype.val hw
    beta_reduce
    rw [map_sub, ← hw]
    abel

end LinearMap
