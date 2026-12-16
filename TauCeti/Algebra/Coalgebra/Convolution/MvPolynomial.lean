/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Convolution of polynomial-valued linear maps

Let `C` be a coalgebra over `R` and `A` a commutative `R`-algebra. This file computes the
coefficients of convolution products of linear maps from `C` to `MvPolynomial σ A`, as convolution
products of linear maps from `C` to `A`.

* `LinearMap.coeff_convMul_apply`: the coefficient of `f * g` at `t` is the sum over `p + q = t` of
  the convolution products of the coefficients of `f` at `p` and of `g` at `q`.
* `LinearMap.coeff_list_prod_map_convMul_apply`: if `f i` takes values in the polynomials in the
  single letter `x_i`, with coefficient `u i n` at `x_i ^ n`, the convolution product of the `f i`,
  for `i` in a list of distinct letters, has at a monomial `∏ x_i ^ (t i)` in these letters the
  coefficient given by the convolution product of the `u i (t i)` in the same order, and has no
  other monomials.

The second statement is how a product over an ordered alphabet turns a bialgebra that need not be
cocommutative into polynomials that depend on the order of the letters.
-/

public section

open MvPolynomial WithConv

namespace LinearMap

variable {R C A σ : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [CommSemiring A]
  [Algebra R A] [DecidableEq σ]

/-- The coefficient of a convolution product of polynomial-valued linear maps at `t` is the sum,
over the decompositions `t = p + q`, of the convolution products of the coefficients at `p` and at
`q`. -/
theorem coeff_convMul_apply [CoalgebraStruct R C] (f g : WithConv (C →ₗ[R] MvPolynomial σ A))
    (t : σ →₀ ℕ) (c : C) :
    ((f * g) c).coeff t = ∑ p ∈ Finset.antidiagonal t,
      (toConv ((lcoeff (R := A) p.1).restrictScalars R ∘ₗ f.ofConv) *
        toConv ((lcoeff (R := A) p.2).restrictScalars R ∘ₗ g.ofConv)) c := by
  simp only [(Coalgebra.Repr.arbitrary R c).convMul_apply, coeff_sum, coeff_mul, comp_apply,
    restrictScalars_apply, lcoeff_apply]
  exact Finset.sum_comm

/-- **Coefficients of an ordered product of one-letter factors.** For each letter `i` let `f i` be a
linear map from a coalgebra to the polynomials in the letter `x_i`, with coefficient `u i n` at
`x_i ^ n`. For a list `l` of distinct letters, the coefficient at `∏ x_i ^ (t i)` of the convolution
product of the `f i`, in the order of `l`, is the convolution product of the `u i (t i)` in the same
order if every letter of the monomial is in `l`, and `0` otherwise. -/
theorem coeff_list_prod_map_convMul_apply [Coalgebra R C]
    {f : σ → WithConv (C →ₗ[R] MvPolynomial σ A)} {u : σ → ℕ → WithConv (C →ₗ[R] A)}
    (hf : ∀ i (t : σ →₀ ℕ) c,
      (f i c).coeff t = if t = Finsupp.single i (t i) then u i (t i) c else 0)
    {l : List σ} (hl : l.Nodup) (t : σ →₀ ℕ) (c : C) :
    ((l.map f).prod c).coeff t =
      if t.support ⊆ l.toFinset then (l.map fun i => u i (t i)).prod c else 0 := by
  induction l generalizing t c with
  | nil => simp [coeff_C, eq_comm]
  | cons i l ih =>
    obtain ⟨hil, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, coeff_convMul_apply]
    have hfi (p : σ →₀ ℕ) : toConv ((lcoeff (R := A) p).restrictScalars R ∘ₗ (f i).ofConv) =
        if p = Finsupp.single i (p i) then u i (p i) else 0 := by
      ext x
      refine (hf i p x).trans ?_
      split_ifs <;> simp
    have hfl (q : σ →₀ ℕ) :
        toConv ((lcoeff (R := A) q).restrictScalars R ∘ₗ (l.map f).prod.ofConv) =
          if q.support ⊆ l.toFinset then (l.map fun j => u j (q j)).prod else 0 := by
      ext x
      refine (ih hl q x).trans ?_
      split_ifs <;> simp
    simp only [hfi, hfl]
    -- Only the decomposition of `t` into its part at `i` and its part away from `i` contributes.
    rw [Finset.sum_eq_single_of_mem (Finsupp.single i (t i), t.erase i)
      (Finset.mem_antidiagonal.mpr (Finsupp.single_add_erase i t))]
    · have hsupp : (t.erase i).support ⊆ l.toFinset ↔ t.support ⊆ (i :: l).toFinset := by
        rw [Finsupp.support_erase, List.toFinset_cons, Finset.subset_insert_iff]
      have hmap : (l.map fun j => u j (t.erase i j)) = l.map fun j => u j (t j) :=
        List.map_congr_left fun j hj => by
          rw [Finsupp.erase_ne (ne_of_mem_of_not_mem hj hil)]
      simp only [Finsupp.single_eq_same, ite_true, hsupp, hmap, List.map_cons, List.prod_cons]
      split_ifs <;> simp
    · rintro ⟨p, q⟩ hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      dsimp only at hpq ⊢
      split_ifs with hp hq
      · refine absurd ?_ hne
        have hqi : q i = 0 := by
          by_contra h
          exact hil (List.mem_toFinset.mp (hq (Finsupp.mem_support_iff.mpr h)))
        have hti : t i = p i := by rw [← hpq, Finsupp.add_apply, hqi, add_zero]
        have hp' : p = Finsupp.single i (t i) := by rw [hti]; exact hp
        refine Prod.ext hp' ?_
        rw [← Finsupp.single_add_erase i t, ← hp'] at hpq
        exact add_left_cancel hpq
      all_goals simp

end LinearMap
