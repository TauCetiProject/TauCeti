/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Multilinear.Basic
import TauCeti.Algebra.BigOperators.Perm
import TauCeti.Data.Finset.Basic

/-!
# Polarization of symmetric multiadditive functions

A function `ρ` of `n` arguments in a commutative additive monoid, with values in an additive
commutative group, that is symmetric and additive in each argument is determined up to `n!` by its
values on the diagonal:

`n! ρ(h₁, …, hₙ) = ∑_{I ⊆ {1, …, n}} (-1)^(n + |I|) ρ(s_I, …, s_I)`, with `s_I = ∑_{i ∈ I} hᵢ`.

Additivity expands `ρ(s_I, …, s_I)` as the sum of `ρ(h ∘ w)` over the maps `w` into `I`; the
coefficient of `ρ(h ∘ w)` is the alternating sum over the subsets containing the image of `w`,
which is `1` if `w` is onto and `0` otherwise
(`Finset.sum_Icc_neg_one_pow_card_sub_card_right`), and the onto maps are the `n!` permutations
(`Equiv.Perm.sum_filter_surjective_eq_sum_perm`).

## Main results

* `TauCeti.factorial_smul_eq_sum_powerset`: the polarization identity, for values in an additive
  commutative group.
* `TauCeti.factorial_mul_eq_sum_powerset`: the polarization identity for values in a ring, with
  the signs and `n!` as ring elements.
* `TauCeti.sum_powerset_neg_one_pow_mul_card_pow`: `∑_{I ⊆ {1, …, n}} (-1)^(n + |I|) |I|ⁿ = n!`
  in every ring, the number of surjections of an `n`-set onto itself.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, arXiv:1806.05346v1 (2018), Lemma F.3 and Corollary F.4, for semigroups
  and nonempty `I`.
-/

public section

open Finset

namespace TauCeti

/-- **Polarization.** A function `ρ` of `n` arguments in a commutative additive monoid, with values
in an additive commutative group, that is symmetric and additive in each argument satisfies
`n! • ρ(h) = ∑_{I ⊆ {0, …, n-1}} (-1)^(n + |I|) • ρ(s_I, …, s_I)` with `s_I = ∑_{i ∈ I} h i`. -/
theorem factorial_smul_eq_sum_powerset {n : ℕ} {K M : Type*} [AddCommMonoid K] [AddCommGroup M]
    (ρ : (Fin n → K) → M) (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (h : Fin n → K), ρ (h ∘ σ) = ρ h)
    (hadd : ∀ (h : Fin n → K) (j : Fin n) (f g : K),
      ρ (Function.update h j (f + g)) = ρ (Function.update h j f) + ρ (Function.update h j g))
    (h : Fin n → K) :
    n.factorial • ρ h =
      ∑ I ∈ (univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ (n + #I) • ρ (fun _ ↦ ∑ i ∈ I, h i) := by
  classical
  -- `ρ` is additive, hence `ℕ`-linear, in each argument
  have h0 (m : Fin n → K) (j : Fin n) : ρ (Function.update m j 0) = 0 := by
    simpa using hadd m j 0 0
  have hsmul (m : Fin n → K) (j : Fin n) (c : ℕ) (x : K) :
      ρ (Function.update m j (c • x)) = c • ρ (Function.update m j x) := by
    induction c with
    | zero => simp only [zero_nsmul, h0]
    | succ c ih => rw [succ_nsmul, hadd, ih, succ_nsmul]
  let f : MultilinearMap (RingHom.id ℕ) (fun _ : Fin n ↦ K) M :=
    { toFun := ρ
      map_update_add' := fun m i x y ↦ by convert hadd m i x y
      map_update_smul' := fun m i c x ↦ by convert hsmul m i c x }
  -- additivity expands `ρ (s_I, …, s_I)` over the maps into `I`
  have hexp (I : Finset (Fin n)) : ρ (fun _ ↦ ∑ i ∈ I, h i) =
      ∑ w, if ∀ k, w k ∈ I then ρ (h ∘ w) else 0 := by
    rw [← sum_filter]
    convert f.map_sum_finset (fun _ i ↦ h i) (fun _ ↦ I) using 1
    refine sum_congr ?_ fun w _ ↦ rfl
    ext w
    simp [Fintype.mem_piFinset]
  -- the coefficient of `ρ (h ∘ w)` is `1` for onto `w` and `0` otherwise
  have hcoef (w : Fin n → Fin n) : ∑ I ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℤ) ^ (n + #I) • (if ∀ k, w k ∈ I then ρ (h ∘ w) else 0) =
      if Function.Surjective w then ρ (h ∘ w) else 0 := by
    have hIcc : {I ∈ (univ : Finset (Fin n)).powerset | ∀ k, w k ∈ I} =
        Icc (univ.image w) univ := by
      ext I
      simp [subset_iff]
    have hsign (I : Finset (Fin n)) :
        (-1 : ℤ) ^ (n + #I) = (-1) ^ (#(univ : Finset (Fin n)) - #I) := by
      rw [card_univ, Fintype.card_fin]
      exact neg_one_pow_congr (by grind [card_finset_fin_le I])
    have hsurj : univ.image w = univ ↔ Function.Surjective w := by
      simp [eq_univ_iff_forall, Function.Surjective]
    simp only [smul_ite, smul_zero, hsign]
    rw [← sum_filter, hIcc, ← sum_smul, sum_Icc_neg_one_pow_card_sub_card_right]
    simp [hsurj]
  simp_rw [hexp, smul_sum]
  rw [sum_comm]
  simp_rw [hcoef]
  rw [← sum_filter, Equiv.Perm.sum_filter_surjective_eq_sum_perm]
  simp [hsymm, Fintype.card_perm]

/-- **Polarization for values in a ring.** A ring-valued function `ρ` of `n` arguments in a
commutative additive monoid that is symmetric and additive in each argument satisfies
`n! ρ(h) = ∑_{I ⊆ {0, …, n-1}} (-1)^(n + |I|) ρ(s_I, …, s_I)` with `s_I = ∑_{i ∈ I} h i`. -/
theorem factorial_mul_eq_sum_powerset {n : ℕ} {K R : Type*} [AddCommMonoid K] [Ring R]
    (ρ : (Fin n → K) → R) (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (h : Fin n → K), ρ (h ∘ σ) = ρ h)
    (hadd : ∀ (h : Fin n → K) (j : Fin n) (f g : K),
      ρ (Function.update h j (f + g)) = ρ (Function.update h j f) + ρ (Function.update h j g))
    (h : Fin n → K) :
    (n.factorial : R) * ρ h =
      ∑ I ∈ (univ : Finset (Fin n)).powerset,
        (-1 : R) ^ (n + #I) * ρ (fun _ ↦ ∑ i ∈ I, h i) := by
  simpa [nsmul_eq_mul, zsmul_eq_mul] using factorial_smul_eq_sum_powerset ρ hsymm hadd h

/-- The number of surjections of `{0, …, n-1}` onto itself, by inclusion–exclusion, in any ring:
`∑_{I ⊆ {0, …, n-1}} (-1)^(n + |I|) |I|ⁿ = n!`. -/
theorem sum_powerset_neg_one_pow_mul_card_pow {R : Type*} [Ring R] (n : ℕ) :
    ∑ I ∈ (univ : Finset (Fin n)).powerset, (-1 : R) ^ (n + #I) * (#I : R) ^ n = n.factorial := by
  -- over `ℤ` this is the polarization identity for the product of `n` integers, all equal to `1`
  have h : ∑ I ∈ (univ : Finset (Fin n)).powerset, (-1 : ℤ) ^ (n + #I) * (#I : ℤ) ^ n =
      n.factorial := by
    simpa using (factorial_mul_eq_sum_powerset (fun h : Fin n → ℤ ↦ ∏ k, h k)
      (fun σ h ↦ Equiv.prod_comp σ h) (fun h j f g ↦ by
        simp only [prod_update_of_mem (mem_univ j), add_mul]) fun _ ↦ 1).symm
  exact_mod_cast congrArg (Int.cast (R := R)) h

end TauCeti
