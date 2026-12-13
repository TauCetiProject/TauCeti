/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Polarization of symmetric multiadditive functions

A function `ρ` of `n` arguments in a commutative additive monoid that is symmetric and additive
in each argument is determined by its values on the diagonal:

`n! ρ(h₁, …, hₙ) = ∑_{I ⊆ {1, …, n}} (-1)^(n + |I|) ρ(s_I, …, s_I)`, with `s_I = ∑_{i ∈ I} hᵢ`.

Additivity expands `ρ(s_I, …, s_I)` as the sum of `ρ(h ∘ w)` over the maps `w` into `I`; the
coefficient of `ρ(h ∘ w)` is the alternating sum over the subsets containing the image of `w`,
which is `1` if `w` is onto and `0` otherwise, and the onto maps are the `n!` permutations.

## Main results

* `TauCeti.sum_powerset_filter_superset_neg_one_pow_card`: the alternating sum over the subsets of
  `s` containing `T` is `(-1)^|s|` if `T = s` and `0` otherwise.
* `TauCeti.sum_filter_surjective_eq_sum_perm`: the onto self-maps of a finite type are its
  permutations, as a sum.
* `TauCeti.factorial_mul_eq_sum_powerset`: the polarization identity.
* `TauCeti.sum_powerset_neg_one_pow_mul_card_pow`: `∑_{I ⊆ {1, …, n}} (-1)^(n + |I|) |I|ⁿ = n!`,
  the number of surjections of an `n`-set onto itself.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, arXiv:1806.05346v1 (2018), Lemma F.3 and Corollary F.4, for semigroups
  and nonempty `I`.
-/

public section

open Finset

namespace TauCeti

/-- The alternating sum over the subsets of `s` that contain `T` is `(-1)^|s|` if `T = s` and `0`
otherwise. -/
theorem sum_powerset_filter_superset_neg_one_pow_card {α R : Type*} [DecidableEq α] [Ring R]
    (s T : Finset α) :
    ∑ I ∈ s.powerset with T ⊆ I, (-1 : R) ^ #I = if T = s then (-1) ^ #s else 0 := by
  by_cases hT : T ⊆ s
  · -- `I ↦ I \ T` identifies the subsets of `s` containing `T` with the subsets of `s \ T`
    have h : ∑ I ∈ s.powerset with T ⊆ I, (-1 : R) ^ #I =
        ∑ J ∈ (s \ T).powerset, (-1 : R) ^ #T * (-1) ^ #J := by
      refine sum_nbij' (fun I ↦ I \ T) (fun J ↦ T ∪ J) ?_ ?_ ?_ ?_ ?_
      · intro I hI
        simp only [mem_filter, mem_powerset] at hI
        simpa using sdiff_subset_sdiff hI.1 le_rfl
      · intro J hJ
        simp only [mem_powerset, subset_sdiff] at hJ
        simpa using union_subset hT hJ.1
      · intro I hI
        simp only [mem_filter] at hI
        exact union_sdiff_of_subset hI.2
      · intro J hJ
        simp only [mem_powerset, subset_sdiff] at hJ
        exact union_sdiff_cancel_left hJ.2.symm
      · intro I hI
        simp only [mem_filter] at hI
        rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hI.2]
    have h' := congrArg (Int.cast (R := R)) (sum_powerset_neg_one_pow_card (x := s \ T))
    push_cast at h'
    rw [h, ← mul_sum, h']
    by_cases hs : T = s
    · subst hs
      simp
    · have hne : s \ T ≠ ∅ := fun h ↦ hs (subset_antisymm hT (sdiff_eq_empty_iff_subset.1 h))
      simp [hs, hne]
  · have hne : T ≠ s := fun h ↦ hT h.le
    simp only [hne, ↓reduceIte]
    refine sum_eq_zero ?_
    intro I hI
    simp only [mem_filter, mem_powerset] at hI
    exact absurd (hI.2.trans hI.1) hT

/-- A sum over the surjective self-maps of a finite type is the sum over its permutations. -/
theorem sum_filter_surjective_eq_sum_perm {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (g : (α → α) → M) :
    ∑ w ∈ univ.filter Function.Surjective, g w = ∑ σ : Equiv.Perm α, g σ := by
  have himage : univ.image (fun σ : Equiv.Perm α ↦ (σ : α → α)) =
      univ.filter Function.Surjective := by
    ext w
    simp only [mem_image, mem_univ, true_and, mem_filter]
    refine ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ σ.surjective, fun hw ↦ ?_⟩
    exact ⟨Equiv.ofBijective w ⟨Finite.injective_iff_surjective.2 hw, hw⟩, rfl⟩
  rw [← himage, sum_image fun σ _ τ _ h ↦ Equiv.coe_fn_injective h]

/-- **Polarization.** A function `ρ` of `n` arguments in a commutative additive monoid that is
symmetric and additive in each argument satisfies
`n! ρ(h) = ∑_{I ⊆ {0, …, n-1}} (-1)^(n + |I|) ρ(s_I, …, s_I)` with `s_I = ∑_{i ∈ I} h i`. -/
theorem factorial_mul_eq_sum_powerset {n : ℕ} {K : Type*} [AddCommMonoid K]
    (ρ : (Fin n → K) → ℝ) (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (h : Fin n → K), ρ (h ∘ σ) = ρ h)
    (hadd : ∀ (h : Fin n → K) (j : Fin n) (f g : K),
      ρ (Function.update h j (f + g)) = ρ (Function.update h j f) + ρ (Function.update h j g))
    (h : Fin n → K) :
    (n.factorial : ℝ) * ρ h =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℝ) ^ (n + I.card) * ρ (fun _ ↦ ∑ i ∈ I, h i) := by
  classical
  -- `ρ` is additive, hence `ℕ`-linear, in each argument
  have h0 (m : Fin n → K) (j : Fin n) : ρ (Function.update m j 0) = 0 := by
    have := hadd m j 0 0
    rw [add_zero] at this
    linarith
  have hsmul (m : Fin n → K) (j : Fin n) (c : ℕ) (x : K) :
      ρ (Function.update m j (c • x)) = c • ρ (Function.update m j x) := by
    induction c with
    | zero => simp only [zero_nsmul, h0]
    | succ c ih => rw [succ_nsmul, hadd, ih, succ_nsmul]
  let f : MultilinearMap (RingHom.id ℕ) (fun _ : Fin n ↦ K) ℝ :=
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
      (-1 : ℝ) ^ (n + #I) * (if ∀ k, w k ∈ I then ρ (h ∘ w) else 0) =
      if Function.Surjective w then ρ (h ∘ w) else 0 := by
    simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul, pow_add, ← mul_sum]
    have hsub (I : Finset (Fin n)) : (∀ k, w k ∈ I) ↔ univ.image w ⊆ I := by
      simp [subset_iff]
    have hsurj : univ.image w = univ ↔ Function.Surjective w := by
      simp [eq_univ_iff_forall, Function.Surjective]
    simp only [hsub, sum_powerset_filter_superset_neg_one_pow_card, hsurj, card_univ,
      Fintype.card_fin]
    split_ifs <;> simp [← pow_add, Even.neg_one_pow ⟨n, rfl⟩]
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  simp_rw [hcoef]
  rw [← sum_filter, sum_filter_surjective_eq_sum_perm]
  simp [hsymm, Fintype.card_perm]

/-- The number of surjections of `{0, …, n-1}` onto itself, by inclusion–exclusion:
`∑_{I ⊆ {0, …, n-1}} (-1)^(n + |I|) |I|ⁿ = n!`. -/
theorem sum_powerset_neg_one_pow_mul_card_pow (n : ℕ) :
    ∑ I ∈ (univ : Finset (Fin n)).powerset, (-1 : ℝ) ^ (n + #I) * (#I : ℝ) ^ n = n.factorial := by
  classical
  have h := factorial_mul_eq_sum_powerset (n := n) (K := ℝ) (fun h ↦ ∏ k, h k)
    (fun σ h ↦ Equiv.prod_comp σ h) (fun h j f g ↦ by
      simp only [prod_update_of_mem (mem_univ j), add_mul]) fun _ ↦ 1
  simpa using h.symm

end TauCeti
