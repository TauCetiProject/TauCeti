/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Flag.Basic
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Multinomial
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.Group.Subgroup.Sdiff
import TauCeti.LinearAlgebra.Submodule.CardFinrank
import TauCeti.Order.Fin.Basic

/-!
# Counting flags and adapted bases over a finite field

Let `V` be a vector space of dimension `n` over a finite division ring `K` with `q` elements. A
*partial flag* of type `(a₀, …, aₖ)`, where `a₀ + ⋯ + aₖ = n`, is a chain `W₀ ≤ ⋯ ≤ Wₖ₋₁` of
subspaces with `dim Wᵢ = a₀ + ⋯ + aᵢ`; parts equal to `0` are allowed and repeat a subspace. The
partial flags of this type number the Gaussian multinomial coefficient `[n; a₀, …, aₖ]_q`. One
chooses the largest subspace `Wₖ₋₁` first, in `[n, a₀ + ⋯ + aₖ₋₁]_q` ways, and then a partial flag
inside it.

The complete flags, the case of `n` parts equal to `1`, number `[n]_q!`. The bases adapted to a
fixed complete flag number `q ^ (n choose 2) * (q - 1) ^ n`, since the vector `bᵢ` is chosen among
the `q ^ (i + 1) - q ^ i` vectors of the `(i + 1)`-dimensional member outside the `i`-dimensional
one.

## Main results

* `TauCeti.card_partialFlag_le_eq_prod_gaussianBinomial`,
  `TauCeti.card_partialFlag_eq_prod_gaussianBinomial`: the chains `W₀ ≤ ⋯ ≤ Wₖ₋₁` of subspaces of
  prescribed dimensions, inside a given subspace or in the whole space, as a product of Gaussian
  binomial coefficients.
* `TauCeti.card_partialFlag_eq_qMultinomial`, `TauCeti.card_partialFlag_mul_prod_qFactorial`: the
  partial flags of a given type number a Gaussian multinomial coefficient.
* `TauCeti.card_flag_submodule`: there are `[n]_q!` complete flags.
* `TauCeti.card_basis_toFlag_eq`: a complete flag has `q ^ (n choose 2) * (q - 1) ^ n` adapted
  bases.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Propositions 1.10.1 and 1.10.12
  and Section 3.13.
-/

public section

open Finset Module Submodule

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

section Finite

variable [Finite K] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- **Chains of subspaces of prescribed dimensions inside a subspace.** For dimensions `d₀, …, dₖ`
with `dₖ = dim U`, the chains `W₀ ≤ ⋯ ≤ Wₖ₋₁` of subspaces of `U` with `dim Wᵢ = dᵢ` number
`∏_{i < k} [dᵢ₊₁, dᵢ]_q`. If the `dᵢ` are not weakly increasing, both sides are `0`. -/
theorem card_partialFlag_le_eq_prod_gaussianBinomial (U : Submodule K V)
    [FiniteDimensional K U] {k : ℕ} (d : Fin (k + 1) → ℕ) (hd : d (Fin.last k) = finrank K U) :
    Nat.card {W : Fin k → Submodule K V //
        Monotone W ∧ (∀ i, W i ≤ U) ∧ ∀ i, finrank K (W i) = d i.castSucc} =
      ∏ i : Fin k, gaussianBinomial (Nat.card K) (d i.succ) (d i.castSucc) := by
  induction k generalizing U with
  | zero =>
    have : Unique {W : Fin 0 → Submodule K V //
        Monotone W ∧ (∀ i, W i ≤ U) ∧ ∀ i, finrank K (W i) = d i.castSucc} :=
      { default := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
        uniq := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
    rw [Nat.card_unique, Fin.prod_univ_zero]
  | succ k ih =>
    have : Finite U := Module.finite_of_finite K
    have : Finite (Submodule K U) := .of_injective _ SetLike.coe_injective
    have : Finite (Set.Iic U) := .of_equiv _ U.mapIic.toEquiv
    -- the largest subspace of the chain, of dimension `d k`
    let Top := {Y : Submodule K V // Y ≤ U ∧ finrank K Y = d (Fin.last k).castSucc}
    have : Finite Top :=
      .of_injective _ (Subtype.impEmbedding _ (· ∈ Set.Iic U) fun _ hY ↦ hY.1).injective
    have : Fintype Top := .ofFinite _
    have (Y : Top) : FiniteDimensional K Y.val := finiteDimensional_of_le Y.property.1
    have (Y : Top) : Finite {W : Fin k → Submodule K V //
        Monotone W ∧ (∀ i, W i ≤ Y.val) ∧ ∀ i, finrank K (W i) = d i.castSucc.castSucc} :=
      .of_injective (fun W i ↦ (⟨W.val i, (W.property.2.1 i).trans Y.property.1⟩ : Set.Iic U))
        fun _ _ h ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))
    let e : {W : Fin (k + 1) → Submodule K V //
          Monotone W ∧ (∀ i, W i ≤ U) ∧ ∀ i, finrank K (W i) = d i.castSucc} ≃
        Σ Y : Top, {W : Fin k → Submodule K V //
          Monotone W ∧ (∀ i, W i ≤ Y.val) ∧ ∀ i, finrank K (W i) = d i.castSucc.castSucc} :=
      { toFun W := ⟨⟨W.val (Fin.last k), W.property.2.1 _, W.property.2.2 _⟩, Fin.init W.val,
          W.property.1.comp Fin.strictMono_castSucc.monotone,
          fun i ↦ W.property.1 (Fin.le_last _), fun i ↦ W.property.2.2 _⟩
        invFun x := ⟨Fin.snoc x.2.val x.1.val, by
          obtain ⟨⟨Y, hYU, hY⟩, W, hW, hWY, hWd⟩ := x
          exact ⟨Fin.monotone_snoc hW hWY,
            Fin.lastCases (by simpa using hYU) fun i ↦ by simpa using (hWY i).trans hYU,
            Fin.lastCases (by rwa [Fin.snoc_last]) fun i ↦ by rw [Fin.snoc_castSucc]; exact hWd i⟩⟩
        left_inv W := by simp
        right_inv x := Sigma.subtype_ext (Subtype.ext (by simp)) (by simp) }
    have hTop : Nat.card Top = gaussianBinomial (Nat.card K) (d (Fin.last (k + 1)))
        (d (Fin.last k).castSucc) := by
      simpa [hd] using card_submodule_Icc_finrank_eq_gaussianBinomial (bot_le : ⊥ ≤ U)
        (k := d (Fin.last k).castSucc) (by simp)
    rw [Nat.card_congr e, Nat.card_sigma, Fin.prod_univ_castSucc, Fin.succ_last, ← hTop,
      sum_congr rfl fun Y _ ↦ ih Y.val (fun i ↦ d i.castSucc) Y.property.2.symm]
    simp [Nat.card_eq_fintype_card, mul_comm]

/-- **Chains of subspaces of prescribed dimensions.** For dimensions `d₀, …, dₖ` with `dₖ = dim V`,
the chains `W₀ ≤ ⋯ ≤ Wₖ₋₁` of subspaces of `V` with `dim Wᵢ = dᵢ` number
`∏_{i < k} [dᵢ₊₁, dᵢ]_q`. If the `dᵢ` are not weakly increasing, both sides are `0`. -/
theorem card_partialFlag_eq_prod_gaussianBinomial {k : ℕ} (d : Fin (k + 1) → ℕ)
    (hd : d (Fin.last k) = finrank K V) :
    Nat.card {W : Fin k → Submodule K V //
        Monotone W ∧ ∀ i, finrank K (W i) = d i.castSucc} =
      ∏ i : Fin k, gaussianBinomial (Nat.card K) (d i.succ) (d i.castSucc) := by
  simpa using card_partialFlag_le_eq_prod_gaussianBinomial (⊤ : Submodule K V) d (by simp [hd])

/-- **The number of partial flags of a given type.** For a weak composition `a` of `dim V` into
`k + 1` parts, the chains `W₀ ≤ ⋯ ≤ Wₖ₋₁` of subspaces of `V` with `dim Wᵢ = a₀ + ⋯ + aᵢ` number the
Gaussian multinomial coefficient `[dim V; a₀, …, aₖ]_q`. -/
theorem card_partialFlag_eq_qMultinomial {k : ℕ} (a : Fin (k + 1) → ℕ)
    (ha : ∑ j, a j = finrank K V) :
    Nat.card {W : Fin k → Submodule K V //
        Monotone W ∧ ∀ i, finrank K (W i) = ∑ j ∈ Iic i.castSucc, a j} =
      Multiset.qMultinomial (Nat.card K) (univ.val.map a) := by
  rw [card_partialFlag_eq_prod_gaussianBinomial (fun i ↦ ∑ j ∈ Iic i, a j)
      (by rw [← ha, ← Fin.top_eq_last, Iic_top]),
    ← prod_gaussianBinomial_eq_qMultinomial, Fin.prod_univ_succ]
  have hzero : ∑ b with b ≤ (0 : Fin (k + 1)), a b = a 0 := by simp [filter_eq']
  rw [hzero, gaussianBinomial_self, one_mul]
  refine prod_congr rfl fun i _ ↦ ?_
  have hsucc : ∑ j ∈ Iic i.succ, a j = ∑ j ∈ Iic i.castSucc, a j + a i.succ := by
    have h : Iio i.succ = Iic i.castSucc := by ext; simp [Fin.le_castSucc_iff]
    rw [← sum_Iio_add_eq_sum_Iic, h]
  rw [filter_ge_eq_Iic, hsucc, gaussianBinomial_symm_add]

/-- **The number of partial flags of a given type**, with the q-factorials cleared: for a weak
composition `a` of `dim V` into `k + 1` parts, the number of chains `W₀ ≤ ⋯ ≤ Wₖ₋₁` of subspaces of
`V` with `dim Wᵢ = a₀ + ⋯ + aᵢ`, times `[a₀]_q! ⋯ [aₖ]_q!`, is `[dim V]_q!`. -/
theorem card_partialFlag_mul_prod_qFactorial {k : ℕ} (a : Fin (k + 1) → ℕ)
    (ha : ∑ j, a j = finrank K V) :
    Nat.card {W : Fin k → Submodule K V //
        Monotone W ∧ ∀ i, finrank K (W i) = ∑ j ∈ Iic i.castSucc, a j} *
        ∏ j, qFactorial (Nat.card K) (a j) =
      qFactorial (Nat.card K) (finrank K V) := by
  rw [card_partialFlag_eq_qMultinomial a ha, ← ha]
  simpa only [Multiset.map_map, Function.comp_def, prod_map_val, sum_map_val] using
    Multiset.qMultinomial_mul_prod_qFactorial (Nat.card K) (univ.val.map a)

/-- **The number of complete flags** of an `n`-dimensional space over a finite division ring with
`q` elements is the q-factorial `[n]_q! = 1 (1 + q) ⋯ (1 + q + ⋯ + q ^ (n - 1))`. -/
theorem card_flag_submodule :
    Nat.card (Flag (Submodule K V)) = qFactorial (Nat.card K) (finrank K V) := by
  set n := finrank K V with hn
  -- a complete flag is a chain `V₀ ≤ ⋯ ≤ Vₙ` with `dim Vᵢ = i`
  have e : Flag (Submodule K V) ≃ {W : Fin (n + 1) → Submodule K V //
      Monotone W ∧ ∀ i, finrank K (W i) = min i.castSucc.val n} :=
    (flagEquiv hn.symm).trans <| Equiv.subtypeEquivRight fun W ↦ by
      have hmin (i : Fin (n + 1)) : min i.castSucc.val n = i := by simp; omega
      simp only [hmin]
      exact ⟨fun h ↦ ⟨h.1.monotone, h.2⟩,
        fun h ↦ ⟨h.1.strictMono_of_injective fun i j hij ↦ Fin.ext <| by
          rw [← h.2 i, ← h.2 j, hij], h.2⟩⟩
  have hline (t m : ℕ) : gaussianBinomial t (m + 1) m = ∑ j ∈ range (m + 1), t ^ j := by
    simpa [gaussianBinomial_symm_add t m 1] using gaussianBinomial_add_succ_eq_sum t m 0
  rw [Nat.card_congr e, card_partialFlag_eq_prod_gaussianBinomial (fun i ↦ min i.val n)
    (by simp [hn]), Fin.prod_univ_castSucc, qFactorial_def,
    ← Fin.prod_univ_eq_prod_range (fun i ↦ ∑ j ∈ range (i + 1), Nat.card K ^ j)]
  have hlast : gaussianBinomial (Nat.card K) (min (Fin.last n).succ.val n)
      (min (Fin.last n).castSucc.val n) = 1 := by simp
  rw [hlast, mul_one]
  refine prod_congr rfl fun i _ ↦ ?_
  have h₁ : min i.castSucc.succ.val n = i + 1 := min_eq_left i.isLt
  have h₂ : min i.castSucc.castSucc.val n = i := min_eq_left i.isLt.le
  rw [h₁, h₂, hline]

end Finite

/-- **The number of bases adapted to a complete flag.** Over a division ring with `q` elements, a
complete flag of an `n`-dimensional space is the flag of `q ^ (n choose 2) * (q - 1) ^ n` bases.
Over an infinite division ring `Nat.card K = 0`, and both sides are `0` for `n ≠ 0`. -/
theorem card_basis_toFlag_eq [FiniteDimensional K V] {n : ℕ} (hn : finrank K V = n)
    (Φ : Flag (Submodule K V)) :
    Nat.card {b : Basis (Fin n) K V // b.toFlag = Φ} =
      Nat.card K ^ n.choose 2 * (Nat.card K - 1) ^ n := by
  set W := (flagEquiv hn Φ).val
  have hmono : Monotone W := (flagEquiv hn Φ).property.1.monotone
  have hdim : ∀ i, finrank K (W i) = i := (flagEquiv hn Φ).property.2
  -- an adapted basis is a choice of vectors `bᵢ` in `Wᵢ₊₁ \ Wᵢ`
  let f (b : {b : Basis (Fin n) K V // b.toFlag = Φ}) (i : Fin n) :
      ↥((W i.succ : Set V) \ W i.castSucc) :=
    ⟨b.val i, (b.val.toFlag_eq_iff hn Φ).1 b.property i⟩
  have hf : Function.Bijective f := by
    refine ⟨fun b c h ↦ Subtype.ext (Basis.eq_of_apply_eq fun i ↦ ?_), fun v ↦ ?_⟩
    · exact congrArg Subtype.val (congrFun h i)
    · obtain ⟨b, hb, hbW⟩ := Basis.exists_flag_eq hn hmono hdim fun i ↦ (v i).property
      refine ⟨⟨b, (b.toFlag_eq_iff hn Φ).2 ((b.flag_eq_iff hmono hdim).1 hbW)⟩, funext fun i ↦ ?_⟩
      exact Subtype.ext (congrFun hb i)
  have hcard (i : Fin n) : Nat.card ↥((W i.succ : Set V) \ W i.castSucc) =
      Nat.card K ^ i.val * (Nat.card K - 1) := by
    rw [Nat.card_coe_set_eq, ← coe_toAddSubgroup, ← coe_toAddSubgroup,
      AddSubgroup.ncard_coe_sdiff_coe (hmono i.castSucc_lt_succ.le)]
    -- a subspace and its additive subgroup have the same type of elements, by definition
    change Nat.card (W i.succ) - Nat.card (W i.castSucc) = _
    rw [Module.natCard_eq_pow_finrank (K := K) (V := W i.succ),
      Module.natCard_eq_pow_finrank (K := K) (V := W i.castSucc), hdim, hdim, Fin.val_succ,
      Fin.val_castSucc, pow_succ, Nat.mul_sub_one]
  rw [Nat.card_eq_of_bijective f hf, Nat.card_pi, prod_congr rfl fun i _ ↦ hcard i,
    prod_mul_distrib, prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i ↦ i) n, sum_range_id,
    Nat.choose_two_right, prod_const, card_univ, Fintype.card_fin]

end TauCeti
