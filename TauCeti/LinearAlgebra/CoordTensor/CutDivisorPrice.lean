/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.LocalPrice
public import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.DivisorPrice

/-!
# Divisor prices across a cut

Let `v` be an absolute value on a field `K`, `X` a set of sites, `A ⊆ X` and `g` a real number.
The *divisor price across `A`*, `TauCeti.cutDivisorPrice v A g`, gives a tensor `T` on a finite
set `S` of sites the value of `Matrix.divisorPrice` at its flattening across the sites of `S` lying
in `A`. For a nonarchimedean `v` this is the soft maximum `soft_g(log₂ v(d₁), log₂ v(d₂), …)` over
the elementary divisors `dᵢ` of the flattening over the valuation ring of `v`; for any other `v` it
is `-∞` on every tensor, by convention (`Matrix.divisorPrice_of_not_isNonarchimedean`). For a
nonarchimedean `v` and `g ≥ 0` it is a local price for `v` at the cut width `TauCeti.cutWidth A g`
(`TauCeti.isLocalPrice_cutDivisorPrice`), and it lies below the cut price `TauCeti.cutPrice A g`,
`g · log₂` of the flattening rank, on tensors with entries of absolute value at most `1`
(`TauCeti.cutDivisorPrice_le_cutPrice`). These are the samples of the cut prices at the finite
places of a number field (`TauCeti.isSample_cutDivisorPrice`).

The laws of a local price are those of `Matrix.divisorPrice`, read on flattenings:

* the flattening of a Kronecker product is the Kronecker product of the flattenings, up to
  reindexing the rows and the columns, and `divisorPrice` is additive under `⊗ₖ`;
* scaling a tensor by `c` scales its flattening, which adds `log₂ v(c)`;
* the flattening of an integral restriction `(⊗_p B_p) · T` is `B * T.flattening * C` with `B` and
  `C` integral, and `divisorPrice` does not increase under such products;
* padding reindexes the flattening;
* when `S` meets both `A` and its complement, the members of a block family on `S` have pairwise
  disjoint nonzero rows and pairwise disjoint nonzero columns in the flattening, so the value of
  their sum is the soft maximum at width `g` of their values; when `S` lies on one side of the cut,
  every flattening is a single row or a single column, whose value is its largest entry, so the
  divisor price is the entry size and the law is the maximum.

The bound by the cut price is `Matrix.divisorPrice_le_mul_logb_rank`.

## Main definitions

* `TauCeti.cutDivisorPrice`: the divisor price across a set of sites.

## Main results

* `TauCeti.cutDivisorPrice_of_coeff_eq_zero`, `TauCeti.cutDivisorPrice_zero`: the value `-∞` at
  zero tensors.
* `TauCeti.cutDivisorPrice_eq_bot_iff`, `TauCeti.cutDivisorPrice_mul`,
  `TauCeti.cutDivisorPrice_smul`, `TauCeti.cutDivisorPrice_le_of_isIntegralRestriction`,
  `TauCeti.cutDivisorPrice_pad`: the laws of a flexible price.
* `TauCeti.cutDivisorPrice_of_forall`: on a set of sites on one side of the cut, the divisor price
  is the entry size.
* `TauCeti.cutDivisorPrice_sum_of_isBlockFamily`: the direct-sum law at the cut width.
* `TauCeti.isLocalPrice_cutDivisorPrice`: for a nonarchimedean absolute value and `g ≥ 0`, the
  divisor price across `A` is a local price at the cut width.
* `TauCeti.cutDivisorPrice_le_cutPrice`: on tensors with entries of absolute value at most `1`, the
  divisor price is at most the cut price.

## References

* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, in the
  repository [openai/math](https://github.com/openai/math); not peer reviewed. The paragraph
  before Theorem A.1, p. 6, gives the value of a matrix through its elementary divisors. That
  paper uses natural logarithms.
-/

public section

namespace TauCeti

open CoordTensor Finset Matrix
open scoped Kronecker

variable {K X : Type*} [Field K] [DecidableEq X] {v : AbsoluteValue K ℝ} {A : Set X} {g : ℝ}
  {S : Finset X}

/-- The divisor price across `A ⊆ X` with value `g`: for a nonarchimedean absolute value `v`, the
soft maximum `soft_g` of `log₂ v(dᵢ)` over the elementary divisors `dᵢ`, over the valuation ring of
`v`, of the flattening of a tensor across the sites lying in `A` (`Matrix.divisorPrice`), and `-∞`
at zero tensors. For an absolute value that is not nonarchimedean the value is `-∞` on every tensor,
by convention (`Matrix.divisorPrice_of_not_isNonarchimedean`). -/
noncomputable def cutDivisorPrice (v : AbsoluteValue K ℝ) (A : Set X) (g : ℝ) (S : Finset X)
    (T : CoordTensor K S) : WithBot ℝ := by
  classical exact divisorPrice v g (T.flattening (univ.filter fun s : S => (s : X) ∈ A))

open scoped Classical in
/-- The divisor price across `A` is the value of `Matrix.divisorPrice` at the flattening across the
sites lying in `A`. -/
theorem cutDivisorPrice_def (T : CoordTensor K S) :
    cutDivisorPrice v A g S T =
      divisorPrice v g (T.flattening (univ.filter fun s : S => (s : X) ∈ A)) :=
  (rfl)

/-- For a nonarchimedean absolute value, the divisor price across a cut is `-∞` exactly at zero
tensors. -/
@[simp]
theorem cutDivisorPrice_eq_bot_iff (hv : IsNonarchimedean v) {T : CoordTensor K S} :
    cutDivisorPrice v A g S T = ⊥ ↔ T.coeff = 0 := by
  classical
  rw [cutDivisorPrice_def, divisorPrice_eq_bot_iff hv, flattening_eq_zero_iff]

/-- The divisor price across a cut of a zero tensor is `-∞`. -/
theorem cutDivisorPrice_of_coeff_eq_zero {T : CoordTensor K S} (hT : T.coeff = 0) :
    cutDivisorPrice v A g S T = ⊥ := by
  classical
  rw [cutDivisorPrice_def, flattening_eq_zero_iff.2 hT, divisorPrice_zero]

/-- The divisor price across a cut of the tensor `0` is `-∞`. -/
@[simp]
theorem cutDivisorPrice_zero : cutDivisorPrice v A g S (0 : CoordTensor K S) = ⊥ :=
  cutDivisorPrice_of_coeff_eq_zero (funext coeff_zero)

/-- **The divisor price across a cut is additive under `⊗`**: the flattening of a Kronecker product
is the Kronecker product of the flattenings, up to reindexing. -/
@[simp]
theorem cutDivisorPrice_mul (T U : CoordTensor K S) :
    cutDivisorPrice v A g S (T * U) = cutDivisorPrice v A g S T + cutDivisorPrice v A g S U := by
  classical
  obtain ⟨e, f, h⟩ := exists_flattening_mul_eq_submatrix (univ.filter fun s : S => (s : X) ∈ A) T U
  rw [cutDivisorPrice_def, cutDivisorPrice_def, cutDivisorPrice_def, h, divisorPrice_submatrix,
    divisorPrice_kronecker]

/-- Multiplying every coordinate by `c` adds `log₂ v(c)` to the divisor price across a cut. -/
@[simp]
theorem cutDivisorPrice_smul (T : CoordTensor K S) (c : K) :
    cutDivisorPrice v A g S ⟨T.dim, c • T.coeff⟩ = v.logTwo c + cutDivisorPrice v A g S T := by
  classical
  rw [cutDivisorPrice_def, cutDivisorPrice_def, flattening_smul, divisorPrice_smul]

/-- The flattening of an integral restriction `U` of `T` is `B * T.flattening * C` with `B` and `C`
integral, so the divisor price across a cut does not increase under integral restriction. -/
theorem cutDivisorPrice_le_of_isIntegralRestriction {U T : CoordTensor K S}
    (h : U.IsIntegralRestriction v T) :
    cutDivisorPrice v A g S U ≤ cutDivisorPrice v A g S T := by
  classical
  obtain ⟨B, hB, hU⟩ := isIntegralRestriction_iff.1 h
  rw [cutDivisorPrice_def, cutDivisorPrice_def, flattening_eq_kroneckerPi_mul_mul_transpose _ hU]
  -- The entries of a Kronecker product of integral matrices are products of integral entries.
  refine divisorPrice_mul_mul_le _ (fun i j => ?_) fun i j => ?_ <;>
    simp only [transpose_apply, kroneckerPi_apply, map_prod] <;>
    exact prod_le_one₀ (fun _ _ => v.nonneg _) fun p _ => hB _ _ _

/-- Padding with sites of dimension `1` does not change the divisor price across a cut. -/
@[simp]
theorem cutDivisorPrice_pad {S' : Finset X} (h : S ⊆ S') (T : CoordTensor K S) :
    cutDivisorPrice v A g S' (pad h T) = cutDivisorPrice v A g S T := by
  classical
  rw [cutDivisorPrice_def, cutDivisorPrice_def,
    flattening_pad h T (C := univ.filter fun s : S => (s : X) ∈ A)
      (C' := univ.filter fun s : S' => (s : X) ∈ A) fun s => by simp,
    divisorPrice_submatrix]

/-- On a set of sites lying in `A` or in its complement, the flattening is a single column or a
single row, and for a nonarchimedean absolute value the divisor price across `A` is the entry
size. -/
theorem cutDivisorPrice_of_forall (hv : IsNonarchimedean v)
    (h : (∀ s ∈ S, s ∈ A) ∨ ∀ s ∈ S, s ∉ A) (T : CoordTensor K S) :
    cutDivisorPrice v A g S T = T.entrySize v := by
  classical
  let C : Finset S := univ.filter fun s : S => (s : X) ∈ A
  have hle : T.flatRank C ≤ 1 := flatRank_filter_le_one_of_forall h T
  rw [flatRank_def] at hle
  -- The entries of the flattening are the coordinates, read through a bijection of the indices.
  let e := (Equiv.piEquivPiSubtypeProd (· ∈ C) fun p => Fin (T.dim p)).symm
  rw [cutDivisorPrice_def, divisorPrice_of_rank_le_one hv hle, entrySize_eq_sup_logTwo,
    ← map_univ_equiv e, sup_map]
  exact sup_congr rfl fun p _ => by simp [e, flattening_apply]

/-- **The direct-sum law of divisor prices across a cut.** For a block family on a nonempty finite
set `S` of sites, the divisor price across `A` of the sum is the soft maximum, at the cut width of
`S`, of the divisor prices of the members. (For an absolute value that is not nonarchimedean all
these values are `⊥`.) -/
theorem cutDivisorPrice_sum_of_isBlockFamily (hS : S.Nonempty) {d : S → ℕ} {κ : Type*}
    [Fintype κ] {f : κ → (∀ s, Fin (d s)) → K} (hf : IsBlockFamily f) :
    cutDivisorPrice v A g S ⟨d, ∑ i, f i⟩ =
      softMax (cutWidth A g S) fun i => cutDivisorPrice v A g S ⟨d, f i⟩ := by
  classical
  have : Nonempty S := hS.to_subtype
  by_cases hv : ¬ IsNonarchimedean v
  · simp only [cutDivisorPrice_def, divisorPrice_of_not_isNonarchimedean hv]
    exact (softMax_eq_bot_iff.2 fun _ => rfl).symm
  rw [not_not] at hv
  by_cases hcut : (∃ a ∈ S, a ∈ A) ∧ ∃ b ∈ S, b ∉ A
  · -- `S` meets both sides of the cut: the flattenings have disjoint rows and disjoint columns.
    obtain ⟨⟨a, ha, haA⟩, ⟨b, hb, hbA⟩⟩ := hcut
    rw [cutWidth_of_mem_of_notMem ha haA hb hbA]
    simp only [cutDivisorPrice_def]
    rw [flattening_mk_sum]
    exact divisorPrice_sum_of_pairwise_disjoint _
      (IsBlockFamily.pairwise_disjoint_support_row_flattening hf (a := ⟨a, ha⟩)
        (by simpa using haA))
      (IsBlockFamily.pairwise_disjoint_support_col_flattening hf (b := ⟨b, hb⟩)
        (by simpa using hbA))
  · -- `S` lies on one side of the cut: the divisor price is the entry size.
    have hside : (∀ s ∈ S, s ∈ A) ∨ ∀ s ∈ S, s ∉ A :=
      (not_and_or.1 hcut).symm.imp (fun h => by simpa using h) fun h => by simpa using h
    simp only [cutWidth_of_forall hside, softMax_zero, cutDivisorPrice_of_forall hv hside]
    exact hf.entrySize_sum_eq_sup v

/-- **Divisor prices across a cut are local prices.** For a nonarchimedean absolute value `v`,
`A ⊆ X` and `g ≥ 0`, the divisor price across `A` with value `g` is a local price for `v` at the cut
width. -/
theorem isLocalPrice_cutDivisorPrice (hv : IsNonarchimedean v) (A : Set X) (hg : 0 ≤ g) :
    IsLocalPrice v (cutWidth A g) (cutDivisorPrice v A g) where
  nonarchimedean := hv
  eq_bot_iff _ _ := cutDivisorPrice_eq_bot_iff hv
  map_mul _ := cutDivisorPrice_mul
  map_smul _ T c hc := by rw [cutDivisorPrice_smul, AbsoluteValue.logTwo_of_ne_zero hc]
  mono _ _ _ h := cutDivisorPrice_le_of_isIntegralRestriction h
  map_pad h T := cutDivisorPrice_pad h T
  width_nonneg _ _ := cutWidth_nonneg hg
  width_singleton := cutWidth_singleton
  map_sum _ hS _ _ _ hf := cutDivisorPrice_sum_of_isBlockFamily hS hf

/-- **Comparison with the cut price.** For `g ≥ 0`, the divisor price across `A` of a tensor with
entries of absolute value at most `1` is at most its cut price `g · log₂` of the flattening rank:
its elementary divisors have absolute value at most `1`, and there are as many nonzero ones as the
rank. -/
theorem cutDivisorPrice_le_cutPrice (hg : 0 ≤ g) {T : CoordTensor K S}
    (hT : ∀ x, v (T.coeff x) ≤ 1) : cutDivisorPrice v A g S T ≤ cutPrice A g S T := by
  classical
  by_cases h0 : T.coeff = 0
  · rw [cutDivisorPrice_of_coeff_eq_zero h0]
    exact bot_le
  rw [cutPrice_of_coeff_ne_zero h0, cutDivisorPrice_def, flatRank_def]
  exact divisorPrice_le_mul_logb_rank hg fun _ _ => by rw [flattening_apply]; exact hT _

end TauCeti
