/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Algebra.Order.BigOperators.HodgeAverage
public import TauCeti.NumberTheory.NumberField.CMType.Basic

/-!
# Unitary signature dimensions

Write `p τ` for the first entry of the signature at a complex embedding and
`p (star τ)` for the second. Each pair contributes their product to the complex
dimension of the associated unitary symmetric domain. Summing over a CM type
counts each pair once, independently of the choice of representatives.

For signatures of constant rank, this dimension is the total pairing with `2ρ`
of the Hodge cocharacter. The same value is attained by the Frobenius average
of the dominant inverse cocharacter when Frobenius permutes the factors.
Among families dominated by that average, equality characterizes the average
itself. This is the numerical dimension comparison used in the ordinary stratum
argument of Caraiani and Scholze, *On the generic part of the cohomology of
compact unitary Shimura varieties*, §§5.5 and 6.3.

The partition of the embeddings follows the type trace calculation in
`TauCeti.CMType.typeTrace_add_typeTrace_star`. The individual root pairings
use `TauCeti.twoRhoPairing_ite_lt`.
-/

public section

open scoped BigOperators

namespace TauCeti.CMType

variable {E : Type*} [CommRing E] [Finite (E →+* ℂ)] (Φ : CMType E) (p : (E →+* ℂ) → ℕ)

/-- The sum of the local dimensions for the signature `(p τ, p (star τ))`. -/
noncomputable def signatureDim : ℕ :=
  ∑ τ ∈ (Set.toFinite (Φ : Set (E →+* ℂ))).toFinset, p τ * p (star τ)

theorem signatureDim_def :
    Φ.signatureDim p = ∑ᶠ τ ∈ (Φ : Set (E →+* ℂ)), p τ * p (star τ) := by
  rw [signatureDim, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]

/-- Summing over all embeddings counts each local dimension twice. -/
theorem two_mul_signatureDim :
    2 * Φ.signatureDim p = ∑ᶠ τ, p τ * p (star τ) := by
  have hc : (star Φ).signatureDim p = Φ.signatureDim p := by
    rw [signatureDim_def, coe_star_eq_image, finsum_mem_image star_injective.injOn,
      signatureDim_def]
    exact finsum_mem_congr rfl fun τ _ ↦ by rw [star_star, mul_comm]
  rw [two_mul]
  nth_rw 2 [← hc]
  rw [signatureDim_def, signatureDim_def, coe_star,
    ← finsum_mem_union disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
    Set.union_compl_self, finsum_mem_univ]

/-- The dimension is independent of the CM type used to compute it. -/
theorem signatureDim_eq (Ψ : CMType E) : Φ.signatureDim p = Ψ.signatureDim p :=
  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    ((Φ.two_mul_signatureDim p).trans (Ψ.two_mul_signatureDim p).symm)

/-- Dimension zero means that the signature is definite at every embedding. -/
theorem signatureDim_eq_zero_iff :
    Φ.signatureDim p = 0 ↔ ∀ τ, p τ = 0 ∨ p (star τ) = 0 := by
  let := Fintype.ofFinite (E →+* ℂ)
  have h := Φ.two_mul_signatureDim p
  rw [finsum_eq_sum_of_fintype] at h
  simpa [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)] using
    (congrArg (· = 0) h).to_iff

/-- If only one member of a CM type can be indefinite, its contribution gives
the entire dimension, even when computed with a different CM type. -/
theorem signatureDim_eq_of_single (Ψ : CMType E) {τ : E →+* ℂ} (hτ : τ ∈ Ψ)
    (h : ∀ υ ∈ Ψ, υ ≠ τ → p υ = 0 ∨ p (star υ) = 0) :
    Φ.signatureDim p = p τ * p (star τ) := by
  rw [Φ.signatureDim_eq p Ψ, signatureDim_def, finsum_mem_def, finsum_eq_single _ τ,
    Set.indicator_of_mem hτ]
  intro υ hne
  by_cases hυ : υ ∈ Ψ
  · rw [Set.indicator_of_mem hυ, mul_eq_zero]
    exact h υ hυ hne
  · exact Set.indicator_of_notMem hυ _

/-- Every rank-one signature is definite. -/
theorem signatureDim_eq_zero_of_rank_one (hrank : ∀ τ, p τ + p (star τ) = 1) :
    Φ.signatureDim p = 0 := by
  refine (Φ.signatureDim_eq_zero_iff p).mpr fun τ ↦ ?_
  have := hrank τ
  omega

variable [Fintype Φ] {n : ℕ} (hrank : ∀ τ, p τ + p (star τ) = n)

/-- Compute the dimension as a finite sum indexed by the embeddings of the type. -/
theorem signatureDim_eq_sum : Φ.signatureDim p = ∑ τ : Φ, p τ * p (star τ.val) := by
  rw [signatureDim_def, ← finsum_eq_sum_of_fintype]
  exact (finsum_set_coe_eq_finsum_mem (s := (Φ : Set (E →+* ℂ)))
    (f := fun τ ↦ p τ * p (star τ))).symm

include hrank in
/-- The Hodge vector at `τ` has `p τ` leading ones and the remaining entries zero. -/
theorem sum_twoRhoPairing_hodge :
    ∑ τ : Φ, twoRhoPairing (fun i : Fin n ↦ if i.val < p τ then (1 : ℤ) else 0) =
      Φ.signatureDim p := by
  rw [signatureDim_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [twoRhoPairing_ite_lt, ← hrank τ.val, Nat.add_sub_cancel_left, nsmul_one]

variable {G : Type*} [Fintype G] [Nonempty G] (σ : G → Equiv.Perm Φ)

include hrank in
/-- The dominant inverse has `p (star τ)` leading zeros followed by `p τ` copies
of `-1`. Its average over permutations of the factors still pairs to the dimension. -/
theorem sum_twoRhoPairing_expect_dominantInv :
    ∑ τ : Φ, twoRhoPairing (fun i : Fin n ↦
      𝔼 g, if i.val < p (star (σ g τ).val) then (0 : ℚ) else -1) = Φ.signatureDim p := by
  rw [sum_twoRhoPairing_expect_perm σ
    (fun τ i ↦ if i.val < p (star τ.val) then (0 : ℚ) else -1),
    signatureDim_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have he (i : Fin n) : (if i.val < p (star τ.val) then (0 : ℚ) else -1) =
      (if i.val < p (star τ.val) then 1 else 0) + (-1) := by split <;> simp
  simp_rw [he]
  rw [twoRhoPairing_add_const, twoRhoPairing_ite_lt, ← hrank τ.val,
    Nat.add_sub_cancel, mul_comm, nsmul_one]

include hrank in
/-- The averaged Hodge bound gives the signature dimension as an upper bound
for the total Newton pairing. -/
theorem sum_twoRhoPairing_le_signatureDim {ν : Φ → Fin n → ℚ}
    (h : ∀ τ, Dominates (ν τ) (fun i ↦
      𝔼 g, if i.val < p (star (σ g τ).val) then (0 : ℚ) else -1)) :
    ∑ τ, twoRhoPairing (ν τ) ≤ Φ.signatureDim p := by
  rw [← Φ.sum_twoRhoPairing_expect_dominantInv p hrank σ]
  exact Finset.sum_le_sum fun τ _ ↦ (h τ).twoRhoPairing_le

include hrank in
/-- Under the averaged Hodge bound, the total pairing reaches the signature
dimension precisely at the bound. -/
theorem sum_twoRhoPairing_eq_signatureDim_iff {ν : Φ → Fin n → ℚ}
    (h : ∀ τ, Dominates (ν τ) (fun i ↦
      𝔼 g, if i.val < p (star (σ g τ).val) then (0 : ℚ) else -1)) :
    ∑ τ, twoRhoPairing (ν τ) = Φ.signatureDim p ↔
      ν = fun τ i ↦ 𝔼 g, if i.val < p (star (σ g τ).val) then (0 : ℚ) else -1 := by
  rw [← Φ.sum_twoRhoPairing_expect_dominantInv p hrank σ]
  exact sum_twoRhoPairing_eq_sum_twoRhoPairing_iff h

end TauCeti.CMType
