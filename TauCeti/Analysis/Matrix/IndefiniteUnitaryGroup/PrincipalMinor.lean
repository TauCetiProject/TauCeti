/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.CompactPart
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Principal minors of positive definite elements of an indefinite unitary group

Let `ε : ι → ℤˣ` be signs, `J = diagonal (fun i ↦ (ε i : ℂ))`, and let `z` be a positive definite
complex matrix with `zᴴ * J * z = J`. Then `z⁻¹ = J * z * J`, so `z` has determinant `1`, and by
Jacobi's identity its principal minors on complementary sets of indices are equal.

Let `a` be the block diagonal part of `z` for the signs. If the entries of an integer weight `μ` at
indices of different signs are at least `c` apart, then `|det a| ^ c ≤ |m_μ(z)| ^ 2`, where `m_μ`
is the product of principal minors of weight `μ` (`Matrix.principalMinorProd`). This is the source
of the decay of discrete series coefficients in Flensted-Jensen's integral formula: there
`m_{-(λ + ρ)}` is in the denominator, and `|det a|` grows away from the maximal compact subgroup.

The bound is proved one level `t` at a time. On the indices with `μ i < t ≤ μ i + c` all signs
agree, so `a` and `z` have the same principal minor there, and Fischer's inequality is applied to
`a` and to `z`.

## Main results

* `Matrix.PosDef.det_eq_one_of_conjTranspose_mul_diagonal_mul_eq`: `det z = 1`.
* `Matrix.PosDef.principalMinor_compl_of_conjTranspose_mul_diagonal_mul_eq`: complementary principal
  minors of `z` are equal.
* `Matrix.PosDef.norm_det_compactPart_pow_le`: `|det a| ^ c ≤ |m_μ(z)| ^ 2`.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Annals of Mathematics (2)
  111 (1980), 253–311, for the integral formula.
* Adapted from `src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean`, declarations
  `New.norm_principalMinor_blockDiagPart_le` and `New.norm_det_blockDiagPart_pow_le`, in
  <https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
  which descends from <https://github.com/lsernau/grh-lean> (Apache 2.0, Copyright 2026 Anthropic,
  PBC). There the weight is `λ + ρ` for a Harish-Chandra parameter `λ`.
-/

public section

open Finset
open scoped ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {z : Matrix ι ι ℂ}

/-- Conjugation by a diagonal sign matrix does not change the principal minors. -/
private theorem principalMinor_diagonal_mul_mul_diagonal (ε : ι → ℤˣ) (z : Matrix ι ι ℂ)
    (s : Finset ι) :
    (diagonal (fun i ↦ (ε i : ℂ)) * z * diagonal (fun i ↦ (ε i : ℂ))).principalMinor s =
      z.principalMinor s := by
  refine principalMinor_eq_of_diagonal_intertwining (d := fun i ↦ (ε i : ℂ)) s
    (fun i ↦ .of_ne_zero (by simp)) fun i j ↦ ?_
  have hj : (ε j : ℂ) * ε j = 1 := by rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
  rw [mul_diagonal, diagonal_mul, mul_assoc, hj, mul_one]

/-- A Hermitian `z` that preserves the form of signs `ε` has inverse `J z J`. -/
private theorem diagonal_mul_mul_diagonal_mul_self (hz : z.IsHermitian)
    (h : zᴴ * diagonal (fun i ↦ (ε i : ℂ)) * z = diagonal (fun i ↦ (ε i : ℂ))) :
    (diagonal (fun i ↦ (ε i : ℂ)) * z * diagonal (fun i ↦ (ε i : ℂ))) * z = 1 := by
  rw [hz.eq] at h
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc z, h]
  exact TauCeti.diagonal_intCast_units_mul_self ε

/-- A positive definite `z` that preserves the form of signs `ε` has determinant `1`. -/
theorem PosDef.det_eq_one_of_conjTranspose_mul_diagonal_mul_eq (hz : z.PosDef)
    (h : zᴴ * diagonal (fun i ↦ (ε i : ℂ)) * z = diagonal (fun i ↦ (ε i : ℂ))) : z.det = 1 := by
  have h1 := congrArg det (diagonal_mul_mul_diagonal_mul_self hz.isHermitian h)
  have h2 := principalMinor_diagonal_mul_mul_diagonal ε z univ
  rw [principalMinor_univ, principalMinor_univ] at h2
  rw [det_mul, h2, det_one] at h1
  rcases mul_self_eq_one_iff.1 h1 with h3 | h3
  · exact h3
  · exact absurd (h3 ▸ hz.det_pos) (by simp [Complex.lt_def])

/-- For a positive definite `z` that preserves the form of signs `ε`, complementary principal minors
are equal. -/
theorem PosDef.principalMinor_compl_of_conjTranspose_mul_diagonal_mul_eq (hz : z.PosDef)
    (h : zᴴ * diagonal (fun i ↦ (ε i : ℂ)) * z = diagonal (fun i ↦ (ε i : ℂ))) (s : Finset ι) :
    z.principalMinor sᶜ = z.principalMinor s := by
  have hinv := diagonal_mul_mul_diagonal_mul_self hz.isHermitian h
  have hJ := det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one z _
    (mul_eq_one_comm.1 hinv) (hz.det_eq_one_of_conjTranspose_mul_diagonal_mul_eq h)
    (Equiv.sumCompl (· ∈ s)) 1 1
  let e : ↥(sᶜ) ≃ {i // i ∉ s} := Equiv.subtypeEquivRight fun i ↦ by simp
  rw [← principalMinor_diagonal_mul_mul_diagonal ε z s, principalMinor_def, principalMinor_def]
  calc
    _ = (z.submatrix (Subtype.val : {i // i ∉ s} → ι) Subtype.val).det := by
      simpa [Matrix.submatrix_submatrix, Function.comp_def, e] using
        det_submatrix_equiv_self e (z.submatrix (Subtype.val : {i // i ∉ s} → ι) Subtype.val)
    _ = _ := by simpa [Function.comp_def] using hJ

/-- One level of the comparison of minors. If the indices with `μ i < t ≤ μ i + c` all have the same
sign, then the minor of the block diagonal part of `z` on `{t ≤ μ + c}` is at most the product of
its minor on `{t ≤ μ}` and the minors of `z` on `{t ≤ μ}` and `{t ≤ μ + c}`. -/
private theorem norm_principalMinor_compactPart_le (hz : z.PosDef)
    (h : zᴴ * diagonal (fun i ↦ (ε i : ℂ)) * z = diagonal (fun i ↦ (ε i : ℂ)))
    {μ : ι → ℤ} {c : ℕ} (hgap : ∀ i j, ε i ≠ ε j → (c : ℤ) ≤ |μ i - μ j|) (t : ℤ) :
    ‖(compactPart ε z).principalMinor {i | t ≤ c + μ i}‖ ≤
      ‖(compactPart ε z).principalMinor {i | t ≤ μ i}‖ *
        (‖z.principalMinor {i | t ≤ μ i}‖ * ‖z.principalMinor {i | t ≤ c + μ i}‖) := by
  let p : Finset ι := {i | t ≤ μ i}
  let q : Finset ι := {i | μ i < t ∧ t ≤ c + μ i}
  let r : Finset ι := {i | t ≤ c + μ i}
  have hr : r = p ∪ q := by ext i; simp only [r, p, q, mem_filter_univ, mem_union]; omega
  have hpq : Disjoint p q := by
    rw [disjoint_left]; intro i; simp only [p, q, mem_filter_univ]; omega
  have hprc : Disjoint p rᶜ := by
    rw [disjoint_left]; intro i; simp only [p, r, mem_compl, mem_filter_univ]; omega
  have hqc : qᶜ = p ∪ rᶜ := by
    ext i; simp only [p, q, r, mem_compl, mem_filter_univ, mem_union]; omega
  -- All signs agree on `q`, so there the block diagonal part is `z` itself.
  have hq : (compactPart ε z).principalMinor q = z.principalMinor q := by
    rw [principalMinor_def, principalMinor_def]
    congr 1
    ext i j
    have hi := i.property
    have hj := j.property
    simp only [q, mem_filter_univ] at hi hj
    have hij : ε i = ε j := by
      by_contra hne
      have := hgap i j hne
      rcases abs_cases (μ i - μ j) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    simp [compactPart_apply, hij]
  calc
    ‖(compactPart ε z).principalMinor r‖ ≤
        ‖(compactPart ε z).principalMinor p‖ * ‖(compactPart ε z).principalMinor q‖ :=
      hr ▸ (hz.posDef_compactPart ε).posSemidef.norm_principalMinor_union_le hpq
    _ = ‖(compactPart ε z).principalMinor p‖ * ‖z.principalMinor (p ∪ rᶜ)‖ := by
      rw [hq, ← hz.principalMinor_compl_of_conjTranspose_mul_diagonal_mul_eq h q, hqc]
    _ ≤ ‖(compactPart ε z).principalMinor p‖ *
        (‖z.principalMinor p‖ * ‖z.principalMinor rᶜ‖) := by
      gcongr
      exact hz.posSemidef.norm_principalMinor_union_le hprc
    _ = _ := by rw [hz.principalMinor_compl_of_conjTranspose_mul_diagonal_mul_eq h r]

/-- **The determinant of the block diagonal part is bounded by principal minors.** Let `z` be
positive definite and preserve the Hermitian form of signs `ε`, and let `μ` be an integer weight
whose entries at indices of different signs are at least `c` apart. Then
`|det a| ^ c ≤ |m_μ(z)| ^ 2`, where `a` is the block diagonal part of `z` and `m_μ` the product of
principal minors of weight `μ`. -/
theorem PosDef.norm_det_compactPart_pow_le (hz : z.PosDef)
    (h : zᴴ * diagonal (fun i ↦ (ε i : ℂ)) * z = diagonal (fun i ↦ (ε i : ℂ)))
    {μ : ι → ℤ} {c : ℕ} (hgap : ∀ i j, ε i ≠ ε j → (c : ℤ) ≤ |μ i - μ j|) :
    ‖(compactPart ε z).det‖ ^ c ≤ ‖z.principalMinorProd μ‖ ^ 2 := by
  let a := compactPart ε z
  have ha0 : a.det ≠ 0 := (hz.posDef_compactPart ε).det_pos.ne'
  have hz1 := hz.det_eq_one_of_conjTranspose_mul_diagonal_mul_eq h
  have hz0 : z.det ≠ 0 := by simp [hz1]
  let N : ℕ := (univ.sup fun i ↦ (μ i).natAbs) + c
  have hN (i : ι) : (μ i).natAbs + c ≤ N :=
    Nat.add_le_add_right (le_sup (f := fun i ↦ (μ i).natAbs) (mem_univ i)) c
  have hμ (i : ι) : (μ i).natAbs ≤ N := by have := hN i; omega
  have hv (i : ι) : ((c : ℤ) + μ i).natAbs ≤ N := by have := hN i; omega
  -- Multiply the comparison over all levels `t`.
  have key : ‖a.principalMinorProd fun i ↦ (c : ℤ) + μ i‖ ≤
      ‖a.principalMinorProd μ‖ *
        (‖z.principalMinorProd μ‖ * ‖z.principalMinorProd fun i ↦ (c : ℤ) + μ i‖) := by
    rw [principalMinorProd_eq_prod_Ioc ha0 hv, principalMinorProd_eq_prod_Ioc ha0 hμ,
      principalMinorProd_eq_prod_Ioc hz0 hμ, principalMinorProd_eq_prod_Ioc hz0 hv]
    simp only [hz1, ite_self, div_one, norm_prod, norm_div, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun t _ ↦ by positivity) fun t _ ↦ ?_
    rw [div_mul_eq_mul_div]
    gcongr
    exact norm_principalMinor_compactPart_le hz h hgap t
  -- Shifting the weight by `c` multiplies the product by `det ^ c`.
  rw [principalMinorProd_const_add ha0, principalMinorProd_const_add hz0, hz1,
    zpow_natCast, zpow_natCast, one_pow, one_mul, norm_mul, norm_pow, mul_comm, ← sq] at key
  refine le_of_mul_le_mul_left key (norm_pos_iff.2 ?_)
  exact (hz.posDef_compactPart ε).isStrictlyAccretive.principalMinorProd_ne_zero μ

end Matrix
