/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.PosDef.Sylvester

/-!
# Principal minors of elements of an indefinite unitary group

Let `ε : ι → ℤˣ` be signs and `J = diagonal ε`. If `gᴴ * J * g = J`, then `g⁻¹ = J * gᴴ * J`, so the
products of principal minors of `g⁻¹` are the conjugates of those of `g`.

Now let `J = diagonal (fun i ↦ (ε i : 𝕜))` for `𝕜 = ℝ` or `ℂ`, and let `z` be a positive definite
matrix over `𝕜` with `zᴴ * J * z = J`. Then `z⁻¹ = J * z * J`, so `z` has determinant `1`, and by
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

* `Matrix.principalMinorProd_inv_of_conjTranspose_mul_diagonal_mul_eq`: `m_w(g⁻¹)` is the conjugate
  of `m_w(g)` when `g` preserves the form of signs `ε`.
* `Matrix.PosDef.principalMinor_compl_of_conjTranspose_mul_diagonal_mul_eq`: complementary principal
  minors of `z` are equal.
* `Matrix.PosDef.norm_det_compactPart_pow_le`: `|det a| ^ c ≤ |m_μ(z)| ^ 2`.
* `Matrix.PosDef.norm_det_compactPart_pow_le_of_mem_unitaryGroup`: `|det a| ^ c ≤ |m_μ(uᴴ z u)| ^ 2`
  for every block diagonal unitary matrix `u`.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Annals of Mathematics (2)
  111 (1980), 253–311, for the integral formula.
* Adapted from `src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean`, declarations
  `New.norm_principalMinor_blockDiagPart_le`, `New.norm_det_blockDiagPart_pow_le` and, for the
  bound uniform over conjugates, `New.norm_dsCoeff_sq_mul_det_pow_le_one`, in
  <https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
  which descends from <https://github.com/lsernau/grh-lean> (Apache 2.0, Copyright 2026 Anthropic,
  PBC). There the weight is `λ + ρ` for a Harish-Chandra parameter `λ`.
* `Matrix.principalMinorProd_inv_of_conjTranspose_mul_diagonal_mul_eq` is adapted from
  `New.weightMinors_unitary_inv` in `src/Lib/DiscreteSeries/FlenstedJensen/PsiKTypes.lean` of the
  same repository at the same commit, stated there over `ℂ`.
-/

public section

open Finset
open scoped ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
  {𝕜 : Type*} [RCLike 𝕜] {z : Matrix ι ι 𝕜}

/-- If `g` preserves the form of signs `ε`, then the product of principal minors of weight `w` of
`g⁻¹` is the conjugate of that of `g`. -/
theorem principalMinorProd_inv_of_conjTranspose_mul_diagonal_mul_eq {K : Type*} [Field K]
    [StarRing K] {g : Matrix ι ι K}
    (h : gᴴ * diagonal (fun i ↦ (ε i : K)) * g = diagonal (fun i ↦ (ε i : K))) (w : ι → ℤ) :
    g⁻¹.principalMinorProd w = star (g.principalMinorProd w) := by
  rw [inv_eq_left_inv (diagonal_mul_conjTranspose_mul_diagonal_mul_self ε h),
    ← principalMinorProd_conjTranspose, principalMinorProd_def, principalMinorProd_def]
  simp only [← principalMinor_univ, principalMinor_diagonal_mul_mul_diagonal]

/-- A positive definite `z` that preserves the form of signs `ε` has determinant `1`. -/
private theorem det_eq_one (hz : z.PosDef)
    (h : zᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * z = diagonal (fun i ↦ (ε i : 𝕜))) : z.det = 1 :=
  det_eq_one_of_mem_unitaryGroupOf_of_posDef (g := hz.isUnit.unit)
    (IsUnit.of_mul_eq_one _ (TauCeti.diagonal_intCast_units_mul_self ε))
    (mem_unitaryGroupOf_iff.2 h) hz

/-- For a positive definite `z` that preserves the form of signs `ε`, complementary principal minors
are equal. -/
theorem PosDef.principalMinor_compl_of_conjTranspose_mul_diagonal_mul_eq (hz : z.PosDef)
    (h : zᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * z = diagonal (fun i ↦ (ε i : 𝕜))) (s : Finset ι) :
    z.principalMinor sᶜ = z.principalMinor s := by
  have hinv := diagonal_mul_conjTranspose_mul_diagonal_mul_self ε h
  rw [hz.isHermitian.eq] at hinv
  have hJ := det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one z _
    (mul_eq_one_comm.1 hinv) (det_eq_one hz h)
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
    (h : zᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * z = diagonal (fun i ↦ (ε i : 𝕜)))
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
    (h : zᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * z = diagonal (fun i ↦ (ε i : 𝕜)))
    {μ : ι → ℤ} {c : ℕ} (hgap : ∀ i j, ε i ≠ ε j → (c : ℤ) ≤ |μ i - μ j|) :
    ‖(compactPart ε z).det‖ ^ c ≤ ‖z.principalMinorProd μ‖ ^ 2 := by
  let a := compactPart ε z
  have ha0 : a.det ≠ 0 := (hz.posDef_compactPart ε).det_pos.ne'
  have hz1 := det_eq_one hz h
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
  have key' : ‖a.principalMinorProd μ‖ * ‖a.det‖ ^ c ≤
      ‖a.principalMinorProd μ‖ * ‖z.principalMinorProd μ‖ ^ 2 := by
    simpa [principalMinorProd_const_add ha0, principalMinorProd_const_add hz0, hz1, sq,
      mul_comm (‖a.det‖ ^ c)] using key
  refine le_of_mul_le_mul_left key' (norm_pos_iff.2 ?_)
  -- `a` is positive definite, so its principal minors are nonzero.
  have ha := hz.posDef_compactPart ε
  have hminor := (posDef_iff_forall_principalMinor_pos ha.isHermitian).1 ha
  rw [principalMinorProd_eq_prod_Ioc ha0 hμ]
  refine prod_ne_zero_iff.2 fun t _ ↦ div_ne_zero (hminor _).ne' ?_
  split_ifs
  exacts [ha0, one_ne_zero]

/-- **The bound on principal minors is uniform over conjugates.** Let `z` be positive definite and
preserve the Hermitian form of signs `ε`, let `μ` be an integer weight whose entries at indices of
different signs are at least `c` apart, and let `u` be a block diagonal unitary matrix. Then
`|det a| ^ c ≤ |m_μ(uᴴ z u)| ^ 2`, where `a` is the block diagonal part of `z`: conjugation by `u`
preserves the hypotheses on `z` and does not change `|det a|`. -/
theorem PosDef.norm_det_compactPart_pow_le_of_mem_unitaryGroup (hz : z.PosDef)
    (h : zᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * z = diagonal (fun i ↦ (ε i : 𝕜)))
    {μ : ι → ℤ} {c : ℕ} (hgap : ∀ i j, ε i ≠ ε j → (c : ℤ) ≤ |μ i - μ j|)
    {u : Matrix ι ι 𝕜} (hu : u ∈ unitaryGroup ι 𝕜) (hu_diag : compactPart ε u = u) :
    ‖(compactPart ε z).det‖ ^ c ≤ ‖(uᴴ * z * u).principalMinorProd μ‖ ^ 2 := by
  let J : Matrix ι ι 𝕜 := diagonal fun i ↦ (ε i : 𝕜)
  have h_uu : uᴴ * u = 1 := mem_unitaryGroup_iff'.1 hu
  have h_uu' : u * uᴴ = 1 := mem_unitaryGroup_iff.1 hu
  -- a block diagonal matrix commutes with the signs
  have h_comm : u * J = J * u :=
    (TauCeti.commute_diagonal_of_apply_eq_zero fun i j hij ↦ by
      rw [← hu_diag, compactPart_apply, ite_eq_right fun h ↦ hij (by rw [h])]).eq.symm
  have h_form : (uᴴ * z * u)ᴴ * J * (uᴴ * z * u) = J := by
    calc (uᴴ * z * u)ᴴ * J * (uᴴ * z * u)
        = uᴴ * zᴴ * (u * J) * uᴴ * z * u := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = uᴴ * (zᴴ * J * (u * uᴴ) * z) * u := by rw [h_comm]; simp only [Matrix.mul_assoc]
      _ = J := by
          rw [h_uu', Matrix.mul_one, h, Matrix.mul_assoc, ← h_comm, ← Matrix.mul_assoc, h_uu,
            Matrix.one_mul]
  have h_pos : (uᴴ * z * u).PosDef :=
    hz.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ h_uu'))
  have hu_diag' : compactPart ε uᴴ = uᴴ := by rw [← conjTranspose_compactPart, hu_diag]
  have h_det : ‖(compactPart ε (uᴴ * z * u)).det‖ = ‖(compactPart ε z).det‖ := by
    rw [compactPart_mul_of_compactPart_eq_right hu_diag,
      compactPart_mul_of_compactPart_eq_left hu_diag', det_mul_right_comm, h_uu, Matrix.one_mul]
  exact h_det ▸ h_pos.norm_det_compactPart_pow_le h_form hgap

end Matrix
