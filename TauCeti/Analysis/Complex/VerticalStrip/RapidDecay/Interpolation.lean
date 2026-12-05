/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CanonicalProduct.RankBound
public import TauCeti.Analysis.Complex.FiniteOrder
public import TauCeti.Analysis.Complex.VerticalStrip.RapidDecay.Basic
public import TauCeti.Analysis.Normed.Module.AffineSpectralLattice
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Complex.CanonicalProduct.AffineLattice
import TauCeti.Analysis.Complex.CanonicalProduct.FiniteRank
import TauCeti.Analysis.MvPolynomial.L1Norm

/-!
# Interpolation of polynomial zero fibres with rapid vertical decay

Composing an entire function `ψ` of finite order with a polynomial `q` gives a bound
`exp (C * (1 + ‖z‖) ^ D)`, so multiplying by the damping factor `exp (∑ i, z i ^ (2 * m))` of
`TauCeti.hasRapidVerticalDecay_mul_cexp_sum_pow`, with `m` odd and `D < 2 * m`, makes
`ψ (q z) * exp (∑ i, z i ^ (2 * m))` an entire, rapidly vertically decreasing function whose
zero set is exactly `q⁻¹ (ψ⁻¹ 0)`. Applied to a canonical product, this realizes `q⁻¹ Λ` as
such a zero set for every set `Λ ⊆ ℂ` of finite rank. The same damping applied to the order-`2`
lattice interpolants of `LinearIndependent.exists_affine_lattice_interpolation` gives rapidly
vertically decreasing entire functions vanishing on an affine lattice
`TauCeti.affineSpectralLattice a b`, with complex-linearly independent generators, outside a finite
set `A` and nowhere on `A`.

## Main results

* `TauCeti.exists_differentiable_hasRapidVerticalDecay_eq_zero_iff`: for `ψ` entire of finite
  order and a polynomial `q`, some entire rapidly vertically decreasing `ν` vanishes exactly
  where `ψ (q z) = 0`.
* `Set.HasRankBound.exists_differentiable_hasRapidVerticalDecay_eq_zero_iff`: the same for
  the zero set `q⁻¹ Λ` with `Λ` of finite rank.
* `LinearIndependent.exists_hasRapidVerticalDecay_affine_lattice_interpolation`: for a finite
  set `A`, some entire rapidly vertically decreasing `ν` vanishes on an affine lattice outside `A`
  and nowhere on `A`.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.1, Proposition 2.4
  Corollaries 2.5 and 2.6, and Remark 2.7.
-/

public section

open Complex MvPolynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **Interpolation of a polynomial zero fibre**, for `ψ` with an explicit growth bound: if `ψ` is
entire with `‖ψ w‖ ≤ exp (C * (1 + ‖w‖) ^ d)` and `q` is a polynomial, some entire function
decaying rapidly on vertical strips vanishes exactly where `ψ (q z) = 0`. -/
theorem exists_differentiable_hasRapidVerticalDecay_eq_zero_iff_of_norm_le {ψ : ℂ → ℂ}
    (hψ : Differentiable ℂ ψ) {C : ℝ} {d : ℕ}
    (hbound : ∀ w, ‖ψ w‖ ≤ Real.exp (C * (1 + ‖w‖) ^ d)) (q : MvPolynomial ι ℂ) :
    ∃ ν : (ι → ℂ) → ℂ, Differentiable ℂ ν ∧ HasRapidVerticalDecay ν ∧
      ∀ z, ν z = 0 ↔ ψ (eval z q) = 0 := by
  set e := q.totalDegree
  set L := q.l1Norm
  -- The polynomial grows at most like `(1 + ‖z‖) ^ e`.
  have hq : ∀ z : ι → ℂ, 1 + ‖eval z q‖ ≤ (1 + L) * (1 + ‖z‖) ^ e := by
    intro z
    have hpow : 1 ≤ (1 + ‖z‖) ^ e := one_le_pow₀ (by linarith [norm_nonneg z])
    nlinarith [norm_eval_le_l1Norm_mul_one_add_norm_pow q z, l1Norm_nonneg q]
  -- Hence `ψ ∘ q` satisfies a bound of the same shape, with exponent `d * e`.
  have hcomp : ∀ z : ι → ℂ,
      ‖ψ (eval z q)‖ ≤ Real.exp (max C 0 * (1 + L) ^ d * (1 + ‖z‖) ^ (d * e)) := by
    intro z
    calc
      ‖ψ (eval z q)‖ ≤ Real.exp (C * (1 + ‖eval z q‖) ^ d) := hbound _
      _ ≤ Real.exp (max C 0 * (1 + ‖eval z q‖) ^ d) := by gcongr; exact le_max_left C 0
      _ ≤ Real.exp (max C 0 * ((1 + L) * (1 + ‖z‖) ^ e) ^ d) := by
        gcongr
        exact hq z
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm e d, mul_assoc]
  refine ⟨fun z ↦ ψ (eval z q) * cexp (∑ i, z i ^ (2 * (2 * (d * e) + 1))), ?_,
    hasRapidVerticalDecay_mul_cexp_sum_pow (odd_two_mul_add_one _) (by omega) hcomp,
    fun z ↦ by simp [exp_ne_zero]⟩
  have hq' : Differentiable ℂ fun z : ι → ℂ ↦ eval z q :=
    differentiableOn_univ.mp (AnalyticOnNhd.eval_mvPolynomial q).differentiableOn
  exact (hψ.comp hq').mul (by fun_prop)

/-- **Interpolation of a polynomial zero fibre.** If `ψ` is entire of finite order and `q` is a
polynomial on `ι → ℂ`, some entire function decaying rapidly on vertical strips vanishes exactly
on `q⁻¹ (ψ⁻¹ 0)`. -/
theorem exists_differentiable_hasRapidVerticalDecay_eq_zero_iff {ψ : ℂ → ℂ}
    (hψ : Differentiable ℂ ψ) (horder : IsFiniteOrder ψ) (q : MvPolynomial ι ℂ) :
    ∃ ν : (ι → ℂ) → ℂ, Differentiable ℂ ν ∧ HasRapidVerticalDecay ν ∧
      ∀ z, ν z = 0 ↔ ψ (eval z q) = 0 :=
  let ⟨_, _, _, hbound⟩ := horder.exists_norm_le_exp_mul_one_add_norm_pow hψ.continuous
  exists_differentiable_hasRapidVerticalDecay_eq_zero_iff_of_norm_le hψ hbound q

/-- **Interpolation of the pullback of a set of finite rank.** If `Λ ⊆ ℂ` has a rank bound and `q`
is a polynomial on `ι → ℂ`, some entire function decaying rapidly on vertical strips vanishes
exactly on `q⁻¹ Λ`. It is obtained from the canonical product of `Λ`. -/
theorem _root_.Set.HasRankBound.exists_differentiable_hasRapidVerticalDecay_eq_zero_iff
    {Λ : Set ℂ} {p : ℕ} (h : Λ.HasRankBound p) (q : MvPolynomial ι ℂ) :
    ∃ ν : (ι → ℂ) → ℂ, Differentiable ℂ ν ∧ HasRapidVerticalDecay ν ∧
      ∀ z, ν z = 0 ↔ eval z q ∈ Λ := by
  obtain ⟨ν, hν, hdecay, hzero⟩ :=
    exists_differentiable_hasRapidVerticalDecay_eq_zero_iff_of_norm_le
      h.differentiable_canonicalProduct h.norm_canonicalProduct_le_exp q
  exact ⟨ν, hν, hdecay, fun z ↦ (hzero z).trans h.canonicalProduct_eq_zero_iff⟩

end TauCeti

open TauCeti

/-- **Interpolation on an affine lattice with rapid vertical decay.** For a finite
complex-linearly independent family `b` in `ι → ℂ`, a base point `a` and a finite set `A`, some
entire function decaying rapidly on vertical strips vanishes at every point of the affine lattice
`affineSpectralLattice a b` outside `A` and at no point of `A`. The points of `A` need not lie on
the lattice. -/
theorem LinearIndependent.exists_hasRapidVerticalDecay_affine_lattice_interpolation
    {ι κ : Type*} [Fintype ι] [Fintype κ] {b : κ → ι → ℂ} (hb : LinearIndependent ℂ b)
    (a : ι → ℂ) (A : Finset (ι → ℂ)) :
    ∃ ν : (ι → ℂ) → ℂ, Differentiable ℂ ν ∧ HasRapidVerticalDecay ν ∧
      (∀ x ∈ affineSpectralLattice a b, x ∉ A → ν x = 0) ∧ ∀ z ∈ A, ν z ≠ 0 := by
  obtain ⟨ν, hν, ⟨C, -, hC⟩, hzero, hA⟩ := hb.exists_affine_lattice_interpolation a A
  refine ⟨fun z ↦ ν z * Complex.exp (∑ i, z i ^ (2 * 3)), hν.mul (by fun_prop),
    hasRapidVerticalDecay_mul_cexp_sum_pow (by decide) (by norm_num) hC, ?_,
    fun z hz ↦ mul_ne_zero (hA z hz) (Complex.exp_ne_zero _)⟩
  intro x hx hm
  obtain ⟨m, rfl⟩ := mem_affineSpectralLattice.1 hx
  simp only [← Int.cast_smul_eq_zsmul ℂ] at hm ⊢
  rw [hzero m hm, zero_mul]
