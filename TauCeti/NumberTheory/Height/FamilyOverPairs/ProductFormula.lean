/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import TauCeti.NumberTheory.Height.FundamentalInequality

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Countable
import TauCeti.Analysis.Complex.AlgebraicOrbit
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.Padics.AlgebraicClosure.ComplexEmbed
import TauCeti.NumberTheory.Padics.Cardinality
import TauCeti.NumberTheory.Padics.PadicNormProductFormula
import TauCeti.RingTheory.Norm.Logarithm

/-!
# The product formula for constant families

The constant family `1` has no negative height bound. A multiplier is algebraic because its
complex images are bounded. Taking its norm to `ℚ` turns each place bound into a bound for a
rational number, to which the finite rational product formula applies.

A complex number whose constant family has a height bound is algebraic. A height bound `c`
for the constant family of a nonzero `z` of degree `n` gives `log |N_{ℚ(z)/ℚ}(z)| ≥ -n c`: the
conjugates of `z` have the same height bound, and their product is the rational number
`N_{ℚ(z)/ℚ}(z)`. Since `log |N_{ℚ(z)/ℚ}(z)|` is at most the logarithmic height of `z` relative to
`ℚ(z)`, which is `n` times the absolute logarithmic Weil height of `z`, the latter is at least
`-c`. For rational `z` the bound `c` is admissible exactly when `-c ≤ log |z|`.

The proofs of `HeightLe.nonneg_of_one` and `HeightLe.neg_le_of_norm_map_le` follow
`New.HeightLe.nonneg_of_one` and `New.HeightLe.neg_le_of_norm_map_le` in
`grh/src/New/Reduction/Lattices/Heights.lean` of grh-lean (https://github.com/lsernau/grh-lean,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`). Here algebraicity follows from the
archimedean bound alone. The algebraicity criterion, the norm bound, the Weil height bound and
the rational criterion are not from grh-lean.

## Main results

* `HeightLe.nonneg_of_one`, `heightLe_one_iff`: the constant family `1` has height at most `c`
  exactly when `0 ≤ c`.
* `HeightLe.neg_le_of_norm_map_le`: a height bound `c` of a nonzero constant family `z` satisfies
  `-c ≤ a` whenever every conjugate of `z` has absolute value at most `e ^ a`.
* `HeightLe.isAlgebraic_const`: a complex number whose constant family has a height bound is
  algebraic over `ℚ`.
* `HeightLe.neg_finrank_mul_le_log_abs_norm`: if the constant family `f x` has height at most
  `c`, for `x ≠ 0` in a field `K` of finite degree `n` over `ℚ`, then
  `-n c ≤ log |N_{K/ℚ}(x)|`; `HeightLe.neg_finrank_mul_le_log_abs_norm_adjoin` is the case
  `K = ℚ(z)`. Its proof uses `HeightLe.map_ringEquiv_comp` from `FamilyOverPairs/Basic.lean`.
* `HeightLe.neg_le_absLogHeight₁`: if the constant family of a nonzero `z` has height at most
  `c`, then `-c` is at most the absolute logarithmic Weil height of `z`. Its proof uses
  `NumberField.log_abs_norm_le_logHeight₁` from `Height/FundamentalInequality.lean`.
* `heightLe_ratCast_iff`: for a nonzero rational `q`, the constant family `q` has height at most
  `c` exactly when `-c ≤ log |q|`.
-/

public section

open Finset Module
open scoped IntermediateField

namespace TauCeti.PrimePadicIso

private theorem log_padicNorm_norm_le {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (f : K →+* ℂ) {x : K} (hx : x ≠ 0) (b : ℕ → ℝ)
    (h : ∀ ι : PrimePadicIso, ‖ι.iso (f x)‖ ≤ (ι.prime : ℝ) ^ b ι.prime)
    (p : ℕ) [Fact p.Prime] :
    Real.log (padicNorm p (Algebra.norm ℚ x)) ≤ (finrank ℚ K : ℝ) * (b p * Real.log p) := by
  let : Countable K := Countable.of_moduleFinite (R := ℚ)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have he (g : K →ₐ[ℚ] PadicAlgCl p) : Real.log ‖g x‖ ≤ b p * Real.log p := by
    let := g.toRingHom.toAlgebra
    obtain ⟨σ, hσ⟩ := TauCeti.Padic.exists_ringEquiv_complex_apply_algebraMap p (PadicAlgCl p) f
    have heq : σ.symm (f x) = g x := σ.symm_apply_eq.mpr (hσ x).symm
    have hbound : ‖g x‖ ≤ (p : ℝ) ^ b p := heq ▸ h ⟨p, σ.symm⟩
    rw [Real.rpow_def_of_pos hp, mul_comm] at hbound
    rw [← Real.log_exp (b p * Real.log p)]
    exact Real.log_le_log (norm_pos_iff.mpr ((map_ne_zero g).mpr hx)) hbound
  have hnorm (q : ℚ) : ‖algebraMap ℚ (PadicAlgCl p) q‖ = padicNorm p q := by
    rw [IsScalarTower.algebraMap_apply ℚ ℚ_[p] (PadicAlgCl p), PadicAlgCl.norm_extends,
      eq_ratCast, Padic.eq_padicNorm]
  calc
    Real.log (padicNorm p (Algebra.norm ℚ x)) = ∑ g : K →ₐ[ℚ] PadicAlgCl p, Real.log ‖g x‖ := by
      rw [← hnorm, Algebra.log_norm_norm_eq_sum_embeddings]
    _ ≤ _ := by
      simpa [AlgHom.card ℚ K (PadicAlgCl p)] using sum_le_sum (fun g (_ : g ∈ univ) ↦ he g)

/-- The constant family `1` cannot have height bounded by a negative number. -/
theorem HeightLe.nonneg_of_one {c : ℝ} (h : HeightLe 1 c) : 0 ≤ c := by
  obtain ⟨H, hH, a, b, _, hArch, hf, hbudget⟩ := heightLe_iff.mp h
  have hfinite : ∀ ι : PrimePadicIso, ‖ι.iso H‖ ≤ (ι.prime : ℝ) ^ b ι.prime := by
    simpa only [Pi.one_apply, mul_one] using hf
  let K := ℚ⟮H⟯
  let x : K := ⟨H, IntermediateField.mem_adjoin_simple_self ℚ H⟩
  have hx : x ≠ 0 := Subtype.coe_ne_coe.mp hH
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional
    (TauCeti.Complex.isAlgebraic_of_forall_norm_ringEquiv_le Cardinal.mk_complex hArch).isIntegral
  let q := Algebra.norm ℚ x
  let S := (range (max q.num.natAbs q.den + 1)).filter Nat.Prime
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime := (mem_filter.mp hp).2
  have hq := Rat.log_abs_add_sum_log_padicNorm_eq_zero q
    (Nat.lt_succ_of_le (le_max_left q.num.natAbs q.den))
    (Nat.lt_succ_of_le (le_max_right q.num.natAbs q.den))
  have harch : Real.log |(q : ℝ)| ≤ (finrank ℚ K : ℝ) * a := by
    let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    have hbound := NumberField.abs_norm_le_pow x (C := Real.exp a) fun g ↦ by
      obtain ⟨τ, hτ⟩ := K.exists_ringEquiv_apply_eq_of_isAlgebraic g
      exact (hτ x) ▸ hArch τ
    have hqpos : 0 < |(q : ℝ)| := abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hx)
    simpa only [Real.log_pow, Real.log_exp, mul_comm] using Real.log_le_log hqpos hbound
  have hsum : ∑ p ∈ S, Real.log (padicNorm p q) ≤
      ∑ p ∈ S, (finrank ℚ K : ℝ) * (b p * Real.log p) := by
    refine sum_le_sum fun p hp ↦ ?_
    let := Fact.mk (hS p hp)
    exact log_padicNorm_norm_le (algebraMap K ℂ) hx b hfinite p
  have hupper := add_le_add harch hsum
  rw [← mul_sum, ← mul_add] at hupper
  have hdeg : (0 : ℝ) < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hnonneg : 0 ≤ a + ∑ p ∈ S, b p * Real.log p :=
    nonneg_of_mul_nonneg_right (hq ▸ hupper) hdeg
  exact hnonneg.trans (hbudget S hS)

/-- The constant family `1` has exactly the nonnegative numbers as height bounds. -/
@[simp] theorem heightLe_one_iff {c : ℝ} : HeightLe 1 c ↔ 0 ≤ c :=
  ⟨HeightLe.nonneg_of_one, fun hc ↦ heightLe_one.mono hc fun _ ↦ le_rfl⟩

/-- The height bound of a nonzero constant family cannot be smaller than the negative of a
common logarithmic upper bound on the absolute values of its conjugates. -/
theorem HeightLe.neg_le_of_norm_map_le {z : ℂ} {c a : ℝ}
    (h : HeightLe (fun _ ↦ z) c) (hz : z ≠ 0)
    (hσ : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ Real.exp a) : -c ≤ a := by
  have hone : HeightLe 1 (c + a) := by
    have hprod : (fun _ : PrimePadicIso ↦ z) * (fun _ ↦ z⁻¹) = 1 := by
      ext ι
      simp [mul_inv_cancel₀ hz]
    rw [← hprod]
    exact h.mul (HeightLe.inv_const hσ)
  linarith [hone.nonneg_of_one]

/-- A complex number `z` whose constant family has a height bound is algebraic over `ℚ`. The
archimedean bound makes the multiplier `H` algebraic, and the bound at the pairs over the prime
`2` makes `H z` algebraic. -/
theorem HeightLe.isAlgebraic_const {z : ℂ} {c : ℝ} (h : HeightLe (fun _ ↦ z) c) :
    IsAlgebraic ℚ z := by
  obtain ⟨H, hH, a, b, -, hArch, hfin, -⟩ := heightLe_iff.mp h
  have hHalg := TauCeti.Complex.isAlgebraic_of_forall_norm_ringEquiv_le Cardinal.mk_complex hArch
  have hHz : IsAlgebraic ℚ (H * z) :=
    isAlgebraic_of_forall_ringEquiv_norm_apply_le (ℓ := 2) (c := 2 ^ b 2) fun ι ↦ hfin ⟨2, ι⟩
  simpa only [inv_mul_cancel_left₀ hH] using hHalg.inv.mul hHz

/-- Let `K` be a field of finite degree `n` over `ℚ` with a complex embedding `f`, and `x ≠ 0` in
`K`. If the constant family `f x` has height at most `c`, then `-n c ≤ log |N_{K/ℚ}(x)|`. The
family `∏_g g x` over the complex embeddings `g` has height at most `n c`, and is the rational
number `N_{K/ℚ}(x)`. If `K` has infinite degree over `ℚ`, then `finrank ℚ K = 0` and
`Algebra.norm ℚ x = 1`, so the conclusion reads `0 ≤ 0`. -/
theorem HeightLe.neg_finrank_mul_le_log_abs_norm {K : Type*} [Field K] [Algebra ℚ K]
    (f : K →+* ℂ) {x : K} (hx : x ≠ 0) {c : ℝ} (h : HeightLe (fun _ ↦ f x) c) :
    -(finrank ℚ K * c) ≤ Real.log |(Algebra.norm ℚ x : ℝ)| := by
  by_cases hK : FiniteDimensional ℚ K
  swap
  · simp [finrank_of_not_finite hK, Algebra.norm_eq_one_of_not_module_finite hK]
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have hq : (Algebra.norm ℚ x : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hx
  have hprod : HeightLe (fun _ ↦ ((Algebra.norm ℚ x : ℚ) : ℂ)) (finrank ℚ K * c) := by
    have hg := HeightLe.prod (s := univ) (y := fun (g : K →ₐ[ℚ] ℂ) _ ↦ g x) (c := fun _ ↦ c)
      fun g _ ↦ by
        obtain ⟨τ, hτ⟩ := f.toRatAlgHom.exists_algEquiv_comp_eq_of_isAlgebraic g
        have hτx : τ (f x) = g x := AlgHom.congr_fun hτ x
        simpa only [AlgEquiv.coe_toRingEquiv, hτx] using h.map_ringEquiv_comp τ.toRingEquiv
    rw [← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings]
    simpa only [AlgHom.card, prod_fn, sum_const, card_univ, nsmul_eq_mul] using hg
  refine hprod.neg_le_of_norm_map_le (by exact_mod_cast hq) fun σ ↦ ?_
  rw [map_ratCast, Complex.norm_ratCast, Real.exp_log (abs_pos.mpr hq)]

/-- If the constant family of a nonzero complex number `z` has height at most `c`, then
`-[ℚ(z) : ℚ] c ≤ log |N_{ℚ(z)/ℚ}(z)|`, where `z` is viewed as the generator of `ℚ(z)`. The degree
is finite by `HeightLe.isAlgebraic_const`; for a transcendental `z`, where `finrank ℚ ℚ(z) = 0`
and the norm is `1`, the conclusion would read `0 ≤ 0`. -/
theorem HeightLe.neg_finrank_mul_le_log_abs_norm_adjoin {z : ℂ} (hz : z ≠ 0) {c : ℝ}
    (h : HeightLe (fun _ ↦ z) c) :
    -(finrank ℚ ℚ⟮z⟯ * c) ≤
      Real.log |(Algebra.norm ℚ (IntermediateField.AdjoinSimple.gen ℚ z) : ℝ)| := by
  refine HeightLe.neg_finrank_mul_le_log_abs_norm (algebraMap ℚ⟮z⟯ ℂ) (fun h0 ↦ hz ?_) ?_
  · simpa only [IntermediateField.AdjoinSimple.coe_gen, ZeroMemClass.coe_zero] using
      congrArg Subtype.val h0
  · simpa only [IntermediateField.AdjoinSimple.algebraMap_gen] using h

/-- If the constant family of a nonzero complex number `z` has height at most `c`, then the
absolute logarithmic Weil height of `z` is at least `-c`. The number `z` is algebraic by
`HeightLe.isAlgebraic_const`. -/
theorem HeightLe.neg_le_absLogHeight₁ {z : ℂ} (hz : z ≠ 0) {c : ℝ}
    (h : HeightLe (fun _ ↦ z) c) : -c ≤ NumberField.absLogHeight₁ z := by
  have : FiniteDimensional ℚ ℚ⟮z⟯ :=
    IntermediateField.adjoin.finiteDimensional h.isAlgebraic_const.isIntegral
  have : NumberField ℚ⟮z⟯ := {}
  have hn : (0 : ℝ) < finrank ℚ ℚ⟮z⟯ := Nat.cast_pos.mpr finrank_pos
  rw [← IntermediateField.AdjoinSimple.algebraMap_gen ℚ z, NumberField.absLogHeight₁_map,
    NumberField.absLogHeight₁_eq_div, le_div_iff₀ hn]
  linarith [h.neg_finrank_mul_le_log_abs_norm_adjoin hz,
    NumberField.log_abs_norm_le_logHeight₁ (IntermediateField.AdjoinSimple.gen ℚ z)]

/-- The constant family of a nonzero rational number `q` has height at most `c` exactly when
`-c ≤ log |q|`: the multiplier `q⁻¹` gives the bound `-log |q|`. -/
@[simp]
theorem heightLe_ratCast_iff {q : ℚ} (hq : q ≠ 0) {c : ℝ} :
    HeightLe (fun _ ↦ (q : ℂ)) c ↔ -c ≤ Real.log |(q : ℝ)| := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [finrank_self, Nat.cast_one, one_mul, Algebra.norm_self, MonoidHom.id_apply] using
      h.neg_finrank_mul_le_log_abs_norm (Rat.castHom ℂ) hq
  · have hpos : 0 < |(q : ℝ)| := abs_pos.mpr (by exact_mod_cast hq)
    have hinv := HeightLe.inv_const (c := -Real.log |(q : ℝ)|) (H := (q : ℂ)⁻¹) fun σ ↦ by
      rw [map_inv₀, map_ratCast, norm_inv, Complex.norm_ratCast, Real.exp_neg, Real.exp_log hpos]
    simpa only [inv_inv] using hinv.mono (by linarith) fun _ ↦ le_rfl

end TauCeti.PrimePadicIso
