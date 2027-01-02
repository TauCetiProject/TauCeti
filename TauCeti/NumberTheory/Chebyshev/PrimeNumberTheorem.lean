/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.NumberTheory.Chebyshev.ResidueClass
import TauCeti.NumberTheory.DirichletCharacter.LFunction.PrimeNumberTheorem.Basic

/-!
# The prime number theorem in fixed arithmetic progressions

In a reduced residue class modulo a fixed `q`, the von Mangoldt sum `ψ(x; q, a)` has main
term `x / φ(q)` with an error saving every prescribed power of `log x`. The constants may
be taken simultaneously over all reduced classes of `q`. Orthogonality expresses the sum
in terms of the fixed-character prime number theorem.

The orthogonality bound `Chebyshev.abs_psiAP_sub_div_totient_le` and the comparison
`Chebyshev.norm_sum_one_mul_vonMangoldt_sub_le` of the principal character with `ψ` hold
uniformly in the modulus; they also serve moduli that grow with `x`, as in the Siegel–Walfisz
theorem.
-/

public section

open Asymptotics Filter Finset Real
open scoped ArithmeticFunction.vonMangoldt Nat Topology

namespace Chebyshev

open Classical in
/-- **Orthogonality bound.** In a reduced residue class modulo `q ≠ 0`, the error
`ψ(x; q, a) - x / φ(q)` is at most the average over the Dirichlet characters `χ` modulo `q` of
the errors `‖∑_{n ≤ x} χ(n) Λ(n) - [χ = 1] x‖` of the twisted von Mangoldt sums. -/
theorem abs_psiAP_sub_div_totient_le {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (x : ℝ) :
    |psiAP q a x - x / q.totient| ≤ (q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      ‖(∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (Λ n : ℂ)) - if χ = 1 then (x : ℂ) else 0‖ := by
  let S := Icc 1 ⌊x⌋₊
  let E (χ : DirichletCharacter ℂ q) : ℂ :=
    (∑ n ∈ S, χ n * (Λ n : ℂ)) - (if χ = 1 then (x : ℂ) else 0)
  have hψ : (psiAP q a x : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * ∑ n ∈ S, χ n * (Λ n : ℂ) := by
    rw [psiAP_eq_sum_residueClass, ← Finset.Icc_add_one_left_eq_Ioc, zero_add, Complex.ofReal_sum]
    simp_rw [ArithmeticFunction.vonMangoldt.residueClass_apply ha]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun χ _ ↦ by simp only [S, Finset.mul_sum, mul_assoc]
  have hmain : (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (if χ = 1 then (x : ℂ) else 0)) = x := by
    have hi := IsUnit.of_mul_eq_one a (ZMod.inv_mul_of_unit a ha)
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      MulChar.one_apply (R' := ℂ) hi, one_mul]
  have herror : ((psiAP q a x - x / q.totient : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * E χ := by
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, hψ, E,
      mul_sub, Finset.sum_sub_distrib, hmain]
    ring
  calc
    _ = ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * E χ‖ := by
      rw [← herror, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, ‖χ a⁻¹ * E χ‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      gcongr
      exact norm_sum_le _ _
    _ ≤ _ := by
      gcongr with χ _
      exact (norm_mul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))

/-- The von Mangoldt sum twisted by the principal character modulo `q ≠ 0` differs from `x` by
at most `|ψ(x) - x| + ω(q) log x` for `x ≥ 1`: it loses from `ψ(x)` only the residue classes
that are not units. -/
theorem norm_sum_one_mul_vonMangoldt_sub_le {q : ℕ} [NeZero q] {x : ℝ} (hx : 1 ≤ x) :
    ‖(∑ n ∈ Icc 1 ⌊x⌋₊, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) - x‖ ≤
      |ψ x - x| + #q.primeFactors * Real.log x := by
  classical
  have hsmul := sum_psiAP_smul (fun b : ZMod q ↦ ((1 : DirichletCharacter ℂ q) b : ℂ)) x
  rw [← Icc_add_one_left_eq_Ioc, zero_add] at hsmul
  simp only [Complex.real_smul] at hsmul
  have hU : (∑ n ∈ Icc 1 ⌊x⌋₊, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) =
      ((∑ b with IsUnit b, psiAP q b x : ℝ) : ℂ) := by
    simp_rw [mul_comm _ ((Λ _ : ℝ) : ℂ)]
    rw [← hsmul, Complex.ofReal_sum, sum_filter]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases hb : IsUnit b
    · simp [hb, MulChar.one_apply hb]
    · simp [hb, MulChar.map_nonunit _ hb]
  have hsplit := sum_filter_add_sum_filter_not univ IsUnit fun b ↦ psiAP q b x
  rw [sum_psiAP] at hsplit
  have hnon := sum_psiAP_not_isUnit_le_card_mul_log (q := q) hx
  have hnon₀ : 0 ≤ ∑ b with ¬IsUnit b, psiAP q b x := sum_nonneg fun b _ ↦ psiAP_nonneg q b x
  rw [hU, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [neg_abs_le (ψ x - x), le_abs_self (ψ x - x)]

/-- For each fixed modulus `q`, the error in the von Mangoldt sum `psiAP q a x` relative to
`x / q.totient` saves any prescribed power of `log x`, with the same constant for all reduced
residue classes `a`. -/
theorem exists_abs_psiAP_sub_div_totient_le_div_log_pow (q k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : ZMod q), IsUnit a → ∀ x : ℝ, 3 ≤ x →
      |psiAP q a x - x / q.totient| ≤ C * x / Real.log x ^ k := by
  classical
  obtain rfl | hq := eq_or_ne q 0
  · refine ⟨1, one_pos, fun a ha x hx ↦ ?_⟩
    have hψ : psiAP 0 a x = 0 := by
      rw [psiAP_def]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hu : IsUnit (n : ZMod 0) := (Finset.mem_filter.1 hn).2 ▸ ha
      have hn₁ := (Nat.coprime_zero_right n).1 ((ZMod.isUnit_iff_coprime n 0).1 hu)
      simp [hn₁]
    simp only [hψ, Nat.totient_zero, Nat.cast_zero, div_zero, sub_zero, abs_zero, one_mul]
    exact div_nonneg (by linarith) (pow_nonneg (Real.log_nonneg (by linarith)) _)
  have : NeZero q := ⟨hq⟩
  choose C hC₀ hC using fun χ : DirichletCharacter ℂ q ↦
    χ.exists_norm_sum_mul_vonMangoldt_sub_le_div_log_pow k
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hS : 0 < ∑ χ, C χ := Finset.sum_pos (fun χ _ ↦ hC₀ χ) Finset.univ_nonempty
  refine ⟨(∑ χ, C χ) / q.totient, div_pos hS hφ, fun a ha x hx ↦ ?_⟩
  calc
    _ ≤ _ := abs_psiAP_sub_div_totient_le ha x
    _ ≤ (q.totient : ℝ)⁻¹ * ∑ χ, C χ * x / Real.log x ^ k := by
      gcongr with χ _
      exact hC χ x hx
    _ = _ := by rw [← Finset.sum_div, ← Finset.sum_mul]; ring

/-- The prime number theorem in a fixed reduced residue class has error
`O(x / (log x) ^ p)` for every real exponent `p`. -/
theorem isBigO_psiAP_sub_div_totient_div_log_rpow {q : ℕ} {a : ZMod q} (ha : IsUnit a) (p : ℝ) :
    (fun x ↦ psiAP q a x - x / q.totient) =O[atTop] fun x ↦ x / log x ^ p := by
  obtain ⟨C, hC, h⟩ := exists_abs_psiAP_sub_div_totient_le_div_log_pow q ⌈p⌉₊
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max 3 (exp 1))] with x hx
  have hx₃ : 3 ≤ x := (le_max_left _ _).trans hx
  have hx₀ : 0 ≤ x := by linarith
  have hl : 1 ≤ log x := log_exp 1 ▸ log_le_log (exp_pos 1) ((le_max_right _ _).trans hx)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg hx₀ (rpow_nonneg (by linarith) p))]
  refine (h a ha x hx₃).trans ?_
  rw [mul_div_assoc, ← rpow_natCast]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hx₀ (rpow_pos_of_pos (by linarith) p)
      (rpow_le_rpow_of_exponent_le hl (Nat.le_ceil p))) hC.le

/-- **The prime number theorem in a fixed arithmetic progression.** In a reduced residue class
modulo `q`, `ψ(x; q, a) / x` tends to `1 / φ(q)`. -/
theorem tendsto_psiAP_div_atTop {q : ℕ} {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x ↦ psiAP q a x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  obtain ⟨C, -, hC⟩ := exists_abs_psiAP_sub_div_totient_le_div_log_pow q 1
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop 3] with x hx
  have hx₀ : 0 < x := by linarith
  have hsub : psiAP q a x / x - (q.totient : ℝ)⁻¹ = (psiAP q a x - x / q.totient) / x := by
    field_simp
  rw [norm_norm, Real.norm_eq_abs, hsub, abs_div, abs_of_pos hx₀, div_le_iff₀ hx₀]
  calc
    _ ≤ C * x / log x ^ 1 := hC a ha x hx
    _ = C / log x * x := by ring

end Chebyshev
