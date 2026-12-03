/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SiegelFunction.QExpansion
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.ModularForms.LevelOne.Invariant
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO
import TauCeti.RingTheory.HahnSeries.Multiplication

/-!
# Product identity for level-`N` Siegel functions

For every positive integer `N` and every `τ ∈ ℍ`, the product of the `(12 N)`-th powers of the
nonzero level-`N` Siegel functions equals `N^{12 N}`:
`∏_{v ∈ (ℤ/Nℤ)² \ {0}} g_{v/N}(τ)^{12 N} = N^{12 N}`.
This `SL₂(ℤ)`-invariant holomorphic function is proved constant by showing that its `q_N`-order
at `i∞` is `0` (via `sum_siegelPowerCuspExponent_erase_zero`) and evaluating the constant term
from `∏_{k=1}^{N-1} (1 - ζ_N^k) = N`. Consequently, for `a ∉ N ℤ²`, `(N / g_{a/N}(τ))^{12 N}`
equals the complementary product `∏_{w ∈ ((ℤ/Nℤ)² \ {0}) \ {a mod N}} g_{w/N}(τ)^{12 N}`.

## Main results

* `TauCeti.ModularForm.sum_siegelPowerCuspExponent_erase_zero`:
  `∑_{v ∈ (ℤ/Nℤ)² \ {0}} siegelPowerCuspExponent N v = 0`.
* `TauCeti.ModularForm.prod_siegelFunction_zmod_pow_twelve_mul_eq`:
  `∏_{v ∈ (ℤ/Nℤ)² \ {0}} g_{v/N}(τ)^{12 N} = N^{12 N}`.
* `TauCeti.ModularForm.natCast_div_siegelFunction_div_pow_twelve_mul_eq_prod_erase`:
  complementary-product formula for `(N / g_{a/N}(τ))^{12 N}` when `a ∉ N ℤ²`.

## References

* D. S. Kubert, S. Lang, *Modular Units*, GTM 244, Chapter 2, §§1–2.
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2.
-/

public section

open Complex Filter Topology
open UpperHalfPlane hiding I
open TauCeti.UpperHalfPlane
open scoped Real Matrix MatrixGroups Manifold

namespace TauCeti.ModularForm

/-- The sum of `siegelPowerCuspExponent N v` over all nonzero `v ∈ (ℤ/Nℤ)²` vanishes. -/
theorem sum_siegelPowerCuspExponent_erase_zero (N : ℕ) [NeZero N] :
    ∑ v ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).erase 0, siegelPowerCuspExponent N v = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 2 → ZMod N)),
    siegelPowerCuspExponent_zero, sub_eq_zero]
  have hterm (k : ℕ) : (siegelPowerCuspExponent N ![((k : ℕ) : ZMod N), 0] : ℝ) =
      6 * (N : ℝ) ^ 2 * bernoulliFun 2 (Int.fract ((k : ℝ) / N)) := by
    have h := siegelPowerCuspExponent_eq_mul_bernoulliFun (N := N) ![((k : ℕ) : ℤ), 0]
    convert h using 3
    · ext i; fin_cases i <;> simp
    · simp
  have hcast : ((∑ v : Fin 2 → ZMod N, siegelPowerCuspExponent N v : ℤ) : ℝ) =
      (((N : ℤ) ^ 2 : ℤ) : ℝ) := by
    rw [Int.cast_sum, Fintype.sum_equiv (piFinTwoEquiv fun _ ↦ ZMod N)
        (fun v ↦ (siegelPowerCuspExponent N v : ℝ))
        (fun p ↦ (siegelPowerCuspExponent N ![p.1, 0] : ℝ))
        (fun v ↦ congrArg Int.cast (siegelPowerCuspExponent_congr rfl)),
      Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
    have hsum : (∑ x : ZMod N, (siegelPowerCuspExponent N ![x, 0] : ℝ)) =
        ∑ k ∈ Finset.range N, (6 * (N : ℝ) ^ 2 * bernoulliFun 2 (0 + (k : ℝ) / N)) := by
      rw [show (∑ x : ZMod N, (siegelPowerCuspExponent N ![x, 0] : ℝ)) =
            ∑ x : ZMod N, (siegelPowerCuspExponent N ![((x.val : ℕ) : ZMod N), 0] : ℝ) from
          Finset.sum_congr rfl fun x _ ↦ by simp,
        ZMod.sum_val_eq_sum_range
          (fun k ↦ (siegelPowerCuspExponent N ![((k : ℕ) : ZMod N), 0] : ℝ))]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : (k : ℝ) < N := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
      rw [hterm, zero_add, Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hNpos).mpr hk'⟩]
    have hmul := bernoulliFun_mul 2 (NeZero.ne N) 0
    nth_rw 1 [mul_zero, bernoulliFun_two] at hmul
    rw [hsum, ← Finset.mul_sum]
    have hB : ∑ k ∈ Finset.range N, bernoulliFun 2 (0 + (k : ℝ) / N) = (1 / 6 : ℝ) / N := by
      have : (N : ℝ) ^ 2 / N = N := by field_simp
      rw [this] at hmul
      exact (eq_div_iff hN).mpr (by linarith)
    rw [hB]
    push_cast
    field_simp
  exact_mod_cast hcast

private theorem prod_leadingCoeff_zero_first {N : ℕ} [NeZero N] :
    ∏ v ∈ ((Finset.univ : Finset (Fin 2 → ZMod N)).erase 0).filter (fun v ↦ v 0 = 0),
        (cexp (2 * π * I / N) ^ (6 * (v 0).val * (v 1).val) *
          (if v 0 = 0 then (1 - cexp (2 * π * I / N) ^ (v 1).val) ^ (12 * N) else 1)) =
      (N : ℂ) ^ (12 * N) := by
  set ζ := cexp (2 * π * I / N)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hprod : ∏ v ∈ ((Finset.univ : Finset (Fin 2 → ZMod (n + 1))).erase 0).filter
        (fun v ↦ v 0 = 0),
        (ζ ^ (6 * (v 0).val * (v 1).val) *
          (if v 0 = 0 then (1 - ζ ^ (v 1).val) ^ (12 * (n + 1)) else 1)) =
      (∏ y ∈ (Finset.univ : Finset (ZMod (n + 1))).erase 0, (1 - ζ ^ y.val)) ^ (12 * (n + 1)) := by
    rw [← Finset.prod_pow]; symm
    rw [← Finset.prod_singleton (a := (0 : ZMod (n + 1)))
      (f := fun _ ↦ ∏ y ∈ (Finset.univ : Finset (ZMod (n + 1))).erase 0,
        (1 - ζ ^ y.val) ^ (12 * (n + 1)))]
    simp_rw [← Finset.prod_product']
    refine Finset.prod_equiv (piFinTwoEquiv fun _ ↦ ZMod (n + 1)).symm (fun p ↦ ?_) fun p hp ↦ ?_
    · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ,
        and_true, Finset.mem_filter, piFinTwoEquiv_symm_apply, Fin.cons_zero]
      exact ⟨fun ⟨hp1, hp2⟩ ↦ ⟨fun h0 ↦ hp2 (by simpa using congrFun h0 1), hp1⟩,
        fun ⟨h0, hp1⟩ ↦ ⟨hp1, fun hp2 ↦ h0 (by ext i; fin_cases i <;> simp [hp1, hp2])⟩⟩
    · have hp1 : p.1 = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
      simp [piFinTwoEquiv_symm_apply, hp1]
  rw [hprod, ZMod.prod_erase_zero_val_eq_prod_range (fun k ↦ 1 - ζ ^ k),
    (Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)).prod_one_sub_pow_eq_order]
  simp only [Nat.cast_succ]

private theorem prod_leadingCoeff_ne_zero_first {N : ℕ} [NeZero N] :
    ∏ v ∈ ((Finset.univ : Finset (Fin 2 → ZMod N)).erase 0).filter (fun v ↦ ¬v 0 = 0),
        (cexp (2 * π * I / N) ^ (6 * (v 0).val * (v 1).val) *
          (if v 0 = 0 then (1 - cexp (2 * π * I / N) ^ (v 1).val) ^ (12 * N) else 1)) =
      1 := by
  set ζ := cexp (2 * π * I / N)
  trans ∏ x ∈ (Finset.univ : Finset (ZMod N)).erase 0, ∏ y : ZMod N, ζ ^ (6 * x.val * y.val)
  · rw [← Finset.prod_product']; symm
    refine Finset.prod_equiv (piFinTwoEquiv fun _ ↦ ZMod N).symm (fun p ↦ ?_) fun p hp ↦ ?_
    · simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
        piFinTwoEquiv_symm_apply, Fin.cons_zero]
      exact ⟨fun hp1 ↦ ⟨fun h0 ↦ hp1 (by simpa using congrFun h0 0), hp1⟩, fun ⟨_, hp1⟩ ↦ hp1⟩
    · have hp1 : p.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
      simp [piFinTwoEquiv_symm_apply, hp1]
  · refine Finset.prod_eq_one fun x _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum]
    have hexp : (∑ y : ZMod N, 6 * x.val * y.val) = N * (3 * x.val * (N - 1)) := by
      have hsum : (∑ y : ZMod N, 6 * x.val * y.val) = 6 * x.val * ∑ k ∈ Finset.range N, k := by
        rw [ZMod.sum_val_eq_sum_range (fun k : ℕ ↦ 6 * x.val * k), ← Finset.mul_sum]
      have hdouble : 6 * x.val * ∑ k ∈ Finset.range N, k =
          3 * x.val * ((∑ k ∈ Finset.range N, k) * 2) := by ring
      rw [hsum, hdouble, Finset.sum_range_id_mul_two]
      ring
    rw [hexp, pow_mul, (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one, one_pow]

private theorem analyticAt_and_coeff_zero_prod_siegelPower {N : ℕ} [NeZero N] :
    AnalyticAt ℂ (cuspFunction N
      (∏ v ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).erase 0,
        fun τ : ℍ ↦ siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N))) 0 ∧
      (laurentQExpansion N
        (∏ v ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).erase 0,
          fun τ : ℍ ↦ siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N))).coeff 0 =
        (N : ℂ) ^ (12 * N) := by
  set S := (Finset.univ : Finset (Fin 2 → ZMod N)).erase 0
  set f : (Fin 2 → ZMod N) → ℍ → ℂ :=
    fun v τ ↦ siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N)
  have hf_mer (v : Fin 2 → ZMod N) : MeromorphicAt (cuspFunction N (f v)) 0 :=
    meromorphicAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul N v
  have hF_mer : MeromorphicAt (cuspFunction N (∏ v ∈ S, f v)) 0 :=
    meromorphicAt_cuspFunction_prod fun v _ ↦ hf_mer v
  have hfactor_ord (v : Fin 2 → ZMod N) (hv : v ∈ S) :
      meromorphicOrderAt (cuspFunction N (f v)) 0 = siegelPowerCuspExponent N v :=
    meromorphicOrderAt_cuspFunction_siegelFunction_zmod_pow_twelve_mul (Finset.mem_erase.mp hv).1
  have hord : meromorphicOrderAt (cuspFunction N (∏ v ∈ S, f v)) 0 = 0 := by
    rw [meromorphicOrderAt_cuspFunction_prod S fun v _ ↦ hf_mer v,
      Finset.sum_congr rfl hfactor_ord, ← WithTop.coe_sum,
      sum_siegelPowerCuspExponent_erase_zero N, WithTop.coe_zero]
  have han : AnalyticAt ℂ (cuspFunction N (∏ v ∈ S, f v)) 0 :=
    (meromorphicOrderAt_cuspFunction_nonneg_iff_analyticAt hF_mer).mp (by simp [hord])
  refine ⟨han, ?_⟩
  have hL : laurentQExpansion N (∏ v ∈ S, f v) = ∏ v ∈ S, laurentQExpansion N (f v) :=
    laurentQExpansion_prod fun v _ ↦ hf_mer v
  have hordTop : (laurentQExpansion N (∏ v ∈ S, f v)).orderTop = (0 : ℤ) :=
    (orderTop_laurentQExpansion hF_mer).trans hord
  rw [← (WithTop.untop_eq_iff (by rw [hordTop]; exact WithTop.coe_ne_top)).mpr hordTop,
    HahnSeries.coeff_untop_eq_leadingCoeff, hL, HahnSeries.leadingCoeff_prod,
    Finset.prod_congr rfl fun v _ ↦
      leadingCoeff_laurentQExpansion_siegelFunction_zmod_pow_twelve_mul v,
    ← Finset.prod_filter_mul_prod_filter_not S (fun v ↦ v 0 = 0),
    prod_leadingCoeff_zero_first, prod_leadingCoeff_ne_zero_first, mul_one]

/-- **Product of all nonzero level-`N` Siegel `(12 N)`-th powers.** For every positive integer `N`
and `τ ∈ ℍ`, `∏_{v ∈ (ℤ/Nℤ)² \ {0}} g_{v/N}(τ)^{12 N} = N^{12 N}`. -/
theorem prod_siegelFunction_zmod_pow_twelve_mul_eq (N : ℕ) [NeZero N] (τ : ℍ) :
    ∏ v ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).erase 0,
        siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N) =
      (N : ℂ) ^ (12 * N) := by
  set S := (Finset.univ : Finset (Fin 2 → ZMod N)).erase 0
  set F : ℍ → ℂ :=
    ∏ v ∈ S, fun z : ℍ ↦ siegelFunction (fun i ↦ ((v i).val : ℝ) / N) z ^ (12 * N)
  have hF_val (z : ℍ) :
      F z = ∏ v ∈ S, siegelFunction (fun i ↦ ((v i).val : ℝ) / N) z ^ (12 * N) := by
    simp [F]
  have hF_mdiff : MDiff F :=
    MDifferentiable.prod fun v _ ↦ (mdifferentiable_siegelFunction _).pow (12 * N)
  have hinv (γ : SL(2, ℤ)) (z : ℍ) : F (γ • z) = F z := by
    rw [hF_val, hF_val]
    exact prod_comp_siegelFunction_zmod_pow_twelve_mul_smul (dvd_mul_left N 6) id γ z
  obtain ⟨han, hlead⟩ := analyticAt_and_coeff_zero_prod_siegelPower (N := N)
  have hper1 : Function.Periodic (F ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by rw [← modular_T_smul]; exact hinv _ z
  have hperN : Function.Periodic (F ∘ ofComplex) N := by simpa using hper1.nat_mul N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have htend : Tendsto F atImInfty (𝓝 ((N : ℂ) ^ (12 * N))) := by
    rw [← hlead, laurentQExpansion_coeff_zero_of_analyticAt han,
      _root_.UpperHalfPlane.cuspFunction_apply_zero hNpos han hperN]
    exact tendsto_valueAtInfty hNpos hperN han
  rw [← hF_val τ]
  exact levelOne_eq_of_tendsto_atImInfty hF_mdiff hinv htend τ

/-- **Complementary product identity for `(N / g_{a/N})^{12 N}`**: for `0 < N` and `a ∉ N ℤ²`,
`(N / g_{a/N}(τ))^{12 N}` equals the product of `g_{w/N}(τ)^{12 N}` over all
`w ∈ ((ℤ/Nℤ)² \ {0}) \ {a mod N}`. -/
theorem natCast_div_siegelFunction_div_pow_twelve_mul_eq_prod_erase {N : ℕ} [NeZero N]
    {a : Fin 2 → ℤ} (hv : (fun i ↦ (a i : ZMod N)) ≠ 0) (τ : ℍ) :
    ((N : ℂ) / siegelFunction (fun i ↦ (a i : ℝ) / N) τ) ^ (12 * N) =
      ∏ w ∈ ((Finset.univ : Finset (Fin 2 → ZMod N)).erase 0).erase (fun i ↦ (a i : ZMod N)),
        siegelFunction (fun i ↦ ((w i).val : ℝ) / N) τ ^ (12 * N) := by
  set v : Fin 2 → ZMod N := fun i ↦ (a i : ZMod N)
  have hne : siegelFunction (fun i ↦ ((v i).val : ℝ) / N) τ ^ (12 * N) ≠ 0 :=
    pow_ne_zero _ (siegelFunction_div_ne_zero
      (by simpa [v, ZMod.natCast_zmod_val] using hv) τ.im_pos)
  rw [div_pow,
    siegelFunction_div_pow_twelve_mul_eq_siegelFunction_zmod_pow_twelve_mul
      (dvd_mul_left N 6) a τ.im_pos,
    ← prod_siegelFunction_zmod_pow_twelve_mul_eq N τ,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩),
    mul_div_cancel_left₀ _ hne]

end TauCeti.ModularForm
