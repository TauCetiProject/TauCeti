/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Divisor
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Taylor
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Complex.DominantPowerSum
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ExceptionalPole
import TauCeti.NumberTheory.MulChar.Real
import TauCeti.Topology.LocallyFinsupp.Multiset

/-!
# The power-sum step of Deuring–Heilbronn repulsion

The four-character positivity inequality and local Taylor estimates give a one-sided bound on
reciprocal power sums of zeros. At each centre, cancel a principal pole by removing one copy of
the exceptional zero, not all the copies. The dominant-power-sum inequality then bounds the
real part of any remaining zero in the right half of the critical strip.

The four Taylor expansions and the ensuing power-sum argument follow Levent Alpöge's
[formalization of the Riemann hypothesis for Dirichlet L-functions][alpoege]. See also Iwaniec
and Kowalski, *Analytic Number Theory*, Chapter 18, for the Deuring–Heilbronn phenomenon.

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open Complex Metric MeromorphicOn
open scoped BigOperators

namespace DirichletCharacter

private noncomputable abbrev localDivisor {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ) :=
  divisor χ.entireLFunction (closedBall z 3)

private theorem localDivisor_nonneg {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ) :
    0 ≤ localDivisor χ z :=
  AnalyticOnNhd.divisor_nonneg fun w _ ↦ χ.analyticAt_entireLFunction w

private theorem localDivisor_pos_of_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z w : ℂ} (hw : w ∈ closedBall z 3) (h : χ.entireLFunction w = 0) : 0 < localDivisor χ z w := by
  exact (zero_lt_divisor_iff_of_analyticAt
    (fun w _ ↦ (χ.analyticAt_entireLFunction w).meromorphicAt)
    (χ.analyticAt_entireLFunction w) hw (by
      rw [(χ.analyticAt_entireLFunction w).meromorphicOrderAt_eq]
      simpa using χ.analyticOrderAt_entireLFunction_ne_top w)).2 h

private noncomputable def pairedDivisor {N : ℕ} [NeZero N]
    (χ ψ : DirichletCharacter ℂ N) (z : ℂ) (β : ℝ) :
    Function.locallyFinsuppWithin (closedBall z 3) ℤ := by
  classical
  exact localDivisor χ z + localDivisor (χ * ψ) z - if χ = 1 ∨ χ = ψ then
    (Function.locallyFinsuppWithin.single (β : ℂ) (1 : ℤ)).restrict (Set.subset_univ _) else 0

private theorem pairedDivisor_bounds {N : ℕ} [NeZero N] (χ ψ : DirichletCharacter ℂ N)
    (z : ℂ) {β : ℝ} (hβ : ψ.entireLFunction β = 0) :
    0 ≤ pairedDivisor χ ψ z β ∧
      pairedDivisor χ ψ z β ≤ localDivisor χ z + localDivisor (χ * ψ) z := by
  classical
  let e := (Function.locallyFinsuppWithin.single (β : ℂ) (1 : ℤ)).restrict
    (Set.subset_univ (closedBall z 3))
  have he : e ≤ localDivisor ψ z := AnalyticOnNhd.single_restrict_le_divisor
    (fun w _ ↦ ψ.analyticAt_entireLFunction w) hβ (ψ.analyticOrderAt_entireLFunction_ne_top β)
  have he₀ : 0 ≤ e := by
    intro w
    simp only [e, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
      Function.locallyFinsuppWithin.restrict_apply, Function.locallyFinsuppWithin.single_apply]
    split_ifs <;> norm_num
  have h : 0 ≤ (if χ = 1 ∨ χ = ψ then e else 0) ∧
      (if χ = 1 ∨ χ = ψ then e else 0) ≤ localDivisor χ z + localDivisor (χ * ψ) z := by
    split_ifs with hp
    · refine ⟨he₀, he.trans ?_⟩
      rcases hp with rfl | rfl
      · simpa only [one_mul] using le_add_of_nonneg_left (localDivisor_nonneg (1 : _ ) z)
          (a := localDivisor ψ z)
      · exact le_add_of_nonneg_right (localDivisor_nonneg _ z)
    · exact ⟨le_rfl, add_nonneg (localDivisor_nonneg χ z) (localDivisor_nonneg (χ * ψ) z)⟩
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

private theorem pairedDivisor_pos {N : ℕ} [NeZero N] (χ ψ : DirichletCharacter ℂ N)
    {z ρ : ℂ} {β : ℝ} (hβ : ψ.entireLFunction β = 0)
    (hρU : ρ ∈ closedBall z 3) (hzero : χ.entireLFunction ρ = 0)
    (hkeep : χ = ψ → ρ = (β : ℂ) → 1 < analyticOrderAt χ.entireLFunction ρ) :
    0 < pairedDivisor χ ψ z β ρ := by
  classical
  have hρ := localDivisor_pos_of_zero χ hρU hzero
  have hnn := localDivisor_nonneg (χ * ψ) z ρ
  by_cases he : ρ = (β : ℂ)
  · by_cases hχ : χ = 1 ∨ χ = ψ
    · simp only [pairedDivisor, ite_eq_left hχ, Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply,
        Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
        Function.locallyFinsuppWithin.restrict_apply, ite_eq_left hρU,
        Function.locallyFinsuppWithin.single_apply, ite_eq_left he]
      rcases hχ with rfl | hχ
      · have hh : 0 < localDivisor ψ z ρ := localDivisor_pos_of_zero ψ hρU (he ▸ hβ)
        rw [one_mul]
        omega
      · refine sub_pos.mpr (lt_of_lt_of_le ?_ (le_add_of_nonneg_right hnn))
        rw [divisor_eq_analyticOrderNatAt (fun w _ ↦ (χ.analyticAt_entireLFunction w).meromorphicAt)
          (χ.analyticAt_entireLFunction ρ) hρU]
        have hh := hkeep hχ he
        rw [← Nat.cast_analyticOrderNatAt (χ.analyticOrderAt_entireLFunction_ne_top ρ)] at hh
        exact_mod_cast hh
    · simpa [pairedDivisor, hχ] using hρ.trans_le (le_add_of_nonneg_right hnn)
  · have h₀ : (Function.locallyFinsuppWithin.single (β : ℂ) (1 : ℤ)).restrict
        (Set.subset_univ (closedBall z 3)) ρ = 0 := by
      simp only [Function.locallyFinsuppWithin.restrict_apply, ite_eq_left hρU,
        Function.locallyFinsuppWithin.single_apply, ite_eq_right he]
    by_cases hχ : χ = 1 ∨ χ = ψ <;>
      simpa [pairedDivisor, hχ, h₀] using hρ.trans_le (le_add_of_nonneg_right hnn)

private theorem pair_card_le {N : ℕ} [NeZero N] (χ ψ : DirichletCharacter ℂ N)
    (z : ℂ) {β : ℝ} (hβ : ψ.entireLFunction β = 0) (M : Multiset ℂ)
    (hM : ∀ w, (M.count w : ℤ) = pairedDivisor χ ψ z β w)
    {B : ℝ} (h₁ : ((∑ᶠ w, localDivisor χ z w : ℤ) : ℝ) ≤ B)
    (h₂ : ((∑ᶠ w, localDivisor (χ * ψ) z w : ℤ) : ℝ) ≤ B) : (M.card : ℝ) ≤ 2 * B := by
  have hcard : (M.card : ℤ) = ∑ᶠ w, pairedDivisor χ ψ z β w := by
    simp only [← hM, Multiset.finsum_count_eq_card]
  have hfin := isCompact_closedBall z (3 : ℝ)
  have hle := finsum_le_finsum ((pairedDivisor χ ψ z β).finiteSupport hfin)
    ((localDivisor χ z + localDivisor (χ * ψ) z).finiteSupport hfin)
    (pairedDivisor_bounds χ ψ z hβ).2
  simp only [← hcard, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    finsum_add_distrib ((localDivisor χ z).finiteSupport hfin)
      ((localDivisor (χ * ψ) z).finiteSupport hfin)] at hle
  exact (by exact_mod_cast hle : (M.card : ℝ) ≤
    ((∑ᶠ w, localDivisor χ z w : ℤ) : ℝ) + ((∑ᶠ w, localDivisor (χ * ψ) z w : ℤ) : ℝ)).trans
    (by linarith)

open Classical in
private theorem pair_taylor_bound {N : ℕ} [NeZero N] (χ ψ : DirichletCharacter ℂ N)
    (hψ : ψ ≠ 1) (hquad : ψ.IsQuadratic) {z : ℂ} (hz : 2 ≤ z.re) {β : ℝ}
    (hβ : β ∈ Set.Icc 0 1) (M : Multiset ℂ)
    (hcount : ∀ w, (M.count w : ℤ) = pairedDivisor χ ψ z β w)
    (k : ℕ) {E : ℝ}
    (h : ∀ φ, φ = χ ∨ φ = χ * ψ →
      ‖φ.negLogDerivTaylorCoeff k z - (if φ = 1 then ((z - 1) ^ (k + 1))⁻¹ else 0) +
        ∑ᶠ w, (localDivisor φ z w : ℂ) / (z - w) ^ (k + 1)‖ ≤ E) :
    ((M.map fun w ↦ (z - w)⁻¹ ^ (k + 1)).sum).re +
      (χ.negLogDerivTaylorCoeff k z + (χ * ψ).negLogDerivTaylorCoeff k z).re ≤
        2 * E + (k + 1 : ℕ) * (1 - β) + (2⁻¹ : ℝ) ^ (k + 1) := by
  let p (φ : DirichletCharacter ℂ N) := if φ = 1 then ((z - 1) ^ (k + 1))⁻¹ else 0
  let S (d : Function.locallyFinsuppWithin (closedBall z 3) ℤ) :=
    ∑ᶠ w, (d w : ℂ) / (z - w) ^ (k + 1)
  have hS : S (localDivisor χ z + localDivisor (χ * ψ) z) =
      S (localDivisor χ z) + S (localDivisor (χ * ψ) z) := by
    have hf (d : Function.locallyFinsuppWithin (closedBall z 3) ℤ) :
        (fun w ↦ (d w : ℂ) / (z - w) ^ (k + 1)).HasFiniteSupport :=
      (d.finiteSupport (isCompact_closedBall ..)).subset fun w hw h0 ↦ hw (by simp [h0])
    simp only [S, Function.locallyFinsuppWithin.coe_add, Pi.add_apply, Int.cast_add, add_div,
      finsum_add_distrib (hf _) (hf _)]
  have hM : (M.map fun w ↦ (z - w)⁻¹ ^ (k + 1)).sum = S (pairedDivisor χ ψ z β) := by
    simp only [S, ← hcount, Int.cast_natCast, div_eq_mul_inv, ← inv_pow, ← nsmul_eq_mul,
      Multiset.finsum_count_nsmul_eq_sum_map]
  have hc := χ.norm_ite_inv_pow_add_finsum_sub_single_restrict_le ψ hψ hquad hz hβ (k + 1)
    (localDivisor χ z + localDivisor (χ * ψ) z)
  have hc' : ‖p χ + p (χ * ψ) - S (localDivisor χ z + localDivisor (χ * ψ) z) +
      S (pairedDivisor χ ψ z β)‖ ≤ (k + 1 : ℕ) * (1 - β) + (2⁻¹ : ℝ) ^ (k + 1) := by
    refine hc.trans ?_
    have hgap := mul_nonneg (Nat.cast_nonneg (k + 1)) (sub_nonneg.mpr hβ.2)
    have hpow : 0 ≤ (2⁻¹ : ℝ) ^ (k + 1) := by positivity
    split_ifs <;> linarith
  have ha := (re_le_norm _).trans (h χ (Or.inl rfl))
  have hb := (re_le_norm _).trans (h (χ * ψ) (Or.inr rfl))
  have hc'' := (re_le_norm _).trans hc'
  rw [hS] at hc''
  rw [hM]
  simp only [p, S, add_re, sub_re] at ha hb hc'' ⊢
  linarith

open Classical in
/-- Deuring–Heilbronn repulsion from local divisor counts and Taylor estimates. Suppose the
radius-three discs centred at `2` for the characters `1` and `ψ`, and centred at `2 + i ρ.im`
for the characters `χ` and `χ ψ`, each contain at most `B` zeros, and that the local Taylor
errors of these four pairs are at most `B / 2^k`. Let `β ≥ 0` be a real zero of a nonprincipal
quadratic character `ψ`, and let `ρ` be a zero of `χ` with `1 / 2 ≤ Re ρ`. Then, with
`C = 2016 (8 B + 2)`, the zero `ρ` is repelled from the line `Re s = 1`:
`log (1 / (C (1 - β))) / C ≤ 1 - Re ρ`. When `χ = ψ`, the zero `ρ = β` may be tested only if it is
multiple. The local estimates refer to the entire functions with the principal pole removed. -/
theorem one_sub_re_ge_of_exceptional_zero_of_taylor_bounds {N : ℕ} [NeZero N]
    (χ ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (hquad : ψ.IsQuadratic)
    {β B : ℝ} (hβ₀ : 0 ≤ β) (hβ : ψ.entireLFunction β = 0)
    {ρ : ℂ} (hρ₀ : 1 / 2 ≤ ρ.re) (hρ : χ.entireLFunction ρ = 0)
    (hmultiple : χ = ψ → ρ = (β : ℂ) → 1 < analyticOrderAt χ.entireLFunction ρ)
    (hcount : ∀ (φ : DirichletCharacter ℂ N) (z : ℂ),
      (z = 2 ∧ (φ = 1 ∨ φ = ψ)) ∨ (z = 2 + (ρ.im : ℂ) * I ∧ (φ = χ ∨ φ = χ * ψ)) →
      ((∑ᶠ w, divisor φ.entireLFunction (closedBall z 3) w : ℤ) : ℝ) ≤ B)
    (htaylor : ∀ (φ : DirichletCharacter ℂ N) (z : ℂ),
      (z = 2 ∧ (φ = 1 ∨ φ = ψ)) ∨ (z = 2 + (ρ.im : ℂ) * I ∧ (φ = χ ∨ φ = χ * ψ)) →
      ∀ k : ℕ, ‖φ.negLogDerivTaylorCoeff k z - (if φ = 1 then ((z - 1) ^ (k + 1))⁻¹ else 0) +
        ∑ᶠ w, (divisor φ.entireLFunction (closedBall z 3) w : ℂ) / (z - w) ^ (k + 1)‖ ≤
          B * (2⁻¹ : ℝ) ^ k) :
    let C := 2016 * (8 * B + 2)
    Real.log (1 / (C * (1 - β))) / C ≤ 1 - ρ.re := by
  have hβ₁ : β < 1 := lt_of_not_ge fun h ↦ ψ.entireLFunction_ne_zero_of_one_le_re
    (by simpa using h) hβ
  have hρ₁ : ρ.re < 1 := lt_of_not_ge fun h ↦ χ.entireLFunction_ne_zero_of_one_le_re h hρ
  let z : ℂ := 2 + (ρ.im : ℂ) * I
  have hz : z.re = 2 := by simp [z]
  have him : z.im = ρ.im := by simp [z]
  have hzρ : z - ρ = ((2 - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hz, him]
  have hρU : ρ ∈ closedBall z 3 := by
    rw [mem_closedBall_iff_norm', hzρ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨M₀, hM₀⟩ := (pairedDivisor 1 ψ 2 β).exists_multiset_count_eq
    (isCompact_closedBall ..) (pairedDivisor_bounds 1 ψ 2 hβ).1
  obtain ⟨M₁, hM₁⟩ := (pairedDivisor χ ψ z β).exists_multiset_count_eq
    (isCompact_closedBall ..) (pairedDivisor_bounds χ ψ z hβ).1
  let M := M₀.map (fun w ↦ (2 - w)⁻¹) + M₁.map (fun w ↦ (z - w)⁻¹)
  have h₀ := pair_card_le 1 ψ 2 hβ M₀ hM₀ (hcount 1 2 (.inl ⟨rfl, .inl rfl⟩))
    (by simpa only [one_mul] using hcount ψ 2 (.inl ⟨rfl, .inr rfl⟩))
  have h₁ := pair_card_le χ ψ z hβ M₁ hM₁ (hcount χ z (.inr ⟨rfl, .inl rfl⟩))
    (hcount (χ * ψ) z (.inr ⟨rfl, .inr rfl⟩))
  have hcard : (M.card : ℝ) ≤ 8 * B + 2 := by
    simp only [M, Multiset.card_add, Multiset.card_map, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) M₀.card]
  have hm : ρ ∈ M₁ := by
    rw [← Multiset.count_pos, ← Int.natCast_pos, hM₁]
    exact pairedDivisor_pos χ ψ hβ hρU hρ hmultiple
  refine Complex.log_one_div_div_le_of_re_sum_pow_le_of_le_half (x := 1 - ρ.re)
    (sub_nonneg.mpr hρ₁.le) (by linarith) hcard ?_ ?_
  · refine ⟨(z - ρ)⁻¹, Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ hm)), ?_⟩
    rw [norm_inv, hzρ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    ring_nf
    exact le_rfl
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
    have hp₀ := pair_taylor_bound 1 ψ hψ hquad (z := 2) (by simp)
      ⟨hβ₀, hβ₁.le⟩ M₀ hM₀ k fun φ hφ ↦
        htaylor φ 2 (.inl ⟨rfl, by simpa only [one_mul] using hφ⟩) k
    have hp₁ := pair_taylor_bound χ ψ hψ hquad hz.ge
      ⟨hβ₀, hβ₁.le⟩ M₁ hM₁ k fun φ hφ ↦ htaylor φ z (.inr ⟨rfl, hφ⟩) k
    have hp := χ.re_add_negLogDerivTaylorCoeff_nonneg ψ
      (MulChar.isQuadratic_iff_forall_im_eq_zero.mp hquad) (s := z) (by rw [hz]; norm_num) k
    simp only [hz, ofReal_ofNat, add_re, one_mul] at hp hp₀ hp₁
    simp only [M, Multiset.map_add, Multiset.map_map, Multiset.sum_add, add_re,
      Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    norm_num [pow_succ] at hp₀ hp₁ ⊢
    linarith only [hp, hp₀, hp₁]

end DirichletCharacter
