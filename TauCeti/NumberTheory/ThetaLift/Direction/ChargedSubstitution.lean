/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.NumberTheory.Padics.Coupling.NormalForm
public import TauCeti.NumberTheory.ThetaLift.Direction.NormBudget
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import TauCeti.RingTheory.MvPowerSeries.Dvd

/-!
# Charged linear substitutions for theta jets

A direction change kills the Frobenius pairings of all nonexempt pairs of blocks modulo `π`.
In an exempt pair, a positive charge on either block supplies a factor of `p`, hence a factor
of `π`. Consequently all the low-degree couplings after substitution are divisible by `π`.
This gives integral coefficients of the substituted, rescaled theta series while retaining
control of the determinant cost of the direction changes.

The charged congruence is the one in `New.dvd_subst_coupling_directionSubst_of_charges`, used
in `New.Parameters.norm_jet_minorProd_le_of_isChargeExponent` in
[grh-lean, `New/Derivatives/Divisibility/Count.lean`][count].

[count]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Divisibility/Count.lean
-/

public section

open Finset MvPowerSeries
open scoped Padic

namespace TauCeti

variable {R Φ ρ n κ : Type*}

/-- At each place and row, replace an entry by the linear combination of the new variables
whose coefficients are the corresponding direction entries, charged by powers of `p`. -/
noncomputable def chargedDirectionSeries [CommSemiring R] [Fintype κ]
    (p : ℕ) (β : Φ → κ → n → R) (w : Φ → ρ → κ → ℕ) (x : Φ × (ρ × n)) :
    MvPowerSeries (Φ × ρ × κ) R :=
  ∑ i, C ((p : R) ^ w x.1 x.2.1 i * β x.1 i x.2.2) * X (x.1, x.2.1, i)

/-- The linear form for one entry, in the variables for its place and row. -/
theorem chargedDirectionSeries_def [CommSemiring R] [Fintype κ]
    (p : ℕ) (β : Φ → κ → n → R) (w : Φ → ρ → κ → ℕ) (x : Φ × (ρ × n)) :
    chargedDirectionSeries p β w x =
      ∑ i, C ((p : R) ^ w x.1 x.2.1 i * β x.1 i x.2.2) * X (x.1, x.2.1, i) := (rfl)

/-- A charged direction has no constant term. -/
@[simp] theorem constantCoeff_chargedDirectionSeries [CommSemiring R] [Fintype κ]
    (p : ℕ) (β : Φ → κ → n → R) (w : Φ → ρ → κ → ℕ) (x : Φ × (ρ × n)) :
    constantCoeff (chargedDirectionSeries p β w x) = 0 := by
  simp [chargedDirectionSeries_def]

/-- Changing coefficients changes only the entries of the direction vectors. -/
@[simp] theorem map_chargedDirectionSeries [CommSemiring R] [Fintype κ]
    {A : Type*} [CommSemiring A] (f : R →+* A)
    (p : ℕ) (β : Φ → κ → n → R) (w : Φ → ρ → κ → ℕ) (x : Φ × (ρ × n)) :
    (chargedDirectionSeries p β w x).map f =
      chargedDirectionSeries p (fun t i a ↦ f (β t i a)) w x := by
  simp [chargedDirectionSeries_def]

/-- The substituted coupling is divisible by `π` if every uncharged pair of directions
at partner places, in the same row, has Frobenius pairing divisible by `π`. The assertion
is modulo a divisor of `p`, not just modulo a maximal ideal. -/
theorem C_dvd_subst_coupling_chargedDirectionSeries [CommRing R]
    [Fintype Φ] [Fintype ρ] [Fintype n] [Fintype κ]
    {p : ℕ} (hp : p.Prime) {π : R} (hπ : π ∣ (p : R))
    (pr : ℕ → Φ → Φ) (e : ℕ) (β : Φ → κ → n → R) (w : Φ → ρ → κ → ℕ)
    (hpair : ∀ t r i j, w t r i = 0 → w (pr e t) r j = 0 →
      π ∣ ∑ a, β t i a ^ p ^ e * β (pr e t) j a) :
    C π ∣ (coupling p pr e : MvPowerSeries (Φ × (ρ × n)) R).subst
      (chargedDirectionSeries p β w) := by
  by_cases hunit : IsUnit π
  · exact (hunit.map C).dvd
  let I : Ideal R := Ideal.span {π}
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hzero (x : R) : q x = 0 ↔ π ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  let : Nontrivial (R ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (fun h ↦ hunit (Ideal.span_singleton_eq_top.mp h))
  have hp₀ : (p : R ⧸ I) = 0 := by rw [← map_natCast q, hzero]; exact hπ
  let : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr hp₀
  let : Fact p.Prime := ⟨hp⟩
  let : ExpChar (MvPowerSeries (Φ × ρ × κ) (R ⧸ I)) p := expChar_of_injective_ringHom C_injective p
  let a (t : Φ) (r : ρ) (i : κ) (k : n) := (p : R ⧸ I) ^ w t r i * q (β t i k)
  have hpair₀ (t : Φ) (r : ρ) (i j : κ) :
      ∑ k, a t r i k ^ p ^ e * a (pr e t) r j k = 0 := by
    by_cases h₁ : w t r i = 0
    · by_cases h₂ : w (pr e t) r j = 0
      · simpa only [a, h₁, h₂, pow_zero, one_mul, map_sum, map_mul, map_pow] using
          (hzero _).mpr (hpair t r i j h₁ h₂)
      · simp [a, zero_pow h₂]
    · simp only [a, hp₀, zero_pow h₁, zero_mul, zero_pow (pow_ne_zero _ hp.ne_zero),
        sum_const_zero]
  -- Group together all entries in the same row before applying the pairing congruence.
  have hrow (t : Φ) (r : ρ) :
      (∑ k : n, ∑ j : κ, ∑ i : κ, (C (a t r i k ^ p ^ e) * X (t, r, i) ^ p ^ e) *
        (C (a (pr e t) r j k) * X (pr e t, r, j)) :
        MvPowerSeries (Φ × ρ × κ) (R ⧸ I)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    calc
      _ = C (∑ k, a t r i k ^ p ^ e * a (pr e t) r j k) *
          (X (t, r, i) ^ p ^ e * X (pr e t, r, j)) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [C.map_mul (a t r i k ^ p ^ e) (a (pr e t) r j k)]
        ac_rfl
      _ = 0 := by simp [hpair₀]
  rw [C_dvd_iff_dvd_coeff]
  intro d
  apply (hzero _).mp
  rw [← coeff_map, map_subst (hasSubst_of_constantCoeff_zero (by simp)), map_coupling]
  simp only [map_chargedDirectionSeries]
  rw [subst_coupling (hasSubst_of_constantCoeff_zero (by simp))]
  have hform (t : Φ) (r : ρ) (k : n) :
      chargedDirectionSeries p (fun t i k ↦ q (β t i k)) w (t, r, k) =
        ∑ i, C (a t r i k) * X (t, r, i) := chargedDirectionSeries_def ..
  simp only [Fintype.sum_prod_type, hform, sum_pow_char_pow p e, mul_pow,
    ← C.map_pow, Finset.sum_mul, Finset.mul_sum, hrow, sum_const_zero, map_zero]

open Matrix

/-- For a series in coupling normal form, choose simultaneous changes of directions so that
scaling by `ϖ` and applying the charged substitution gives integral coefficients through total
degree `B`. The product of the determinants, with the column multiplicities `a`, loses at
most the deduction for exponents in `S` through `p.log B`. The block `none` is the distinguished
height-one block; charges are needed only on the exempt pairs. -/
theorem exists_direction_matrices_with_integral_charged_subst
    {p : ℕ} [Fact p.Prime] {K ι : Type*} [NormedField K] [IsAlgClosed K]
    [Algebra ℚ K] [NormedAlgebra ℚ_[p] K] [Fintype Φ] [Fintype ρ] [Fintype n] [Fintype ι]
    {height : ι → ℕ} {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : K} {l : ℕ → ℕ → K}
    {F : MvPowerSeries (Φ × (ρ × n)) K} (hF : HasNormalForm p S pr ϖ l F)
    (hl : ∀ e ∈ S, ∀ j, ‖l e j‖ ≤ 1) (B : ℕ) (mark : Φ → Bool) (a : Φ → Option ι → ℕ)
    (w : Φ → ρ → Option ι → ℕ)
    (hw : ∀ e ∈ S, e ≤ p.log B → ∀ t r h j,
      DirectionPairExempt (mark t) (mark (pr e t)) h j → w t r h ≠ 0 ∨ w (pr e t) r j ≠ 0) :
    letI : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
    letI := Classical.decPred (· ∈ S)
    let O := (NormedField.valuation (K := K)).valuationSubring
    ∀ {π : O}, π ∣ (p : O) →
      ‖ϖ ^ (p + 1) / p‖ * ‖(π : K)‖ ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) →
      ∀ (Y : ∀ (_ : Φ) (h : Option ι), (Fin (h.elim 1 height) → O) →ₗ[O] (n → O)),
      ∃ g : ∀ (_ : Φ) (h : Option ι), Matrix (Fin (h.elim 1 height)) (Fin (h.elim 1 height)) O,
        (∀ d : (Φ × ρ × (Σ h : Option ι, Fin (h.elim 1 height))) →₀ ℕ, d.degree ≤ B →
          ‖coeff d (F.subst fun x ↦ ϖ • chargedDirectionSeries p
            (fun t (i : Σ h : Option ι, Fin (h.elim 1 height)) k ↦ (Y t i.1 (g t i.1 i.2) k : K))
            (fun t r i ↦ w t r i.1) x)‖ ≤ 1) ∧
        ‖(π : K)‖ ^ (∑ e ∈ (Finset.range (p.log B + 1)).filter (fun e ↦ e ∈ S), ∑ t,
          (directionDeductionCost height (a t) (a (pr e t)) (p ^ e) (mark t) (mark (pr e t)) : ℝ) /
            (p ^ e : ℕ)) ≤ ‖((∏ t, ∏ h, (g t h).det ^ a t h : O) : K)‖ := by
  intro O π hπ hscale Y
  classical
  let : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  let E := (Finset.range (p.log B + 1)).filter (fun e ↦ e ∈ S)
  let v := NormedField.valuation (K := K)
  let l' (e j : ℕ) : K := if e ∈ S then l e j else 0
  have hl' (e j : ℕ) : ‖l' e j‖ ≤ 1 := by
    by_cases he : e ∈ S <;> simp [l', he, hl]
  have hF' : HasNormalForm p S pr ϖ l' F := by
    have heq : (couplingSum p S pr l' : MvPowerSeries (Φ × (ρ × n)) K) =
        couplingSum p S pr l := by simp [couplingSum_def, l']
    simpa only [hasNormalForm_iff, heq] using hF
  have hunit (x : O) : ‖(x : K)‖ ≤ 1 := by
    simpa only [v, NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm] using
      (v.mem_valuationSubring_iff _).mp x.property
  obtain ⟨g, hg, hdet⟩ :=
    v.exists_direction_matrices_with_frobenius_norm_budget Fact.out hπ E pr mark a Y
  refine ⟨g, ?_, ?_⟩
  · intro d hd
    let β (t : Φ) (i : Σ h : Option ι, Fin (h.elim 1 height)) (k : n) := Y t i.1 (g t i.1 i.2) k
    let Z := chargedDirectionSeries p β (fun t r i ↦ w t r i.1)
    have hmap (x : Φ × (ρ × n)) : (Z x).map v.valuationSubring.subtype =
        chargedDirectionSeries p
          (fun t (i : Σ h : Option ι, Fin (h.elim 1 height)) k ↦ (Y t i.1 (g t i.1 i.2) k : K))
          (fun t r i ↦ w t r i.1) x :=
      map_chargedDirectionSeries _ _ _ _ _
    have hZ₀ (x : Φ × (ρ × n)) : constantCoeff (Z x) = 0 := constantCoeff_chargedDirectionSeries ..
    simp only [← hmap]
    apply hF'.norm_coeff_subst_le_one hl' (norm_nonneg _) (hunit π) hscale
      (fun x d' ↦ by rw [coeff_map]; exact hunit _) (fun x ↦ by simp [Z]) _ hd
    intro e he heB d' _
    have hpair (t : Φ) (r : ρ) (i j : Σ h : Option ι, Fin (h.elim 1 height))
        (hi : w t r i.1 = 0) (hj : w (pr e t) r j.1 = 0) :
        π ∣ ∑ k, β t i k ^ p ^ e * β (pr e t) j k := by
      refine hg e (by simp [E, he, heB]) t i.1 j.1 (fun hex ↦ ?_) i.2 j.2
      exact (hw e he heB t r i.1 j.1 hex).elim (fun h ↦ h hi) (fun h ↦ h hj)
    have hdiv := (C_dvd_iff_dvd_coeff _ _).mp
      (C_dvd_subst_coupling_chargedDirectionSeries Fact.out hπ pr e β _ hpair) d'
    obtain ⟨u, hu⟩ := hdiv
    rw [← map_coupling v.valuationSubring.subtype p pr e,
      ← map_subst (hasSubst_of_constantCoeff_zero hZ₀), coeff_map, hu, map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hunit u)
  · simpa only [v, E, NormedField.valuation_apply, coe_nnNorm] using hdet

end TauCeti
