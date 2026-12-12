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
import TauCeti.NumberTheory.Padics.Coupling.LinearSubstitution
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.Topology.Algebra.Valued.NormedValued

/-!
# Charged linear substitutions for theta jets

A direction change kills the Frobenius pairings of all nonexempt pairs of blocks modulo `π`.
In an exempt pair, a positive charge on either block supplies a factor of `p`, hence a factor
of `π`. Consequently all the low-degree couplings after substitution are divisible by `π`.
This gives integral coefficients of the substituted, rescaled theta series while retaining
control of the determinant cost of the direction changes.

The charged congruence is the one in `New.dvd_subst_coupling_directionSubst_of_charges`, used
in `New.Parameters.norm_jet_minorProd_le_of_isChargeExponent` in
[grh-lean, `New/Derivatives/Divisibility/Count.lean`][count]. Its proof writes the charged forms
as a block linear substitution and applies `MvPowerSeries.C_dvd_subst_coupling_of_dvd_pairings`,
following `New.directionSubst` and `New.dvd_subst_coupling_directionSubst` in the same file and
TauCetiProject/TauCeti#48621 by sqrt-of-2.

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
  classical
  -- The entry at row `(t, r, k)` and column `(t', r', i)` vanishes unless `t' = t`, `r' = r`.
  let A : Matrix (Φ × (ρ × n)) (Φ × ρ × κ) R := Matrix.of fun x y ↦
    if y.1 = x.1 ∧ y.2.1 = x.2.1 then (p : R) ^ w x.1 x.2.1 y.2.2 * β x.1 y.2.2 x.2.2 else 0
  have hrow (x : Φ × (ρ × n)) :
      chargedDirectionSeries p β w x = (A.toMvPolynomial x : MvPowerSeries (Φ × ρ × κ) R) := by
    rw [chargedDirectionSeries_def, Matrix.coe_toMvPolynomial_eq_sum]
    simp only [A, Matrix.of_apply, Fintype.sum_prod_type, ite_and, apply_ite C, map_zero,
      ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [show chargedDirectionSeries p β w = _ from funext hrow]
  refine C_dvd_subst_coupling_of_dvd_pairings hp hπ pr e A ?_
  rintro ⟨τ, r, i⟩ ⟨σ, s, j⟩
  have hq : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  -- Only the summands at place `τ` and row `r` survive, and only for partner place `σ = pr e τ`.
  have hsum : ∑ x : Φ × (ρ × n), A x (τ, r, i) ^ p ^ e * A (pr e x.1, x.2) (σ, s, j) =
      if σ = pr e τ ∧ r = s then ∑ k, ((p : R) ^ w τ s i * β τ i k) ^ p ^ e *
        ((p : R) ^ w (pr e τ) s j * β (pr e τ) j k) else 0 := by
    simp only [A, Matrix.of_apply, Fintype.sum_prod_type, ite_and, ite_pow, zero_pow hq,
      ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    -- Only the place `x = τ` contributes to the remaining sum over places.
    rw [Finset.sum_eq_single τ (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
    simp
  rw [hsum]
  split_ifs with h
  swap
  · exact dvd_zero _
  obtain ⟨rfl, rfl⟩ := h
  by_cases hi : w τ r i = 0
  · by_cases hj : w (pr e τ) r j = 0
    · simpa only [hi, hj, pow_zero, one_mul] using hpair τ r i j hi hj
    exact Finset.dvd_sum fun k _ ↦
      ((hπ.trans (dvd_pow_self _ hj)).mul_right _).mul_left _
  exact Finset.dvd_sum fun k _ ↦
    (dvd_pow ((hπ.trans (dvd_pow_self _ hi)).mul_right _) hq).mul_right _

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
  have hnorm (x : O) : ‖(x : K)‖ ≤ 1 :=
    (Valuation.valuationSubring.integers v).norm_algebraMap_le_one x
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
    apply hF'.norm_coeff_subst_le_one hl' (norm_nonneg _) (hnorm π) hscale
      (fun x d' ↦ by rw [coeff_map]; exact hnorm _) (fun x ↦ by simp [Z]) _ hd
    intro e he heB d' _
    have hpair (t : Φ) (r : ρ) (i j : Σ h : Option ι, Fin (h.elim 1 height))
        (hi : w t r i.1 = 0) (hj : w (pr e t) r j.1 = 0) :
        π ∣ ∑ k, β t i k ^ p ^ e * β (pr e t) j k := by
      have hne (hex : DirectionPairExempt (mark t) (mark (pr e t)) i.1 j.1) : False :=
        (hw e he heB t r i.1 j.1 hex).elim (fun h ↦ h hi) (fun h ↦ h hj)
      simpa only [β, dotProduct] using hg e (by simp [E, he, heB]) t i.1 j.1 hne i.2 j.2
    rw [← map_coupling v.valuationSubring.subtype p pr e,
      ← map_subst (hasSubst_of_constantCoeff_zero hZ₀)]
    exact norm_coeff_map_le_of_C_dvd v.valuationSubring.subtype hnorm
      (C_dvd_subst_coupling_chargedDirectionSeries Fact.out hπ pr e β _ hpair) d'
  · simpa only [v, E, NormedField.valuation_apply, coe_nnNorm] using hdet

end TauCeti
