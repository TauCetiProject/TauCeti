/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.NumberTheory.Padics.Coupling.NormalForm
public import TauCeti.NumberTheory.ThetaLift.Direction.NormBudget
import Mathlib.Data.Matrix.Block
import TauCeti.NumberTheory.Padics.Coupling.LinearSubstitution
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.NormCoeff
import TauCeti.Topology.Algebra.Valued.NormedValued

/-!
# Charged linear substitutions for theta jets

A direction change kills the Frobenius pairings of all nonexempt pairs of blocks modulo `π`.
In an exempt pair, a positive charge on either block supplies a factor of `p`, hence a factor
of `π`. Consequently all the low-degree couplings after substitution are divisible by `π`.
This gives integral coefficients of the substituted, rescaled theta series while retaining
control of the determinant cost of the direction changes.

The charged matrix and pairing reduction adapt `New.directionSubst` and
`New.dvd_subst_coupling_directionSubst`. The charged congruence is the one in
`New.dvd_subst_coupling_directionSubst_of_charges`, used
in `New.Parameters.norm_jet_minorProd_le_of_isChargeExponent` in
[grh-lean, `New/Derivatives/Divisibility/Count.lean`][count].

[count]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Divisibility/Count.lean
-/

public section

open Finset MvPowerSeries
open scoped Padic

namespace TauCeti

section ChargedMatrix

variable {Φ ρ κ ι R : Type*} [DecidableEq Φ] [DecidableEq ρ] [Semiring R]

/-- The rectangular substitution matrix for a family of directions `b`. The form at place `τ`,
row `r` and original coordinate `a` uses only variables in the same place and row. Its coefficient
at direction `i` is `p ^ (w τ r i)` times the `a`-coordinate of that direction. -/
def chargedDirectionMatrix (p : ℕ) (w : Φ → ρ → ι → ℕ) (b : Φ → ι → κ → R) :
    Matrix (Φ × (ρ × κ)) (Φ × (ρ × ι)) R :=
  (Matrix.blockDiagonal (fun tr : Φ × ρ ↦
    Matrix.of fun (a : κ) (i : ι) ↦ (p : R) ^ w tr.1 tr.2 i * b tr.1 i a)).submatrix
      (fun x ↦ (x.2.2, (x.1, x.2.1))) (fun y ↦ (y.2.2, (y.1, y.2.1)))

/-- The entry of the charged direction substitution vanishes off its place and row. -/
@[simp] theorem chargedDirectionMatrix_apply (p : ℕ) (w : Φ → ρ → ι → ℕ)
    (b : Φ → ι → κ → R) (x : Φ × (ρ × κ)) (y : Φ × (ρ × ι)) :
    chargedDirectionMatrix p w b x y = if x.1 = y.1 ∧ x.2.1 = y.2.1 then
      (p : R) ^ w x.1 x.2.1 y.2.2 * b x.1 y.2.2 x.2.2 else 0 := by
  simp only [chargedDirectionMatrix, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
    Prod.mk.injEq, Matrix.of_apply]

/-- A row of the charged matrix is a linear form in only the directions of its place and row. -/
theorem chargedDirectionMatrix_toMvPolynomial {R : Type*} [CommSemiring R]
    [Fintype Φ] [Fintype ρ] [Fintype ι] (p : ℕ) (w : Φ → ρ → ι → ℕ)
    (b : Φ → ι → κ → R) (τ : Φ) (r : ρ) (a : κ) :
    (chargedDirectionMatrix p w b).toMvPolynomial (τ, r, a) =
      ∑ i, ((p : R) ^ w τ r i * b τ i a) • MvPolynomial.X (τ, r, i) := by
  rw [Matrix.toMvPolynomial_eq_sum_smul_X]
  simp only [Fintype.sum_prod_type, chargedDirectionMatrix_apply, ite_and, ite_smul, zero_smul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A row of the transpose is the original-coordinate direction form scaled by its charge. -/
theorem chargedDirectionMatrix_transpose_toMvPolynomial {R : Type*} [CommSemiring R]
    [Fintype Φ] [Fintype ρ] [Fintype κ] (p : ℕ) (w : Φ → ρ → ι → ℕ)
    (b : Φ → ι → κ → R) (τ : Φ) (r : ρ) (i : ι) :
    (chargedDirectionMatrix p w b).transpose.toMvPolynomial (τ, r, i) =
      (p : R) ^ w τ r i • ∑ a, b τ i a • MvPolynomial.X (τ, r, a) := by
  rw [Matrix.toMvPolynomial_eq_sum_smul_X, Finset.smul_sum]
  simp only [Fintype.sum_prod_type, Matrix.transpose_apply, chargedDirectionMatrix_apply,
    ite_and, ite_smul, zero_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_smul]

end ChargedMatrix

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

/-- For finitely many places and rows, the charged series family consists of the row polynomials
of the charged matrix, viewed as power series. -/
theorem chargedDirectionSeries_eq_toMvPolynomial [CommSemiring R]
    [Fintype Φ] [Fintype ρ] [Fintype κ] [DecidableEq Φ] [DecidableEq ρ]
    (p : ℕ) (β : Φ → κ → n → R) (w : Φ → ρ → κ → ℕ) :
    chargedDirectionSeries p β w = fun x ↦
      ((chargedDirectionMatrix p w β).toMvPolynomial x : MvPowerSeries (Φ × ρ × κ) R) := by
  funext x
  rcases x with ⟨t, r, k⟩
  rw [chargedDirectionSeries_def, chargedDirectionMatrix_toMvPolynomial,
    MvPolynomial.coe_sum_smul_X]

/-- Contracting two charged columns with a partner rule gives zero outside paired blocks,
and the product of their charge factors times the direction pairing inside paired blocks. -/
private theorem chargedDirectionMatrix_pairing {Φ ρ κ ι R : Type*}
    [Fintype Φ] [Fintype ρ] [Fintype κ] [DecidableEq Φ] [DecidableEq ρ] [CommSemiring R]
    (p n : ℕ) (hn : n ≠ 0) (pr : Φ → Φ) (w : Φ → ρ → ι → ℕ) (b : Φ → ι → κ → R)
    (τ σ : Φ) (r s : ρ) (i j : ι) :
    (∑ x : Φ × (ρ × κ), chargedDirectionMatrix p w b x (τ, r, i) ^ n *
      chargedDirectionMatrix p w b (pr x.1, x.2) (σ, s, j)) =
      if pr τ = σ ∧ r = s then
        (((p : R) ^ w τ r i) ^ n * (p : R) ^ w (pr τ) r j) *
          ∑ a, b τ i a ^ n * b (pr τ) j a else 0 := by
  classical
  simp only [Fintype.sum_prod_type, chargedDirectionMatrix_apply]
  -- Only the source block `(τ,r)` contributes, and the partner must be `(σ,s)`.
  simp only [ite_pow, zero_pow (hn), ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, ite_and, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  by_cases h : pr τ = σ ∧ r = s
  · obtain ⟨rfl, rfl⟩ := h
    simp only [eq_self, ite_true, mul_pow]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  · rcases not_and_or.mp h with h₁ | h₂
    · simp [h₁]
    · simp [h₂]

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
  rw [chargedDirectionSeries_eq_toMvPolynomial]
  apply C_dvd_subst_coupling_of_dvd_pairings hp hπ
  rintro ⟨τ, r, i⟩ ⟨σ, s, j⟩
  rw [chargedDirectionMatrix_pairing p (p ^ e) (pow_ne_zero _ hp.ne_zero)]
  split_ifs
  · by_cases hi : w τ r i = 0
    · by_cases hj : w (pr e τ) r j = 0
      · exact (hpair τ r i j hi hj).mul_left _
      · exact ((hπ.trans (dvd_pow_self _ hj)).mul_left _).mul_right _
    · exact (((hπ.trans (dvd_pow_self _ hi)).trans
        (dvd_pow_self _ (pow_ne_zero _ hp.ne_zero))).mul_right _).mul_right _
  · exact dvd_zero _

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
    have hdiv := C_dvd_subst_coupling_chargedDirectionSeries Fact.out hπ pr e β _ hpair
    rw [← map_coupling v.valuationSubring.subtype p pr e,
      ← map_subst (hasSubst_of_constantCoeff_zero hZ₀)]
    exact norm_coeff_map_le_of_C_dvd v.valuationSubring.subtype hnorm hdiv d'
  · simpa only [v, E, NormedField.valuation_apply, coe_nnNorm] using hdet

end TauCeti
