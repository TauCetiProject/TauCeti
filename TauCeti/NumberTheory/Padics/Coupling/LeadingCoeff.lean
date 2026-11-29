/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.Derivative
public import TauCeti.NumberTheory.Padics.Coupling.SelectedExponents
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.RingTheory.MvPowerSeries.LeadingCoeffNorm

/-!
# Leading coefficients of products of coupling derivatives

When selected couplings uniquely minimize the exponent at their partners, each selected
partial derivative starts, modulo `p` and in the selected source variables, with the associated
pure power. The product has a unit coefficient at the sum of those degrees when the selected
coupling coefficients are units. This identifies the term in the derivative of an exponential
in which every differentiation hits the exponent separately.

The choice of monomials is from `New.IsCouplingFamily.norm_coeff_pairExponent` in
`grh/src/New/Derivatives/Sharpness/Couplings.lean` of lsernau/grh-lean (commit `72fead1`).
-/

public section

open Finsupp MvPowerSeries

namespace TauCeti.IsCouplingFamily

-- Keep only selected source variables; other couplings of the same partner are then invisible.
private theorem norm_coeff_killCompl_pderiv_sub_monomial_le
    {K Φ c ι : Type*} [NormedCommRing K] [NormOneClass K] [IsUltrametricDist K]
    [Fintype Φ] [Fintype c] {p : ℕ} (hp : 1 < p) {S : Set ℕ} (hS : 0 ∉ S)
    {pr : ℕ → Φ → Φ} (E : ι ↪ Φ × c) {e : ι → ℕ}
    (h : IsCouplingFamily S (fun k i ↦ (pr k (E i).1, (E i).2)) e)
    {l : ℕ → ℕ → K} (hl : ∀ k j, ‖l k j‖ ≤ 1)
    (i : ι) (d : ι →₀ ℕ) (hd : d.degree ≤ p ^ e i) :
    ‖coeff d (killCompl E (pderiv (pr (e i) (E i).1, (E i).2) (couplingSum p S pr l))) -
      coeff d (monomial (single i (p ^ e i)) (l (e i) 0))‖ ≤ ‖(p : K)‖ := by
  classical
  rw [coeff_killCompl, coeff_monomial]
  split_ifs with heq
  · rw [heq, embDomain_single]
    exact norm_coeff_pderiv_couplingSum_sub_le_of_mem hp hS hl (h.mem i) (E i)
  · rw [sub_zero]
    by_contra! hlarge
    obtain ⟨k, hk, x, hx, hdx⟩ := exists_eq_single_of_norm_lt_norm_coeff_pderiv hp hS hl hlarge
    obtain ⟨j, hdj, rfl⟩ := single_of_embDomain_single d E x _ (pow_ne_zero _ (by omega)) hdx
    have hk' : k ≤ e i := by
      rw [hdj, degree_single] at hd
      by_contra! hlt
      exact (Nat.pow_lt_pow_right hp hlt).not_ge hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.eq_of_exponent_le hk hk' hx)
    exact heq hdj

/-- In the product of the selected partner derivatives of the coupling series, taken with
multiplicities `j`, the coefficient of the product of the selected pure powers has norm one.
Multiplying by a series `U` with integral coefficients and a unit constant term leaves this
norm unchanged. The lowest-exponent condition is only required among the sources in `E`. -/
theorem norm_coeff_prod_pderiv_couplingSum {K Φ c ι : Type*} [NormedCommRing K]
    [NormMulClass K] [IsUltrametricDist K] [Fintype Φ] [Fintype c] [Fintype ι]
    {p : ℕ} {S : Set ℕ} {pr : ℕ → Φ → Φ} {E : ι ↪ Φ × c} {e : ι → ℕ}
    (h : IsCouplingFamily S (fun k i ↦ (pr k (E i).1, (E i).2)) e)
    (hp : 1 < p) (hpK : ‖(p : K)‖ < 1) (hS : 0 ∉ S)
    {l : ℕ → ℕ → K} (hl : ∀ k j, ‖l k j‖ ≤ 1)
    (j : ι → ℕ) (hl₀ : ∀ i, j i ≠ 0 → ‖l (e i) 0‖ = 1)
    {U : MvPowerSeries (Φ × c) K} (hU : ∀ d, ‖coeff d U‖ ≤ 1)
    (hU₀ : ‖constantCoeff U‖ = 1) :
    ‖coeff ((∑ i, single i (p ^ e i * j i)).embDomain E)
      (U * ∏ i, (pderiv (pr (e i) (E i).1, (E i).2) (couplingSum p S pr l)) ^ j i)‖ = 1 := by
  classical
  let : NormOneClass K := ⟨by simpa [hU₀] using (norm_mul (1 : K) (constantCoeff U)).symm⟩
  let G (i : ι) := pderiv (pr (e i) (E i).1, (E i).2) (couplingSum p S pr l)
  let a (i : ι) : ι →₀ ℕ := single i (p ^ e i)
  let T := Σ i, Fin (j i)
  have hdegree : (∑ t : T, a t.1) = ∑ i, single i (p ^ e i * j i) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, a]
    ext x
    by_cases hx : i = x <;> simp [hx, mul_comm]
  have hprod : (∏ t : T, killCompl E (G t.1)) = ∏ i, (killCompl E (G i)) ^ j i := by
    simp [T, Fintype.prod_sigma]
  have hΞ (d : Φ × c →₀ ℕ) : ‖coeff d (couplingSum p S pr l)‖ ≤ 1 := by
    simpa only [subst_self, id_eq] using norm_coeff_subst_couplingSum_le hp zero_le_one le_rfl hl
      (Z := X) constantCoeff_X (fun k _ _ t _ ↦ by
        simpa only [subst_self, id_eq] using norm_coeff_coupling_le_one (K := K) (c := c)
          (p := p) (pr := pr) k t) (d := d) le_rfl
  have hG (t : T) (d : ι →₀ ℕ) : ‖coeff d (killCompl E (G t.1))‖ ≤ 1 := by
    rw [coeff_killCompl]
    exact norm_coeff_pderiv_le hΞ _ _
  have happrox (d : ι →₀ ℕ) := norm_coeff_prod_sub_monomial_le (Finset.univ : Finset T)
    (f := fun t ↦ killCompl E (G t.1)) (a := fun t ↦ a t.1) (c := fun t ↦ l (e t.1) 0)
    (fun t _ ↦ hG t) (fun t _ ↦ hl _ _) (norm_nonneg (p : K))
    (fun t _ d hd ↦ norm_coeff_killCompl_pderiv_sub_monomial_le hp hS E h hl t.1 d
      (by simpa only [a, degree_single] using hd)) (d := d)
  have hUapprox (d : ι →₀ ℕ) (hd : d.degree ≤ (0 : ι →₀ ℕ).degree) :
      ‖coeff d (killCompl E U) - coeff d (monomial 0 (constantCoeff U))‖ ≤ ‖(p : K)‖ := by
    have hd₀ : d = 0 := (degree_eq_zero_iff d).mp (by simpa using hd)
    subst d
    simp [coeff_killCompl, ← coeff_zero_eq_constantCoeff, coeff_zero_C]
  have hbound (d : ι →₀ ℕ) : ‖coeff d (∏ t : T, killCompl E (G t.1))‖ ≤ 1 := by
    simpa using norm_coeff_prod_le_prod_pow (s := fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      Finset.univ (fun t _ u ↦ by simpa using hG t u) d
  have hcoef := norm_coeff_mul_sub_monomial_le
    (fun d ↦ by rw [coeff_killCompl]; exact hU _) hbound hU₀.le
    hUapprox happrox
    (d := 0 + ∑ t : T, a t.1) le_rfl
  rw [zero_add, coeff_monomial, ite_eq_left rfl, hdegree, hprod] at hcoef
  rw [← coeff_killCompl, map_mul, map_prod]
  simp_rw [map_pow]
  have hunit : ‖constantCoeff U * ∏ t : T, l (e t.1) 0‖ = 1 := by
    rw [norm_mul, hU₀, one_mul, norm_prod]
    exact Finset.prod_eq_one fun t _ ↦ hl₀ t.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt t.2.isLt))
  have hsmall := hcoef.trans_lt (hpK.trans_eq hunit.symm)
  rw [norm_sub_rev] at hsmall
  exact (IsUltrametricDist.norm_eq_of_norm_sub_lt_left hsmall).symm.trans hunit

end TauCeti.IsCouplingFamily
