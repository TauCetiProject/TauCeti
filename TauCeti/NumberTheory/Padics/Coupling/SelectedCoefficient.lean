/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.Degrees
public import TauCeti.NumberTheory.Padics.Coupling.Derivative
public import TauCeti.NumberTheory.Padics.Coupling.SelectedExponents
public import TauCeti.RingTheory.MvPowerSeries.LowestTerm
public import TauCeti.Analysis.Normed.Ring.UnitBall
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Data.Finsupp.Single

/-!
# Leading coefficients of products of coupling derivatives

Each selected coupling must have the unique lowest admissible exponent among all couplings
from the selected source set into its partner. Assume `1 < p`, `‖(p : K)‖ < 1` and positive
admissible exponents. Differentiate the coupling series at the selected partners, multiply
the derivatives with arbitrary multiplicities, and multiply by an integral series. At
`couplingSourceDegree`, reduction to the residue field gives the product of the selected
coefficients raised to their multiplicities and the constant term of the integral series.
This coefficient is a unit exactly when all factors occurring in this product are units.

The derivative calculation and its product form adapt
`New.IsCouplingFamily.isLowestTerm_pderiv_couplingSum` and
`New.IsCouplingFamily.norm_coeff_powerDegree` from
[`Couplings.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Sharpness/Couplings.lean#L194-L270)
in `grh-lean` (Apache 2.0, copyright 2026 Anthropic, PBC).
-/

public section

open MvPowerSeries Finsupp IsLocalRing
namespace TauCeti.IsCouplingFamily

variable {K Φ c : Type*} [NormedField K] [IsUltrametricDist K] [Fintype Φ] [Fintype c]
  {p : ℕ} {S : Set ℕ} {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → Subring.unitClosedBall K}

/-- After setting the unselected source variables to zero and reducing modulo the maximal
ideal, the derivative at a selected partner has the selected pure power, with the residue of
`l (e i) 0` as its coefficient, as a lowest-term witness. This is a genuine leading term exactly
when that residue is nonzero. -/
theorem isLowestTerm_rescale_map_pderiv_couplingSum
    (hp : 1 < p) (hpK : ‖(p : K)‖ < 1) (hS : 0 ∉ S)
    (s : Finset Φ) {e : s → ℕ}
    (he : IsCouplingFamily S (fun k (i : s) ↦ pr k i) e)
    (i : s) (b : c) [DecidableEq Φ] :
    IsLowestTerm 1 (rescale (fun x : Φ × c ↦ if x.1 ∈ s then 1 else 0)
      ((pderiv (pr (e i) i, b) (couplingSum p S pr l)).map (residue (Subring.unitClosedBall K))))
      (single (i.val, b) (p ^ e i)) (residue _ (l (e i) 0)) := by
  classical
  have hl (a j : ℕ) : ‖l a j‖ ≤ 1 :=
    (Subring.mem_unitClosedBall (x := (l a j : K))).mp (l a j).property
  have hred {z : Subring.unitClosedBall K} (hz : ‖z‖ ≤ ‖(p : K)‖) : residue _ z = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, maximalIdeal_unitClosedBall, mem_unitBallIdeal]
    exact hz.trans_lt hpK
  rw [isLowestTerm_iff]
  intro d hd
  rw [coeff_rescale, coeff_map]
  by_cases hd' : d = single (i.val, b) (p ^ e i)
  · subst d
    rw [coeff_monomial_same]
    have h := norm_coeff_pderiv_couplingSum_sub_le_of_mem (pr := pr) hp hS hl (he.mem i) (i.val, b)
    have hres := hred h
    rw [map_sub, sub_eq_zero] at hres
    simp [hres, i.property]
  rw [coeff_monomial_ne hd']
  by_contra hne
  have hres := right_ne_zero_of_mul hne
  have hlarge := lt_of_not_ge fun hsmall ↦ hres (hred hsmall)
  obtain ⟨k, hk, ⟨x, b'⟩, hpr, rfl⟩ :=
    exists_eq_single_of_norm_lt_norm_coeff_pderiv hp hS hl hlarge
  have hx : x ∈ s := by
    by_contra h
    simp [h, (zero_lt_one.trans hp).ne'] at hne
  have hle : k ≤ e i := by
    simpa [Finsupp.weight_single, Nat.pow_le_pow_iff_right hp] using hd
  have hki := he.eq_of_exponent_le hk hle (j := ⟨x, hx⟩) (congrArg Prod.fst hpr)
  obtain rfl : x = i.val := congrArg (fun t ↦ (t.1 : Φ)) hki
  obtain rfl : k = e i := congrArg Prod.snd hki
  exact hd' (congrArg (fun t ↦ single (i.val, t) (p ^ e i)) (congrArg Prod.snd hpr))

/-- The selected coefficient of the product of the coupling derivatives, with arbitrary
multiplicities, reduces to the product of the leading coefficients. An integral factor only
contributes its constant term. -/
theorem residue_coeff_mul_prod_pderiv_couplingSum (hp : 1 < p) (hpK : ‖(p : K)‖ < 1)
    (hS : 0 ∉ S) (s : Finset Φ) {e : s → ℕ}
    (he : IsCouplingFamily S (fun k (i : s) ↦ pr k i) e)
    (b : c) (j : s → ℕ) (U : MvPowerSeries (Φ × c) (Subring.unitClosedBall K)) :
    residue _ (coeff (couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j)
      (U * ∏ i : s, pderiv (pr (e i) i, b) (couplingSum p S pr l) ^ j i)) =
      residue _ (constantCoeff U) * ∏ i : s, residue _ (l (e i) 0) ^ j i := by
  classical
  rw [couplingSourceDegree_def]
  let A := Subring.unitClosedBall K
  let f := residue A
  let r (x : Φ × c) : ResidueField A := if x.1 ∈ s then 1 else 0
  let D (i : s) := pderiv (pr (e i) i, b) (couplingSum p S pr l)
  let m (i : s) := single (i.val, b) (p ^ e i)
  have hU : IsLowestTerm 1 (rescale r (U.map f)) 0 (f (constantCoeff U)) := by
    rw [isLowestTerm_iff]
    intro d hd
    have : d = 0 := by
      simpa [Finsupp.degree_eq_weight_one, ← Pi.one_def, ← Finsupp.degree_eq_zero_iff] using hd
    subst d
    simp [coeff_rescale, coeff_map, coeff_zero_eq_constantCoeff_apply]
  have hP : IsLowestTerm 1 (∏ i : s, rescale r ((D i).map f) ^ j i)
      (∑ i : s, j i • m i) (∏ i : s, f (l (e i) 0) ^ j i) :=
    IsLowestTerm.prod fun i _ ↦ (he.isLowestTerm_rescale_map_pderiv_couplingSum
      (l := l) hp hpK hS s i b).pow (j i)
  have hc := (hU.mul hP).coeff_eq
  rw [zero_add] at hc
  have hr : (∑ i : s, j i • m i).prod (fun x n ↦ r x ^ n) = 1 := by
    simp only [m, Finsupp.smul_single, smul_eq_mul]
    rw [prod_finsetSum_single_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp [r]
  simpa only [D, ← map_pow, ← map_prod, ← map_mul, coeff_rescale, hr, one_mul, coeff_map] using hc

/-- The selected coefficient is a unit exactly when the integral factor has unit constant
term and every leading coefficient occurring with positive multiplicity is a unit. -/
theorem isUnit_coeff_mul_prod_pderiv_couplingSum_iff (hp : 1 < p) (hpK : ‖(p : K)‖ < 1)
    (hS : 0 ∉ S) (s : Finset Φ) {e : s → ℕ}
    (he : IsCouplingFamily S (fun k (i : s) ↦ pr k i) e)
    (b : c) (j : s → ℕ) (U : MvPowerSeries (Φ × c) (Subring.unitClosedBall K)) :
    IsUnit (coeff (couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j)
      (U * ∏ i : s, pderiv (pr (e i) i, b) (couplingSum p S pr l) ^ j i)) ↔
      IsUnit (constantCoeff U) ∧ ∀ i : s, j i ≠ 0 → IsUnit (l (e i) 0) := by
  rw [← residue_ne_zero_iff_isUnit, he.residue_coeff_mul_prod_pderiv_couplingSum hp hpK hS s b j U]
  simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies,
    residue_ne_zero_iff_isUnit]
  apply and_congr_right' (forall_congr' fun i ↦ ?_)
  by_cases hi : j i = 0
  · simp [hi]
  · rw [pow_ne_zero_iff hi, residue_ne_zero_iff_isUnit]
    simp only [ne_eq, hi, not_false_eq_true, true_implies]

end TauCeti.IsCouplingFamily
