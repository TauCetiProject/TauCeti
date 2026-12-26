/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TauCeti.NumberTheory.ThetaLift.StepWeights
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise
import TauCeti.NumberTheory.NumberField.Units.Torsion.Basic

/-!
# Correcting step weights on roots of unity

When the product of the embeddings is trivial on roots of unity, adding a common integer to
all weights preserves the unit condition. The remaining discrepancy can be removed at one
thick place: its embedding maps a generator of the roots of unity to an element of the same
order. The correction is a unique residue, independent of the step.

This construction follows Levent Alpöge's `UpperTheory.MUQ` in
`Development/AutomorphicArithmetic/WeightCongruences/ProdNegOneZpow.lean` of the
[published formalization](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005).
-/

public section

open Finset NumberField.Units

namespace TauCeti.ThetaRow

/-- In a product of embedded integral powers over the places, a common shift cancels when
all embeddings multiply to one. The correction at the chosen thick place is then the only
factor that changes the product of the initial nodes. -/
private theorem prod_stepWeight_initialNode_eq_mul {K L ι : Type*} [Field K] [Field L]
    [DecidableEq ι] {P : Finset ι} {τ₀ : ι} (hτ₀ : τ₀ ∈ P) (σ : ι → K →+* L)
    {tops thick : Set ι} (htop : τ₀ ∉ tops) (hthick : τ₀ ∈ thick)
    (bottom : ι → ℤ) (offset b w : ℝ) (s i : ℕ) (h : ℤ) {z : K}
    (hprod : ∏ τ ∈ P, σ τ z = 1) :
    let v := initialNode tops thick bottom (fun _ ↦ 0) offset b w
    (∏ τ ∈ P, σ τ z ^ stepWeight
      (initialNode tops thick bottom (Function.update (fun _ ↦ 0) τ₀ s) offset b w τ) h i) =
      (∏ τ ∈ P, σ τ z ^ v τ) * σ τ₀ z ^ s := by
  intro v
  have hnode (τ : ι) :
      initialNode tops thick bottom (Function.update (fun _ ↦ 0) τ₀ s) offset b w τ =
        Function.update v τ₀ (v τ₀ + (s : ℤ)) τ := by
    by_cases hτ : τ = τ₀
    · subst τ
      simp [v, htop, hthick]
    · by_cases ht : τ ∈ tops
      · simp [v, ht, Function.update_of_ne hτ]
      · by_cases hh : τ ∈ thick <;> simp [v, ht, hh, Function.update_of_ne hτ]
  have hz : z ≠ 0 := by
    rintro rfl
    simpa only [map_zero, zero_ne_one] using (prod_eq_zero hτ₀ (map_zero (σ τ₀))).symm.trans hprod
  have hne (τ : ι) : σ τ z ≠ 0 := (map_ne_zero (σ τ)).2 hz
  have hupdate (τ : ι) :
      σ τ z ^ Function.update v τ₀ (v τ₀ + (s : ℤ)) τ =
        Function.update (fun ρ ↦ σ ρ z ^ v ρ) τ₀ (σ τ₀ z ^ v τ₀ * σ τ₀ z ^ s) τ := by
    by_cases hτ : τ = τ₀
    · subst τ
      simp [zpow_add₀ (hne τ₀)]
    · simp [Function.update_of_ne hτ]
  have hstep (τ : ι) : σ τ z ^ stepWeight
      (initialNode tops thick bottom (Function.update (fun _ ↦ 0) τ₀ s) offset b w τ) h i =
      (σ τ z ^ Function.update v τ₀ (v τ₀ + (s : ℤ)) τ) * σ τ z ^ (2 * h * (i : ℤ) + h) := by
    rw [stepWeight_def, primedNode_def, hnode, add_assoc, zpow_add₀ (hne τ)]
  simp_rw [hstep, hupdate]
  rw [prod_mul_distrib, prod_zpow, hprod, one_zpow, mul_one]
  exact prod_update_mul_of_mem hτ₀ _ _

/-- One thick place suffices to enforce the unit condition for every step. If the unweighted
product of the embeddings is one on roots of unity, there is a unique correction in
`[0, torsionOrder K)` at the chosen non-top thick place such that every step-weighted product
is one on every root of unity. No bounds on the base weights or half-spacing are needed. -/
theorem existsUnique_thick_place_unit_correction {K L ι : Type*} [Field K] [Field L]
    [NumberField K] [DecidableEq ι] {P : Finset ι} {τ₀ : ι} (hτ₀ : τ₀ ∈ P)
    (σ : ι → K →+* L) {tops thick : Set ι} (htop : τ₀ ∉ tops) (hthick : τ₀ ∈ thick)
    (bottom : ι → ℤ) (offset b w : ℝ) (h : ℤ) {m : ℕ} (hm : 0 < m)
    (hprod : ∀ z : K, IsOfFinOrder z → ∏ τ ∈ P, σ τ z = 1) :
    ∃! s : ℕ, s < torsionOrder K ∧ ∀ (i : Fin m) (z : K), IsOfFinOrder z →
      ∏ τ ∈ P, σ τ z ^ stepWeight
        (initialNode tops thick bottom (Function.update (fun _ ↦ 0) τ₀ s) offset b w τ) h i =
        1 := by
  obtain ⟨ζ, hζ⟩ := NumberField.Units.exists_isPrimitiveRoot_torsionOrder (K := K)
  have hζfin := hζ.isOfFinOrder (torsionOrder_ne_zero K)
  have pow_zpow_swap (a : L) (j : ℕ) (n : ℤ) : (a ^ j) ^ n = (a ^ n) ^ j := by
    simpa only [zpow_natCast] using zpow_comm a (j : ℤ) n
  -- The uncorrected product is itself a root of unity of order dividing `torsionOrder K`.
  let C := ∏ τ ∈ P, σ τ ζ ^ initialNode tops thick bottom (fun _ ↦ 0) offset b w τ
  have hC : C ^ torsionOrder K = 1 := by
    dsimp only [C]
    rw [← prod_pow]
    simp_rw [← pow_zpow_swap, ← map_pow, hζ.pow_eq_one, map_one, one_zpow, prod_const_one]
  have hC₀ : C ≠ 0 := (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, torsionOrder_pos K, hC⟩).isUnit.ne_zero
  have hσ := hζ.map_of_injective (σ τ₀).injective
  obtain ⟨s, hs, hsC⟩ := hσ.eq_pow_of_pow_eq_one (by rw [inv_pow, hC, inv_one] :
    C⁻¹ ^ torsionOrder K = 1)
  refine ⟨s, ⟨hs, fun i z hz ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have ho : orderOf z ≠ 0 := hz.orderOf_pos.ne'
    let : NeZero (orderOf z) := ⟨ho⟩
    have hzpow : z ^ torsionOrder K = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.orderOf z))
    obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hzpow
    have he := prod_stepWeight_initialNode_eq_mul hτ₀ σ htop hthick bottom offset b w s i h
      (hprod ζ hζfin)
    simp_rw [map_pow, pow_zpow_swap, prod_pow]
    rw [he]
    have hcorrected : C * σ τ₀ ζ ^ s = 1 := by rw [hsC, mul_inv_cancel₀ hC₀]
    simpa only [C, one_pow] using congrArg (· ^ j) hcorrected
  · have he := prod_stepWeight_initialNode_eq_mul hτ₀ σ htop hthick bottom offset b w t 0 h
      (hprod ζ hζfin)
    have htC := (ht.2 ⟨0, hm⟩ ζ hζfin).symm.trans he
    apply hσ.pow_inj ht.1 hs
    rw [hsC]
    exact ((mul_eq_one_iff_inv_eq₀ hC₀).1 htC.symm).symm

end TauCeti.ThetaRow
