/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.WeakHeckeLaurentAction.Operators

/-!
# Integral Laurent coefficients and pole bounds for level-one Hecke operators

This file proves integrality of normalized weight-zero Laurent coefficients, the sharp transported
pole bound, and the resulting bounded-degree polynomial-in-`j` classification.
-/

public section

open Asymptotics Filter Function Matrix Polynomial UpperHalfPlane FixedDetMatrices HeckeRing.GL2
  HeckeRing.GLn
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups ModularForm Manifold Topology
open scoped IsMulCommutative

namespace TauCeti

private lemma hecke_antidiagonal_coeff_eq_zero_of_lt {k : ℤ} {n p : ℕ}
    {a : ℤ → ℂ} (ha : ∀ j < -(p : ℤ), a j = 0) {m : ℤ} (hm : m < -((n * p : ℕ) : ℤ)) :
    (∑ x ∈ n.divisorsAntidiagonal, if (x.1 : ℤ) ∣ m then
      (x.1 : ℂ) ^ (k - 1) * a (x.2 * (m / x.1)) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    have hxprod : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hx1 : (0 : ℤ) < x.1 := by
      exact_mod_cast Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx)
    have hx2 : (0 : ℤ) < x.2 := by
      exact_mod_cast Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx)
    rw [Int.mul_ediv_cancel_left _ hx1.ne']
    rw [ha]
    · simp
    · have hxprodZ : (x.1 : ℤ) * x.2 = n := by exact_mod_cast hxprod
      have hmul : (x.1 : ℤ) * q < (x.1 : ℤ) * (-((x.2 : ℤ) * p)) := by
        calc
          (x.1 : ℤ) * q < -((n : ℤ) * p) := by simpa using hm
          _ = (x.1 : ℤ) * (-((x.2 : ℤ) * p)) := by rw [← hxprodZ]; ring
      have hq : q < -((x.2 : ℤ) * p) := lt_of_mul_lt_mul_left hmul hx1.le
      have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
      have hx2one : (1 : ℤ) ≤ x.2 := by omega
      have hp_le : (p : ℤ) ≤ (x.2 : ℤ) * p := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hx2one hp0
      have hqp : q < -(p : ℤ) := hq.trans_le (neg_le_neg hp_le)
      have hq0 : q ≤ 0 := (hqp.trans_le (neg_nonpos.mpr hp0)).le
      have hle : (x.2 : ℤ) * q ≤ q := by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right hx2one hq0
      exact hle.trans_lt hqp
  · rfl

/-- In weight zero, multiplying the Hecke slash sum by its determinant preserves integral
Laurent coefficients. -/
theorem IsWeakForm.natCast_mul_laurentQExpansion_coeff_heckeSlashLevelOne_mem_int
    {n : ℕ} [NeZero n] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ 0 f)
    (hZ : ∀ r : ℤ, (UpperHalfPlane.laurentQExpansion 1 f).coeff r ∈
      (Int.castRingHom ℂ).range) (m : ℤ) :
    (n : ℂ) *
      (UpperHalfPlane.laurentQExpansion 1 (_root_.TauCeti.heckeSlashLevelOne 0 n f)).coeff m ∈
        (Int.castRingHom ℂ).range := by
  let Z : Subring ℂ := (Int.castRingHom ℂ).range
  rw [hf.laurentQExpansion_coeff_heckeSlashLevelOne_antidiagonal m, Finset.mul_sum]
  apply Z.sum_mem
  intro p hp
  rw [mul_ite, mul_zero]
  split_ifs with hd
  · have hp1 : (p.1 : ℂ) ≠ 0 := by
      exact_mod_cast Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
    have hprod : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have heq : (n : ℂ) * ((p.1 : ℂ) ^ ((0 : ℤ) - 1) *
        (UpperHalfPlane.laurentQExpansion 1 f).coeff (p.2 * (m / p.1))) =
        (p.2 : ℂ) * (UpperHalfPlane.laurentQExpansion 1 f).coeff
          (p.2 * (m / p.1)) := by
      rw [show (n : ℂ) = (p.1 : ℂ) * p.2 by exact_mod_cast hprod.symm,
        show (0 : ℤ) - 1 = -1 by omega, _root_.zpow_neg, zpow_one]
      field_simp
    rw [heq]
    exact Z.mul_mem ⟨(p.2 : ℤ), by simp⟩ (hZ _)
  · exact Z.zero_mem

/-- A pole of order at most `N` is sent by the determinant-`n` Hecke slash sum to a pole of
order at most `n * N`. -/
theorem IsWeakForm.meromorphicOrderAt_heckeSlashLevelOne_ge
    {k : ℤ} {n N : ℕ} [NeZero n] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f)
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction (1 : ℝ) f) 0) :
    ((-(n * N) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
      (cuspFunction (1 : ℝ) (_root_.TauCeti.heckeSlashLevelOne k n f)) 0 := by
  have hf1 : IsWeakForm (CongruenceSubgroup.Gamma 1) k f := hf.mono le_top
  have hfin : MeromorphicAt (cuspFunction (1 : ℝ) f) 0 := by
    simpa using hf1.meromorphicAt_cuspFunction_level
  have hout := (hf.heckeSlashLevelOne (k := k) (n := n)).mono
    (show CongruenceSubgroup.Gamma 1 ≤ ⊤ from le_top)
  have hmerout := hout.meromorphicAt_cuspFunction_level
  have hmerout' : MeromorphicAt
      (cuspFunction (1 : ℝ) (_root_.TauCeti.heckeSlashLevelOne k n f)) 0 := by
    simpa using hmerout
  have hcoeff : ∀ j < -(N : ℤ),
      (UpperHalfPlane.laurentQExpansion 1 f).coeff j = 0 := by
    intro j hj
    exact HahnSeries.le_orderTop_iff_forall.mp
      ((UpperHalfPlane.orderTop_laurentQExpansion hfin).symm ▸ hN) j
        (WithTop.coe_lt_coe.mpr hj)
  rw [← UpperHalfPlane.orderTop_laurentQExpansion hmerout',
    HahnSeries.le_orderTop_iff_forall]
  intro j hj
  rw [hf.laurentQExpansion_coeff_heckeSlashLevelOne_antidiagonal j]
  exact hecke_antidiagonal_coeff_eq_zero_of_lt (k := k) (n := n) (p := N)
    (a := fun r ↦ (UpperHalfPlane.laurentQExpansion 1 f).coeff r) hcoeff
      (WithTop.coe_lt_coe.mp hj)

/-- In weight zero, the Hecke slash sum of a polynomial modular function of degree at most `N`
is represented by a unique polynomial in `j` of degree at most `n * N`. -/
theorem IsWeakForm.existsUnique_natDegree_le_aeval_j_heckeSlashLevelOne
    {n N : ℕ} [NeZero n] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ 0 f)
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction (1 : ℝ) f) 0) :
    ∃! P : ℂ[X], P.natDegree ≤ n * N ∧ ∀ τ,
      Polynomial.aeval (_root_.TauCeti.ModularForm.j τ) P =
        _root_.TauCeti.heckeSlashLevelOne 0 n f τ := by
  let g := _root_.TauCeti.heckeSlashLevelOne 0 n f
  have hg : IsWeakForm ⊤ 0 g := hf.heckeSlashLevelOne
  have hg1 : IsWeakForm (CongruenceSubgroup.Gamma 1) 0 g := hg.mono le_top
  have hg1mer : MeromorphicAt (cuspFunction (1 : ℝ) g) 0 := by
    simpa using hg1.meromorphicAt_cuspFunction_level
  have hinv (γ : SL(2, ℤ)) (τ : ℍ) : g (γ • τ) = g τ := by
    simpa only [_root_.TauCeti.ModularForm.SL_slash_zero] using
      congrFun (hg.slash_eq γ (Subgroup.mem_top γ)) τ
  obtain ⟨P, hPdeg, hP⟩ := _root_.TauCeti.ModularForm.exists_natDegree_le_and_aeval_j_eq
    (R := ℂ) hg.mdifferentiable hinv hg1mer
      (hf.meromorphicOrderAt_heckeSlashLevelOne_ge hN) fun r _ ↦ ⟨_, rfl⟩
  refine ⟨P, ⟨hPdeg, hP⟩, ?_⟩
  intro Q hQ
  exact _root_.TauCeti.ModularForm.aeval_j_injective (R := ℂ)
    (RingHom.injective (algebraMap ℂ ℂ)) (funext fun τ ↦ (hQ.2 τ).trans (hP τ).symm)

end TauCeti
