/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Eigenvalues of the scalar action through a period map

Let `Φ` be a CM type on `E` with base embedding `φ₀`, and `Q : (Φ → n → ℂ) ≃ₗ[ℝ] V` a period map
for a matrix `J` (`TauCeti.CMType.IsPeriodMap`), so that `Q` carries the period structure `𝒥`
(`i J` in the coordinate `φ₀`, `i` in the others) to multiplication by `i` on `V`. Multiplication
by `c ∈ E` on `V` (`TauCeti.CMType.IsPeriodMap.scalarAction`) is `φ (c)` in the coordinate `φ`.
Since the complex structure of `V` is `𝒥`, its eigenvalues are the `φ (c)`, `φ ∈ Φ`, and possibly
`conj φ₀ (c)`: an eigenvector `y` with eigenvalue `r` has `φ (c) y_φ = r y_φ` for `φ ≠ φ₀`, and
`(φ₀ (c) - Re r) y_{φ₀} = i Im r J y_{φ₀}`, so, as `J * J = 1`,
`(φ₀ (c) - r) (φ₀ (c) - conj r) y_{φ₀} = 0`.

Hence the determinant of multiplication by `c` is a product of these numbers, and a valuation that
is `1` on all of them is `1` on the determinant. For a theta torus, where `J` is a negative
reflection, the eigenvalue `conj φ₀ (c)` occurs on the complement of the line of `J`.

## Main results

* `TauCeti.CMType.IsPeriodMap.eq_or_eq_conj_of_hasEigenvalue`: an eigenvalue of multiplication by
  `c` is some `φ (c)` or `conj φ₀ (c)`.
* `TauCeti.CMType.IsPeriodMap.valuation_det_scalarAction_eq_one`: a valuation that is `1` at the
  `φ (c)` and at `conj φ₀ (c)` is `1` at the determinant of multiplication by `c`.

## Provenance

The determinant condition is the last step of the proof of
`New.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one` in
`src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean` of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (lineage: grh-lean,
https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
which computes the determinant in standard complex coordinates of the theta torus. Here the
eigenvalues are located directly from the period map, for any `J`, without such coordinates.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexConjugate

namespace TauCeti.CMType

variable {E : Type*} [CommRing E] {Φ : CMType E} {φ₀ : Φ} {n : Type*} [Fintype n] [DecidableEq n]
  {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  {J : Matrix n n ℂ} {Q : (Φ → n → ℂ) ≃ₗ[ℝ] V}

/-- **Eigenvalues of multiplication by `c`.** Through a period map `Q` for `J`, every eigenvalue `r`
of multiplication by `c ∈ E` on `V` is `φ (c)` for some `φ ∈ Φ`, or `conj φ₀ (c)`. -/
theorem IsPeriodMap.eq_or_eq_conj_of_hasEigenvalue (hQ : IsPeriodMap Φ φ₀ J Q) {c : E} {r : ℂ}
    (hr : Module.End.HasEigenvalue (hQ.scalarAction c) r) :
    (∃ φ : Φ, r = (φ : E →+* ℂ) c) ∨ r = conj ((φ₀ : E →+* ℂ) c) := by
  obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
  obtain ⟨y, rfl⟩ := Q.surjective v
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hv.2 (map_zero Q)
  -- `r • Q y = Q (Re r • y + Im r • 𝒥 y)`, so `c y = Re r • y + Im r • 𝒥 y`
  have hrQ : r • Q y = Q (r.re • y + r.im • Φ.periodStructure φ₀ J y) := by
    have hsm (t : ℝ) (w : V) : t • w = (t : ℂ) • w := (algebraMap_smul ℂ t w).symm
    rw [map_add, map_smul, map_smul, hQ.map_periodStructure, hsm, hsm, smul_smul, ← add_smul,
      re_add_im]
  have hM : Φ.matrixAction (scalar n c) y = r.re • y + r.im • Φ.periodStructure φ₀ J y := by
    apply Q.injective
    rw [← hrQ, ← hQ.scalarAction_apply, hv.apply_eq_smul]
  by_cases hne : ∃ φ, φ ≠ φ₀ ∧ y φ ≠ 0
  · obtain ⟨φ, hφ, hyφ⟩ := hne
    refine Or.inl ⟨φ, ?_⟩
    have h := congrFun hM φ
    rw [matrixAction_scalar_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      periodStructure_apply_of_ne _ _ hφ] at h
    have h' : ((φ : E →+* ℂ) c - r) • y φ = 0 := by
      rw [sub_smul, h, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im,
        sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hyφ)).symm
  · simp only [not_exists, not_and, not_not] at hne
    have hz : y φ₀ ≠ 0 := by
      intro h0
      exact hy0 (funext fun φ ↦ by by_cases hφ : φ = φ₀ <;> simp_all)
    have hJ : J * J = 1 := hQ.mul_self_eq_one
    have h := congrFun hM φ₀
    rw [matrixAction_scalar_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      periodStructure_apply_self, ← Complex.coe_smul, ← Complex.coe_smul] at h
    set a := (φ₀ : E →+* ℂ) c
    set z := y φ₀
    have h1 : (a - r.re) • z - ((r.im : ℂ) * I) • (J *ᵥ z) = 0 := by
      rw [sub_smul, h]
      module
    have h2 : (a - r.re) • (J *ᵥ z) - ((r.im : ℂ) * I) • z = 0 := by
      have := congrArg (J *ᵥ ·) h1
      simpa [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hJ] using this
    have h3 : ((a - r.re) ^ 2 - ((r.im : ℂ) * I) ^ 2) • z = 0 := by
      linear_combination (norm := module) (a - r.re) • h1 + ((r.im : ℂ) * I) • h2
    have h4 : (a - r) * (a - conj r) = 0 := by
      have := (smul_eq_zero.mp h3).resolve_right hz
      rw [← this]
      conv_lhs => rw [← re_add_im r]
      simp only [map_add, map_mul, conj_ofReal, conj_I]
      ring
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact Or.inl ⟨φ₀, (sub_eq_zero.mp h5).symm⟩
    · exact Or.inr (by rw [sub_eq_zero.mp h5, Complex.conj_conj])

/-- **The valuation of the determinant of multiplication by `c`.** Through a period map onto a
finite-dimensional `V`, a valuation `v` of `ℂ` with `v (φ (c)) = 1` for all `φ ∈ Φ` and
`v (conj φ₀ (c)) = 1` has `v (det c) = 1`: the determinant is the product of the eigenvalues. -/
theorem IsPeriodMap.valuation_det_scalarAction_eq_one [Module.Finite ℂ V]
    (hQ : IsPeriodMap Φ φ₀ J Q) {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation ℂ Γ₀) {c : E} (h : ∀ φ : Φ, v ((φ : E →+* ℂ) c) = 1)
    (h₀ : v (conj ((φ₀ : E →+* ℂ) c)) = 1) :
    v (LinearMap.det (hQ.scalarAction c)) = 1 := by
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), map_multiset_prod]
  refine Multiset.prod_eq_one fun x hx ↦ ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  have hr' := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ r).mpr
    (Polynomial.isRoot_of_mem_roots hr)
  rcases hQ.eq_or_eq_conj_of_hasEigenvalue hr' with ⟨φ, rfl⟩ | rfl
  · exact h φ
  · exact h₀

end TauCeti.CMType
