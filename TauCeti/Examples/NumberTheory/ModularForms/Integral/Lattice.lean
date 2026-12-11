/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion
import TauCeti.NumberTheory.ModularForms.Integral.Lattice

/-!
# Checks for the integral lattice of cusp forms

* Let `b₁, …, b_r` be a `ℂ`-basis of `S_k(Γ₁(N))` and `D ≠ 0` an integer such that `D` times
  each coefficient at `∞` of each diamond translate of each `bᵢ` is an integer. Then
  `D b₁, …, D b_r` lie in the Deligne–Serre lattice `L` (`TauCeti.CuspForm.diamondIntegral`), the
  complex span of `L` has dimension `r`, and `L` has rank `r`
  (`TauCeti.CuspForm.finrank_diamondIntegral`). The zero subgroup spans `0`, which fails this
  when `r > 0`.
* On a form with integral coefficients and `a₂ = -1`, the operator `U₂` gives first coefficient
  `a₂ = -1`, and each of its coefficients `a_{2m}` is an integer, being a coefficient of the form.
-/

public section

open Module Submodule CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane HeckeRing.GL2
open scoped MatrixGroups

namespace TauCeti.Examples.IntegralLattice

/-- Let `b` be a basis of `S_k(Γ₁(N))` and `D ≠ 0` a common denominator of the coefficients at
`∞` of the diamond translates of the `bᵢ`. Then the forms `D bᵢ` lie in the Deligne–Serre lattice
`L`, the complex span of `L` has dimension `r`, and `L` has rank `r`. The zero subgroup spans a
space of dimension `0`. -/
example {N : ℕ} [NeZero N] {k : ℤ} {r : ℕ}
    (b : Basis (Fin r) ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) {D : ℤ} (hD : D ≠ 0)
    (hb : ∀ i (d : (ZMod N)ˣ) n,
      (D : ℂ) * (qExpansion 1 (diamondOpCusp k d (b i))).coeff n ∈ (Int.castRingHom ℂ).range) :
    (∀ i, (D : ℂ) • b i ∈ CuspForm.diamondIntegral (Int.castRingHom ℂ).range N k) ∧
      finrank ℂ (span ℂ (CuspForm.diamondIntegral (Int.castRingHom ℂ).range N k :
        Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k))) = r ∧
      finrank ℤ (CuspForm.diamondIntegral (Int.castRingHom ℂ).range N k) = r ∧
      finrank ℂ (span ℂ ((⊥ : Submodule ℤ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) :
        Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k))) = 0 := by
  have hL (i : Fin r) : (D : ℂ) • b i ∈ CuspForm.diamondIntegral (Int.castRingHom ℂ).range N k :=
    CuspForm.mem_diamondIntegral_iff.mpr fun d n ↦ by
      rw [← CuspForm.qExpansionCoeffₗ_apply one_pos (one_mem_strictPeriods_Gamma1_map N),
        map_smul, map_smul, CuspForm.qExpansionCoeffₗ_apply, smul_eq_mul]
      exact hb i d n
  have htop : span ℂ (CuspForm.diamondIntegral (Int.castRingHom ℂ).range N k :
      Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    have hD' : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD
    simpa [smul_smul, inv_mul_cancel₀ hD'] using
      smul_mem _ (D : ℂ)⁻¹ (subset_span (R := ℂ) (hL i))
  refine ⟨hL, ?_, ?_, by simp⟩
  · rw [htop, finrank_top, finrank_eq_card_basis b, Fintype.card_fin]
  · rw [CuspForm.finrank_diamondIntegral, finrank_eq_card_basis b, Fintype.card_fin]

/-- On a form with integral coefficients and `a₂ = -1`, `U₂` gives first coefficient `-1`, and
integral coefficients. -/
example {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
    (f : ModularForm Γ k) (h₂ : (qExpansion 1 f).coeff 2 = -1)
    (hf : ∀ n, (qExpansion 1 f).coeff n ∈ (Int.castRingHom ℂ).range) :
    (qExpansion 1 (heckeSlashUpperTri k 2 f)).coeff 1 = -1 ∧
      ∀ m, (qExpansion 1 (heckeSlashUpperTri k 2 f)).coeff m ∈ (Int.castRingHom ℂ).range := by
  refine ⟨?_, fun m ↦ ?_⟩
  · rw [qExpansion_coeff_heckeSlashUpperTri' k 2 hΓ two_pos, mul_one, h₂]
  · rw [qExpansion_coeff_heckeSlashUpperTri' k 2 hΓ two_pos]
    exact hf _

end TauCeti.Examples.IntegralLattice
