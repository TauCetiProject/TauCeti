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

* A `ℂ`-basis `b₁, …, b_r` of `S_k(Γ₁(N))` with common denominator `D` gives `D b₁, …, D b_r` in a
  lattice `L`, such as the forms whose diamond translates have integral coefficients
  (`TauCeti.CuspForm.diamondIntegral`), so the complex span of `L` still has dimension `r`. The
  zero subgroup spans `0`, which fails this when `r > 0`.
* On a form with integral coefficients `q - q² - q³ + ⋯`, the operator `U₂` gives first coefficient
  `a₂ = -1`, and each of its coefficients `a_{2m}` is an integer, being a coefficient of the form.
-/

public section

open Module Submodule CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane HeckeRing.GL2
open scoped MatrixGroups

namespace TauCeti.Examples.IntegralLattice

/-- A basis `b` of `S_k(Γ₁(N))` with `D bᵢ ∈ L` for some `D ≠ 0` shows that the `ℤ`-submodule
`L` spans a space of dimension `r`. The zero subgroup spans a space of dimension `0`. -/
example {N : ℕ} [NeZero N] {k : ℤ} {r : ℕ}
    (b : Basis (Fin r) ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k))
    (L : Submodule ℤ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) {D : ℤ} (hD : D ≠ 0)
    (hb : ∀ i, (D : ℂ) • b i ∈ L) :
    finrank ℂ (span ℂ (L : Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k))) = r ∧
      finrank ℂ (span ℂ ((⊥ : Submodule ℤ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) :
        Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k))) = 0 := by
  refine ⟨?_, by simp⟩
  have htop : span ℂ (L : Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    have hD' : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD
    simpa [smul_smul, inv_mul_cancel₀ hD'] using
      smul_mem _ (D : ℂ)⁻¹ (subset_span (R := ℂ) (hb i))
  rw [htop, finrank_top, finrank_eq_card_basis b, Fintype.card_fin]

/-- On integral coefficients `q - q² - q³ + ⋯`, `U₂` gives first coefficient `-1`, and integral
coefficients. -/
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
