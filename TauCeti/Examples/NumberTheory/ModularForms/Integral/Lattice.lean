/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.ModularForms.Integral.EtaTwentyThree
public import TauCeti.NumberTheory.ModularForms.Integral.Lattice
import TauCeti.Combinatorics.Enumerative.Pentagonal.PowerSeries
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# Checks for the integral lattice of cusp forms

* Let `b₁, …, b_r` be a `ℂ`-basis of `S_k(Γ₁(N))` and `D ≠ 0` an integer such that `D` times
  each coefficient at `∞` of each diamond translate of each `bᵢ` is an integer. Then
  `D b₁, …, D b_r` lie in the Deligne–Serre lattice `L` (`TauCeti.CuspForm.diamondIntegral`), their
  complex span still has dimension `r`, and `L` has rank `r`
  (`TauCeti.CuspForm.finrank_diamondIntegral`). The zero subgroup spans `0`, which fails this
  when `r > 0`.
* On a form with integral coefficients and `a₂ = -1`, the operator `U₂` gives first coefficient
  `a₂ = -1`, and each of its coefficients `a_{2m}` is an integer, being a coefficient of the form.
* The eta product `η(z) η(23z)` gives a nonzero element of the weight-one lattice at level `23`.
  At period `23`, its diamond translate by `5` starts `-q²³ + q⁴⁶ + ⋯`.
-/

public section

open Module Submodule CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane HeckeRing.GL2
open scoped MatrixGroups

namespace TauCeti.Examples.IntegralLattice

/-- Let `b` be a basis of `S_k(Γ₁(N))` and `D ≠ 0` a common denominator of the coefficients at
`∞` of the diamond translates of the `bᵢ`. Then the forms `D bᵢ` lie in the Deligne–Serre lattice
`L` and span a space of dimension `r`, and `L` has rank `r`. The zero subgroup spans a space of
dimension `0`. -/
example {N : ℕ} [NeZero N] {k : ℤ} {r : ℕ}
    (b : Basis (Fin r) ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) {D : ℤ} (hD : D ≠ 0)
    (hb : ∀ i (d : (ZMod N)ˣ) n,
      (D : ℂ) * (qExpansion 1 (diamondOpCusp k d (b i))).coeff n ∈ (Int.castRingHom ℂ).range) :
    (∀ i, (D : ℂ) • b i ∈ CuspForm.diamondIntegral (Int.castRingHom ℂ).range N k) ∧
      finrank ℂ (span ℂ (Set.range fun i ↦ (D : ℂ) • b i)) = r ∧
      finrank ℤ (CuspForm.diamondIntegral (Int.castRingHom ℂ).range N k) = r ∧
      finrank ℂ (span ℂ ((⊥ : Submodule ℤ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) :
        Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k))) = 0 := by
  have hL (i : Fin r) : (D : ℂ) • b i ∈ CuspForm.diamondIntegral (Int.castRingHom ℂ).range N k :=
    CuspForm.mem_diamondIntegral_iff.mpr fun d n ↦ by
      rw [← CuspForm.qExpansionCoeffₗ_apply one_pos (one_mem_strictPeriods_Gamma1_map N),
        map_smul, map_smul, CuspForm.qExpansionCoeffₗ_apply, smul_eq_mul]
      exact hb i d n
  have htop : span ℂ (Set.range fun i ↦ (D : ℂ) • b i) = ⊤ :=
    Basis.units_smul_span_eq_top b.span_eq (w := fun _ ↦ .mk0 (D : ℂ) (Int.cast_ne_zero.mpr hD))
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

open PowerSeries TauCeti.ModularForm

namespace TauCeti.Examples.EtaTwentyThree

private theorem etaTwentyThree_mem_cuspFormCharSpace :
    etaTwentyThree ∈ cuspFormCharSpace 1 (etaQuotientChar 23 (fun _ ↦ 1) 1 sum_exponents
      dvd_sum_divisor_mul_exponents dvd_sum_codivisor_mul_exponents) := by
  simpa only [etaTwentyThree] using etaQuotientCuspForm_mem_cuspFormCharSpace 23 (fun _ ↦ 1) 1
    sum_exponents dvd_sum_divisor_mul_exponents dvd_sum_codivisor_mul_exponents etaQuotientOrder_pos

/-- Every diamond translate of `η(z) η(23z)` has integral coefficients at infinity. -/
theorem etaTwentyThree_mem_diamondIntegral :
    etaTwentyThree ∈ CuspForm.diamondIntegral (Int.castRingHom ℂ).range 23 1 := by
  refine CuspForm.mem_diamondIntegral_of_mem_cuspFormCharSpace
    etaTwentyThree_mem_cuspFormCharSpace (etaQuotientChar_mem _ _ _ _) ?_
  apply (PowerSeries.mem_map_range (Int.castRingHom ℂ)).mp
  let P := pentagonalSeries ℤ
  refine ⟨X * (P * expand 23 (by decide) P), ?_⟩
  simp only [P, map_mul, map_X, map_expand, map_pentagonalSeries, qExpansion_etaTwentyThree]

/-- At period `23`, the diamond translate by `5` starts `-q²³ + q⁴⁶ + ⋯`.
The level period places the coefficients at multiples of `23`, and the character
value `χ(5) = -1` reverses their signs. -/
example :
    let g := diamondOpCusp 1 (ZMod.unitOfCoprime 5 (by decide)) etaTwentyThree
    let F := qExpansion 23 g
    F.coeff 1 = 0 ∧ F.coeff 23 = -1 ∧ F.coeff 46 = 1 := by
  let u : (ZMod 23)ˣ := ZMod.unitOfCoprime 5 (by decide)
  let χ := etaQuotientChar 23 (fun _ ↦ 1) 1 sum_exponents dvd_sum_divisor_mul_exponents
    dvd_sum_codivisor_mul_exponents
  have hu : (χ u : ℂ) = -1 := by
    rw [etaQuotientChar_twentythree_apply u 5 (by simp [u]), kroneckerSym_neg_twentythree_five,
      Int.cast_neg, Int.cast_one]
  have hp := one_mem_strictPeriods_Gamma1_map 23
  have h23 : (23 : ℝ) ∈ ((Gamma1 23).map (mapGL ℝ)).strictPeriods := by
    simpa using nsmul_mem hp 23
  have hexp : qExpansion 23 etaTwentyThree =
      expand 23 (by decide) (qExpansion 1 etaTwentyThree) :=
    ModularFormClass.qExpansion_natCast_eq_expand (m := 23) etaTwentyThree hp
  dsimp only
  rw [CuspForm.qExpansion_diamondOpCusp_of_mem_cuspFormCharSpace
    etaTwentyThree_mem_cuspFormCharSpace u (by norm_num) h23, hu, hexp]
  obtain ⟨_, h1, h2, _⟩ := qExpansion_etaTwentyThree_coeff
  norm_num [coeff_smul, coeff_expand, h1, h2]

/-- In contrast to level one, the weight-one Deligne–Serre lattice has positive rank at
level `23`, witnessed by the nonzero eta product. -/
example : 0 < Module.finrank ℤ (CuspForm.diamondIntegral (Int.castRingHom ℂ).range 23 1) := by
  let f : CuspForm.diamondIntegral (Int.castRingHom ℂ).range 23 1 :=
    ⟨etaTwentyThree, etaTwentyThree_mem_diamondIntegral⟩
  have hf : f ≠ 0 := by
    apply (Submodule.coe_eq_zero (x := f)).not.mp
    simpa only [f, Submodule.coe_mk, etaTwentyThree] using
      etaQuotientCuspForm_ne_zero 23 (fun _ ↦ 1) 1 sum_exponents dvd_sum_divisor_mul_exponents
        dvd_sum_codivisor_mul_exponents etaQuotientOrder_pos
  have := nontrivial_of_ne f 0 hf
  exact Module.finrank_pos

end TauCeti.Examples.EtaTwentyThree
