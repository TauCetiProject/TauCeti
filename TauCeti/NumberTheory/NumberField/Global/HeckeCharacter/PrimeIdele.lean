/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Dirichlet
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
import TauCeti.NumberTheory.DirichletCharacter.PrimeValues
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
/-! # Detecting rational Hecke characters at primes

If the prime norm does not divide the level, the induced character on the prime idele class
equals `ψ (Ideal.absNorm v.asIdeal)`. Agreement at all sufficiently large rational primes
identifies a finite-order Hecke character over `ℚ` with the induced character. -/
public section
open IsDedekindDomain NumberField
open TauCeti.ClassFieldTheory
namespace TauCeti.GlobalNumberFields.HeckeCharacter
/-- Away from the level the value on the prime idele is the Dirichlet value. -/
theorem coe_ofDirichletCharacter_primeIdeleClass_of_not_dvd {n : ℕ} (ψ : DirichletCharacter ℂ n)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ¬ Ideal.absNorm v.asIdeal ∣ n) :
    (ofDirichletCharacter n (fun h ↦ hv (h.symm ▸ dvd_zero _)) ψ (primeIdeleClass ℚ v) : ℂ) =
      ψ (Ideal.absNorm v.asIdeal) := by
  have hn : n ≠ 0 := fun h ↦ hv (h.symm ▸ dvd_zero _)
  have h : v ∉ (ratModulus n hn).support := by
    rw [mem_ratModulus_support_iff, Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd]
    exact hv
  obtain ⟨π, hπ, he⟩ := exists_isUniformizer_primeIdeleClass_eq ℚ v
  rw [ofDirichletCharacter_eq_ofRayClassCharacter, he, ← finiteComponent_apply,
    finiteComponent_ofRayClassCharacter_of_isUniformizer _ h hπ, onIdeals_ratDirichletEquiv_symm]
open Filter
/-- A finite-order rational Hecke character is induced by a Dirichlet character
if their values agree at all sufficiently large primes. -/
theorem eq_ofDirichletCharacter_of_eventually_primeIdeleClass_eq
    {χ : HeckeCharacter ℚ} (hχ : χ.IsFiniteOrder) {m : ℕ} {hm : m ≠ 0}
    {φ : DirichletCharacter ℂ m}
    (h : ∀ᶠ p : ℕ in atTop, ∀ v : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm v.asIdeal = p →
      (χ (primeIdeleClass ℚ v) : ℂ) = φ p) :
    χ = ofDirichletCharacter m hm φ := by
  obtain ⟨n, hn, ψ, hψ⟩ := (isFiniteOrder_iff_exists_dirichletCharacter _).mp hχ
  have hnm := mul_ne_zero hn hm
  have : NeZero (n * m) := ⟨hnm⟩
  rw [← hψ, ← ofDirichletCharacter_changeLevel (hn := hnm) (dvd_mul_right n _),
    ← ofDirichletCharacter_changeLevel (hn := hnm) (dvd_mul_left m n)]
  apply congrArg
  rw [DirichletCharacter.changeLevel_eq_changeLevel_iff_eventually_apply_prime_eq,
    Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop n, h] with p hn' he hp
  obtain ⟨v, rfl⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (𝓞 ℚ) hp
  rw [← coe_ofDirichletCharacter_primeIdeleClass_of_not_dvd ψ v
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) hn'), hψ, he v rfl]
end TauCeti.GlobalNumberFields.HeckeCharacter
