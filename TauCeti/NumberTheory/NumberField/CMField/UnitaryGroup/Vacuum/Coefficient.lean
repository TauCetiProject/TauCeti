/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteMultiplier
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange

/-!
# The vacuum coefficient

Let `E` be a CM field with Weil data `W`, let `n` be a finite index type, and let `b` be an
automorphic character of `U(1)`
(`TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicCharacters`). For a finite point
`γ ∈ G_f(n)` and a rank `M : ℕ`, the **vacuum coefficient** is
`mc_{M,b}(γ) = (b(det γ) · Δ_f(γ)^M)⁻¹`, where `Δ_f` is the finite multiplier
(`TauCeti.WeilData.finMultiplier`). Since `b` is unitary, its modulus does not depend on `b`: it is
the `vacuumCoeffNorm` `[Ôⁿ : Ôⁿ ∩ γ⁻¹ Ôⁿ]^{-M/2}` of `UnitaryGroup/Vacuum/Modulus.lean`. At integral
points the multiplier is `1`, and only the character is left. For points with disjoint supports,
the coefficient of their product is the product of their coefficients.

## Main definitions

* `TauCeti.WeilData.vacuumCoeff`: the vacuum coefficient `(b(det γ) · Δ_f(γ)^M)⁻¹`.

## Main results

* `TauCeti.WeilData.norm_vacuumCoeff`: `‖mc_{M,b}(γ)‖ = [Ôⁿ : Ôⁿ ∩ γ⁻¹ Ôⁿ]^{-M/2}`.
* `TauCeti.WeilData.vacuumCoeff_eq_inv_of_mem_integralAdelicUnitaryGroup`:
  `mc_{M,b}(γ) = b(det γ)⁻¹` for `γ ∈ K₀`.

* `TauCeti.WeilData.vacuumCoeff_mul_of_disjoint`: the coefficient of a product with disjoint
  supports.
* `TauCeti.WeilData.vacuumCoeff_eq_vacuumCoeff_cut_mul_vacuumCoeff_cut_compl`:
  the product of the coefficients of the cuts along a conjugation-stable set and its complement.

## Attribution

Adapted from `New.SiegelWeil.vacuumCoeff`, `New.SiegelWeil.norm_vacuumCoeff` and
`New.SiegelWeil.vacuumCoeff_eq_one_of_mem` in
`grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). The last of these is `vacuumCoeff_eq_inv_of_mem_integralAdelicUnitaryGroup` here,
which gives the value `b(det γ)⁻¹` without assuming that `b ∘ det` is trivial. The disjoint-support
identity is `New.SiegelWeil.vacuumCoeff_mul_of_disjoint` in the same source.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The **vacuum coefficient** `mc_{M,b}(γ) = (b(det γ) · Δ_f(γ)^M)⁻¹` of a finite unitary
element `γ ∈ G_f(n)` for exponent `M : ℕ` and automorphic character `b` of `U(1)`. -/
def vacuumCoeff (M : ℕ) (b : normOneAutomorphicCharacters E) (γ : finiteAdelicUnitaryGroup E n) :
    ℂ :=
  ((b.val (finiteAdelicUnitaryGroup.detNormOneIdele E γ) : ℂ) *
    W.finMultiplier (γ : GL n 𝔸ᶠ[E]) ^ M)⁻¹

/-- The defining formula of `vacuumCoeff`. -/
theorem vacuumCoeff_def (M : ℕ) (b : normOneAutomorphicCharacters E)
    (γ : finiteAdelicUnitaryGroup E n) :
    W.vacuumCoeff M b γ =
      ((b.val (finiteAdelicUnitaryGroup.detNormOneIdele E γ) : ℂ) *
        W.finMultiplier (γ : GL n 𝔸ᶠ[E]) ^ M)⁻¹ :=
  (rfl)

/-- The vacuum coefficient at the identity is `1`. -/
@[simp]
theorem vacuumCoeff_one (M : ℕ) (b : normOneAutomorphicCharacters E) :
    W.vacuumCoeff M b (1 : finiteAdelicUnitaryGroup E n) = 1 := by
  rw [vacuumCoeff_def, map_one, map_one, Units.val_one, OneMemClass.coe_one, finMultiplier_one,
    one_pow, mul_one, inv_one]

/-- The vacuum coefficient never vanishes. -/
theorem vacuumCoeff_ne_zero (M : ℕ) (b : normOneAutomorphicCharacters E)
    (γ : finiteAdelicUnitaryGroup E n) : W.vacuumCoeff M b γ ≠ 0 := by
  rw [vacuumCoeff_def]
  exact inv_ne_zero (mul_ne_zero (Units.ne_zero _) (pow_ne_zero M (W.finMultiplier_ne_zero _)))

/-- The modulus of `vacuumCoeff` equals `finiteAdelicUnitaryGroup.vacuumCoeffNorm`. -/
theorem norm_vacuumCoeff (M : ℕ) (b : normOneAutomorphicCharacters E)
    (γ : finiteAdelicUnitaryGroup E n) :
    ‖W.vacuumCoeff M b γ‖ = finiteAdelicUnitaryGroup.vacuumCoeffNorm M γ := by
  rw [vacuumCoeff_def, norm_inv, norm_mul, norm_val_apply_normOneAutomorphicCharacters, one_mul,
    norm_pow, finiteAdelicUnitaryGroup.vacuumCoeffNorm_def,
    ← W.norm_finMultiplier_sq_eq_relIndexLattice γ]
  have hpos : 0 < ‖W.finMultiplier (γ : GL n 𝔸ᶠ[E])‖ := norm_pos_iff.2 (W.finMultiplier_ne_zero _)
  rw [← Real.rpow_natCast ‖W.finMultiplier (γ : GL n 𝔸ᶠ[E])‖ 2,
    ← Real.rpow_mul hpos.le, neg_div, mul_neg, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Real.rpow_neg hpos.le, Real.rpow_natCast]

/-- On the integral subgroup `K₀`, the vacuum coefficient reduces to `b(det γ)⁻¹`. -/
theorem vacuumCoeff_eq_inv_of_mem_integralAdelicUnitaryGroup (M : ℕ)
    (b : normOneAutomorphicCharacters E) {γ : finiteAdelicUnitaryGroup E n}
    (hγ : γ ∈ integralAdelicUnitaryGroup E n) :
    W.vacuumCoeff M b γ =
      (b.val (finiteAdelicUnitaryGroup.detNormOneIdele E γ) : ℂ)⁻¹ := by
  rw [vacuumCoeff_def, W.finMultiplier_eq_one_of_mem hγ, one_pow, mul_one]

section Factorization

open IsDedekindDomain.HeightOneSpectrum finiteAdelicUnitaryGroup

/-- The vacuum coefficient of a product of finite unitary points with disjoint supports is the
product of their vacuum coefficients. -/
theorem vacuumCoeff_mul_of_disjoint (M : ℕ) (b : normOneAutomorphicCharacters E)
    {S T : Set (HeightOneSpectrum (𝓞 E))} (hST : Disjoint S T)
    {g h : finiteAdelicUnitaryGroup E n} (hg : g ∈ supportedOn E n S)
    (hh : h ∈ supportedOn E n T) :
    W.vacuumCoeff M b (g * h) = W.vacuumCoeff M b g * W.vacuumCoeff M b h := by
  have hΔ := W.finMultiplier_mul_of_mem_supportedOn_compl hg
    (supportedOn_mono hST.subset_compl_left hh)
  simp only [vacuumCoeff_def, Subgroup.coe_mul, hΔ, map_mul, Units.val_mul, mul_pow,
    _root_.mul_inv_rev]
  ac_rfl

/-- For a conjugation-stable set of finite places, the vacuum coefficient of a finite unitary
point is the product of the coefficients of its cuts along the set and its complement. -/
theorem vacuumCoeff_eq_vacuumCoeff_cut_mul_vacuumCoeff_cut_compl (M : ℕ)
    (b : normOneAutomorphicCharacters E)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (g : finiteAdelicUnitaryGroup E n) :
    W.vacuumCoeff M b g = W.vacuumCoeff M b (cut E n S hS g) *
      W.vacuumCoeff M b (cut E n Sᶜ (by rw [Set.preimage_compl, hS]) g) := by
  have hSc : conjPlace ⁻¹' Sᶜ = Sᶜ := by rw [Set.preimage_compl, hS]
  simpa only [cut_mul_cut_compl] using
    W.vacuumCoeff_mul_of_disjoint M b disjoint_compl_right
      (cut_mem_supportedOn hS g) (cut_mem_supportedOn hSc g)

end Factorization

end TauCeti.WeilData
