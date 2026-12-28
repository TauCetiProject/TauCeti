/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.ModularForms.Fricke.Hecke
public import TauCeti.NumberTheory.ModularForms.Adelization.Hecke
public import TauCeti.NumberTheory.ModularForms.LevelOne.Discriminant.Eigenform
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Checks for the Hecke and diamond operators on adelic lifts

* In weight `2` the factor `p^{1-k/2}` is `1`: `R_p φ_f = φ_{T_p f}`.
* For the discriminant `Δ`, of weight `12`, `T₂ Δ = -24 Δ` and the adelic lift is an eigenfunction
  of `R₂` with eigenvalue `2⁻⁵ · (-24) = -3/4`.
* Let `χ` be the quartic character modulo `5` with `χ(2) = i`. The Eisenstein series `E₃^{1,χ}` has
  `T₂` eigenvalue `1 + 4i`, and its adelization is an eigenfunction of `R₂` with eigenvalue
  `2^{-1/2} (1 + 4i)`. Right translation by an element of `K₀(5)` with lower-right entry `2`
  multiplies the adelization by `-i`, and the inverse right translation by `i`. As `χ(2)` is not
  real, this distinguishes `χ` from `χ⁻¹` in both normalizations.
-/

public section

open CongruenceSubgroup HeckeRing.GL2 IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
  Matrix.SpecialLinearGroup NumberField TauCeti.AdelicGL2 TauCeti.EisensteinSeries
  TauCeti.Examples.FrickeHecke
open scoped MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti.Examples.Adelization

/-! ### Weight two -/

/-- In weight `2`, `R_p φ_f = φ_{T_p f}` with no power of `p`. -/
theorem heckeOperator_adelize_weight_two {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p.Coprime N)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 2) :
    heckeOperator hp (adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 2 f) =
      adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 2 (heckeTNat 2 p (_hn := ⟨hp.ne_zero⟩) f) := by
  have hpow : ((p : ℝ) ^ (1 - ((2 : ℤ) : ℝ) / 2) : ℝ) = 1 := by
    have h : 1 - ((2 : ℤ) : ℝ) / 2 = 0 := by norm_num
    rw [h, Real.rpow_zero]
  rw [hecke_adelize_Gamma1 hp hpN f, hpow, Complex.ofReal_one, one_smul]

/-! ### The discriminant -/

/-- The level `K₁(1)` is `GL₂(Ô)`. -/
theorem level1_span_one :
    level1 ℚ (Ideal.span {((1 : ℕ) : ℤ)}) = (integralGL ℚ (Fin 2) (R := ℤ)).range := by
  rw [Nat.cast_one, Ideal.span_singleton_one, level1_top]

/-- The slash sum of the double coset of `T₂` multiplies `Δ` by `-24`. -/
theorem heckeSlashSum_two_discriminant :
    heckeSlashSum 12 (diagCosetGamma1 1 2) ⇑discriminantEigenform.toCuspForm =
      (-24 : ℂ) • ⇑discriminantEigenform.toCuspForm := by
  rw [← coe_heckeTCuspNat, heckeTCuspNat_discriminant_two, FunLike.coe_smul]

/-- An adelic lift of `Δ` is one of the underlying function of the bundled eigenform. -/
theorem isAdelicLift_discriminantEigenform {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}
    (h : IsAdelicLift (integralGL ℚ (Fin 2) (R := ℤ)).range 1 12 CuspForm.discriminant φ) :
    IsAdelicLift (level1 ℚ (Ideal.span {((1 : ℕ) : ℤ)})) 1 12
      discriminantEigenform.toCuspForm φ := by
  rw [level1_span_one]
  have hf : (discriminantEigenform.toCuspForm : ℍ → ℂ) = CuspForm.discriminant :=
    coe_discriminantEigenform
  rwa [hf]

/-- **`R₂ φ_Δ = -3/4 φ_Δ`**, for an adelic lift `φ_Δ` of `Δ` at the level `GL₂(Ô)`. -/
theorem heckeOperator_two_discriminant {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}
    (h : IsAdelicLift (integralGL ℚ (Fin 2) (R := ℤ)).range 1 12 CuspForm.discriminant φ) :
    heckeOperator Nat.prime_two φ = (-3 / 4 : ℂ) • φ := by
  have hpow : (((2 : ℕ) : ℝ) ^ (1 - ((12 : ℤ) : ℝ) / 2) : ℝ) = 1 / 32 := by
    have h5 : 1 - ((12 : ℤ) : ℝ) / 2 = ((-5 : ℤ) : ℝ) := by norm_num
    rw [h5, Real.rpow_intCast]
    norm_num
  rw [(isAdelicLift_discriminantEigenform h).heckeOperator_eq_smul Nat.prime_two
    (Nat.coprime_one_right 2) discriminantEigenform.toCuspForm heckeSlashSum_two_discriminant, hpow]
  congr 1
  push_cast
  norm_num

/-- `2^{-1/2} R₂` has the unitary eigenvalue `-24 / 2^{11/2}` on an adelic lift of `Δ`. -/
theorem smul_heckeOperator_two_discriminant {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}
    (h : IsAdelicLift (integralGL ℚ (Fin 2) (R := ℤ)).range 1 12 CuspForm.discriminant φ) :
    ((((2 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) • heckeOperator Nat.prime_two φ =
      unitaryEigenvalue 12 2 (-24) • φ :=
  (isAdelicLift_discriminantEigenform h).smul_heckeOperator_eq_unitaryEigenvalue_smul
    Nat.prime_two (Nat.coprime_one_right 2) discriminantEigenform.toCuspForm
    heckeSlashSum_two_discriminant

/-! ### A character of order four -/

/-- The nebentypus of `E₃^{1,χ}`, for `χ` the quartic character modulo `5` with `χ(2) = i`. -/
noncomputable abbrev quarticUnitHom : (ZMod 5)ˣ →* ℂˣ :=
  ((1 : DirichletCharacter ℂ 1).changeLevel (one_dvd 5) *
    quarticChar.changeLevel (dvd_refl 5)).toUnitHom

/-- `χ(2) = i`. -/
theorem quarticUnitHom_two : (quarticUnitHom two : ℂ) = Complex.I := by
  rw [DirichletCharacter.coe_toUnitHom_changeLevel_mul_changeLevel,
    Subsingleton.elim ((2 : ℕ) : ZMod 1) 1, map_one, Nat.cast_ofNat, quarticChar_two, one_mul]

/-- `E₃^{1,χ}` has nebentypus `χ`. -/
theorem eisensteinOneQuartic_mem_functionCharSpace :
    ⇑eisensteinOneQuartic ∈ functionCharSpace 3 quarticUnitHom :=
  (coe_mem_functionCharSpace_iff 3 quarticUnitHom eisensteinOneQuartic).mpr
    (normalizedCharEisensteinSeriesMF_mem_modFormCharSpace (N := 5) (k := 3)
      (1 : DirichletCharacter ℂ 1) quarticChar (by norm_num) (by norm_num))

/-- `R₂` acts on the adelization of `E₃^{1,χ}` by `2^{-1/2} (1 + 4i)`. -/
theorem heckeOperator_two_eisensteinOneQuartic :
    heckeOperator Nat.prime_two (adelize (level0 ℚ (Ideal.span {((5 : ℕ) : ℤ)}))
        (levelCharacter 5 quarticUnitHom) 3 eisensteinOneQuartic) =
      ((((2 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) * (1 + 4 * Complex.I) : ℂ) •
        adelize (level0 ℚ (Ideal.span {((5 : ℕ) : ℤ)}))
          (levelCharacter 5 quarticUnitHom) 3 eisensteinOneQuartic := by
  have ha : heckeSlashSum 3 (diagCosetGamma1 5 2) ⇑eisensteinOneQuartic =
      (1 + 4 * Complex.I) • ⇑eisensteinOneQuartic := by
    rw [← coe_heckeTNat, heckeTNat_two_eisensteinOneQuartic, FunLike.coe_smul]
  have hexp : 1 - ((3 : ℤ) : ℝ) / 2 = -(1 / 2) := by norm_num
  have h := (isAdelicLift_of_mem_functionCharSpace
    eisensteinOneQuartic_mem_functionCharSpace).mono_of_forall_eq_one (level1_le_level0 ℚ _)
      fun _ hu ↦ levelCharacter_eq_one_of_mem_level1 5 quarticUnitHom hu
  rw [h.heckeOperator_eq_smul Nat.prime_two (by norm_num) eisensteinOneQuartic ha, hexp]

/-- Right translation by `u ∈ K₀(5)` with lower-right entry `2` multiplies the adelization of
`E₃^{1,χ}` by `-i`. -/
theorem adelize_eisensteinOneQuartic_mul_ofFinite {u : level0 ℚ (Ideal.span {((5 : ℕ) : ℤ)})}
    (hu : lowerRightZMod 5 u = two) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    adelize (level0 ℚ (Ideal.span {((5 : ℕ) : ℤ)})) (levelCharacter 5 quarticUnitHom) 3
        eisensteinOneQuartic (x * ofFinite u) =
      -Complex.I * adelize (level0 ℚ (Ideal.span {((5 : ℕ) : ℤ)}))
        (levelCharacter 5 quarticUnitHom) 3 eisensteinOneQuartic x := by
  rw [diamond_adelize eisensteinOneQuartic_mem_functionCharSpace, hu, Units.val_inv_eq_inv_val,
    quarticUnitHom_two, Complex.inv_I]

/-- Right translation by `u⁻¹`, for `u ∈ K₀(5)` with lower-right entry `2`, multiplies the
adelization of `E₃^{1,χ}` by `i`, the scalar of the classical diamond operator `⟨2⟩`. -/
theorem adelize_eisensteinOneQuartic_mul_ofFinite_inv
    {u : level0 ℚ (Ideal.span {((5 : ℕ) : ℤ)})} (hu : lowerRightZMod 5 u = two)
    (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    adelize (level0 ℚ (Ideal.span {((5 : ℕ) : ℤ)})) (levelCharacter 5 quarticUnitHom) 3
        eisensteinOneQuartic (x * ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))⁻¹) =
      Complex.I * adelize (level0 ℚ (Ideal.span {((5 : ℕ) : ℤ)}))
        (levelCharacter 5 quarticUnitHom) 3 eisensteinOneQuartic x := by
  rw [diamond_adelize_inv eisensteinOneQuartic_mem_functionCharSpace, hu, quarticUnitHom_two]

end TauCeti.Examples.Adelization
